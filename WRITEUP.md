# What a formalization of ZSharp shows

**Draft.** ZSharp ([arXiv:2505.02369](https://arxiv.org/abs/2505.02369)) is a variant of Sharpness-Aware
Minimization (SAM). It computes SAM's ascent step from a filtered gradient that keeps only the coordinates
with the largest absolute Z-scores in each layer. This note reports what we learned by formalizing the method
in Lean 4. Every statement marked with a theorem name is machine-checked in this repository. Sections 4
and 5 are numerical, and Section 5 also relies on our reading of the paper's code.

1. **The paper's convergence theorem is false as stated.** Theorem 4 and Corollary 5 describe an update that
   differs from the algorithm, and for that update both fail on $\|w\|^2/2$ without any noise. The counterexample
   does not apply to the algorithm. A weaker theorem holds for it, under different assumptions and with an extra
   error term set by the radius.
2. **Filtering can help the ascent step by an unbounded factor**, if the gradient is sparse enough. On a small
   real network it was not, and filtering made the ascent step worse (Section 4).
3. **The paper's released code gives ZSharp a much longer ascent step than SAM.** A comparison run with this code
   mixes filtering with a larger radius. We do not know whether the published numbers came from it. On a small
   network the longer step improved accuracy and filtering did not (Section 5).
4. **Filtering does not cure SAM's known convergence problem.** With minibatches and a fixed radius, ZSharp
   can fail to converge even on quadratics. In full-batch training this happens even while the filter changes every
   ascent step.

Nothing here proves or refutes the paper's empirical claim, which is about test accuracy.

## The method

Write $g_\Omega$ for the filtered gradient at percentile $Q_p$, the fraction of coordinates to remove. In a layer
with $n$ coordinates, the filter keeps those for which at least $\lceil Q_p n\rceil$ others have a strictly smaller
absolute Z-score, and sets the rest to zero. With learning rate $\eta$ and radius $\rho$,

$$\varepsilon = \rho\,\frac{\nabla L(w)_\Omega}{\|\nabla L(w)_\Omega\|}, \qquad
w^+ = w - \eta\,\nabla L(w + \varepsilon).$$

If the filter removes everything, $\varepsilon$ is SAM's step, as in the paper. The descent starts from $w$ and uses
the raw gradient. In the minibatch version, the same batch supplies both gradients. The Lean definitions are
[`zsharpStep`](LeanSharp/Theory/Dynamics/Convergence.lean) and
[`zsharpMinibatchStep`](LeanSharp/Stochastic/Minibatch/Step.lean).

The paper is ambiguous about the cutoff. Its equation (3) takes the percentile over all layers together, but its
official code takes one in each layer. Our results use the per-layer cutoff. For a single layer the two agree
([`pooledTailMask_const`](LeanSharp/Core/PooledFilters.lean)), which covers every worked example in Sections 1 to 3.
We omit the paper's $\delta = 10^{-8}$. The paper does not say how the percentile is computed. We use the nearest
rank, and the code interpolates between ranks.

## 1. Theorem 4 fails as stated

This section refers to version 6 of the paper and uses its notation: the loss is $\beta$-smooth, $L_t$ is the loss on
minibatch $t$ of size $b$, and $\sigma_\Omega^2/b$ bounds the variance of the filtered gradient. Theorem 4 is stated
for

$$w_{t+1/2} = w_t + r\,\nabla L_t(w_t)_\Omega, \qquad w_{t+1} = w_{t+1/2} - \eta\,\nabla L_t(w_{t+1/2}),$$

with $\eta \le 1/(4\beta)$ and $\beta^2 r^2 \le 1/4$. The descent starts from the perturbed point
$w_{t+1/2}$, so the ascent is never undone. The ascent is also not normalized, unlike equation (4).

**Counterexample.** Take $L(w) = \|w\|^2/2$ on $\mathbb{R}^3$, one layer, $Q_p = 1/3$, the exact gradient,
$\eta = 1/4$ and $r = 1/2$. Then $\beta = 1$, both conditions hold and the variance is zero. Start at
$w_0 = (1, -1, 0)$, where the filter removes only the zero coordinate. Each step multiplies $w$ by

$$(1 - \eta)(1 + r) = \tfrac34 \cdot \tfrac32 = \tfrac98,$$

so the iterates diverge. The theorem bounds the average squared gradient norm by $\frac{4}{T\eta}(L(w_0) - L(w_T))$,
plus variance terms that are zero here. The first term is at most zero, while the average is positive. The bound fails
for every $T \ge 1$ ([`half_point_rate_fails`](LeanSharp/Theory/Dynamics/HalfPointStep.lean)).

Corollary 5 fails in the same way. With $\eta_t = \frac{1}{4(t+1)}$ and $r_t = \frac{1}{2\sqrt{t+1}}$, all its
conditions hold, but the gradient norm never drops below its initial value
([`half_point_diminishing_fails`](LeanSharp/Theory/Dynamics/HalfPointStep.lean)).

**Where the proof goes wrong.** Equation (25) applies smoothness as if $w_{t+1} = w_t - \eta\,\nabla
L_t(w_{t+1/2})$. This descends from $w_t$, as the algorithm does, so it is probably what the authors intended.
Changing the statement in this way removes the counterexample, but two steps would still need an argument:

- Equation (36) bounds the variance of the *raw* gradient at $w_{t+1/2}$ by $\sigma_\Omega^2/b$. The
  hypothesis bounds only the *filtered* gradient's variance, at $w_t$.
- Equation (26) replaces $\nabla L_t(w_{t+1/2})$ by its population mean. The point $w_{t+1/2}$ depends on the
  same batch, so unbiasedness at $w_t$ does not justify this.

**What does hold.** Take the algorithm's update with constant $\eta$ and $\rho$. Assume that $L$ and each minibatch
loss are $K$-smooth and that $L$ is bounded below. Assume also that, given the past, the raw gradient at the current
iterate is unbiased with variance at most $\sigma^2$. If $\eta K \le 1/2$, then

$$\frac1T\sum_{t<T} \mathbb{E}\|\nabla L(w_t)\|^2 \le
\frac{4(L(w_0) - \inf L)}{\eta T} + 4K\eta\sigma^2 + 6K^2\rho^2$$

([`minibatch_nonconvex_rate`](LeanSharp/Stochastic/Minibatch/Rate.lean)). This is weaker
than Theorem 4 in one respect: the term $6K^2\rho^2$ remains without noise. Section 3 shows that some
term in $\rho$ is needed. If instead $\sum\eta_t = \infty$ while $\sum\eta_t^2$ and $\sum\eta_t\rho_t^2$ converge, then
$\liminf_t \mathbb{E}\|\nabla L(w_t)\|^2 = 0$, as in Corollary 5
([`minibatch_liminf_gradient`](LeanSharp/Stochastic/Minibatch/Diminishing.lean)). Both proofs use only
$\|\varepsilon\| \le \rho$, so they hold for SAM as well and say nothing in favour of filtering.

## 2. When filtering improves the ascent step

Let $s$ be the true gradient and $s + \xi$ the minibatch gradient. We measure an ascent step $\varepsilon$ by
its *gain* $\langle s, \varepsilon\rangle$, the first-order increase of the true loss. The best gain at radius
$\rho$ is $\rho\|s\|$.

**With an exact gradient, filtering only costs, to first order.** SAM's step then has the best possible gain. If
$L$ is $K$-smooth and the filter keeps something nonzero, the loss at ZSharp's perturbed point falls short of the
maximum over the ball of radius $\rho$ by $\rho(\|\nabla L\| - \|\nabla L_\Omega\|)$, up to an error of $K\rho^2$
([`samObjective_sub_zsharp_ge`, `samObjective_sub_zsharp_le`](LeanSharp/Theory/FilterCost/Sharpness.lean)).
Any benefit in this gain must come from noise.

**With a sparse gradient in noise, filtering can win.** Suppose that

- $s$ vanishes outside a set $S$,
- the noise is at most $\tau$ in absolute value in every coordinate,
- every entry of $s$ on $S$ exceeds, in absolute value, $4\tau$ plus twice the absolute mean of $s$ over its layer, and
- $Q_p$ removes exactly as many coordinates per layer as lie outside $S$.

Then the filter keeps exactly $S$
([`filter_recovers_support`](LeanSharp/Theory/SparseSignal/Recovery.lean)), and ZSharp's gain is at least
$\frac35\rho\|s\|$ ([`zsharpAscent_gain_ge`](LeanSharp/Theory/SparseSignal/Alignment.lean)) and at least SAM's
([`samAscent_gain_le_zsharpAscent_gain`](LeanSharp/Theory/SparseSignal/Alignment.lean)). If the noise is random with
$\mathbb{E}\|\xi\|^2 \le \sigma^2$ instead of bounded by $\tau$, both gain bounds hold with probability at least
$1 - \sigma^2/\tau^2$ ([`prob_zsharp_gain_ge`](LeanSharp/Theory/SparseSignal/Random.lean)).

**The gap has no upper limit.** In a single layer, let $s$ have two entries $5$ and $-5$ and $n$ zeros, let every
noise entry be $\pm1$, and take the matching percentile $Q_p = n/(n+2)$. SAM's gain is at most
$125\rho/(2\sqrt n)$, because the noise dominates the norm it divides by
([`twoSpike_sam_gain_le`](LeanSharp/Theory/SparseSignal/Separation.lean)). ZSharp keeps $\frac35$ of the best gain
for every $n$. So SAM's share can be made as small as we like while ZSharp's stays above $\frac35$
([`exists_dimension_free_advantage`](LeanSharp/Theory/SparseSignal/Separation.lean)). The percentile must grow with
$n$: at a fixed $Q_p$ this argument does not apply.

**A wrong percentile costs gradually.** Keep the first three conditions. In a single layer, if the filter keeps $S$
and up to $k$ extra coordinates, the gain is at least

$$\rho\,\frac{3\|s\|^2}{5\|s\| + 4\tau\sqrt k}$$

([`mild_filter_gain_ge`](LeanSharp/Theory/SparseSignal/Mismatch.lean)). If it removes too much, some signal is
lost whatever its strength
([`exists_signal_dropped`](LeanSharp/Theory/SparseSignal/Recovery.lean)), and the gain is at least
$\frac35\rho$ times the norm of the signal that survives
([`harsh_filter_gain_ge`](LeanSharp/Theory/SparseSignal/Mismatch.lean)).

**Caveats.** These are sufficient conditions. The probability bound is weak in high dimension, since $\sigma^2$
is the noise energy summed over all coordinates while $\tau$ is compared with single entries of $s$. A larger
gain also means a more faithful SAM step, not better generalization.

## 3. A fixed radius can prevent convergence

This behaviour is known for SAM. Bartlett, Long and Bousquet show that SAM on quadratics settles into a cycle for most
initializations ([arXiv:2210.01513](https://arxiv.org/abs/2210.01513)). Si and Yun show that stochastic SAM with
constant $\rho$ has an unavoidable $O(\rho^2)$ error term ([arXiv:2306.09850](https://arxiv.org/abs/2306.09850)).
ZSharp inherits the problem.

| Setting | Result for ZSharp | Theorem |
| :--- | :--- | :--- |
| Full batch, constant $0 < \eta < 2$, $\Vert w\Vert^2/2$ on $\mathbb{R}^3$ | Some runs stay at distance $\eta\rho/(2-\eta)$ from the optimum forever | [`exists_zsharp_two_cycle`](LeanSharp/Theory/Dynamics/FloorNecessity.lean) |
| The same with $\eta \ne 1$, and a filter that changes every ascent step | Some runs never come closer to the optimum than $\eta\rho/(2-\eta)$ | [`exists_filtered_nonconvergence`](LeanSharp/Theory/Dynamics/FilteredCycle.lean) |
| Full batch, strongly convex quadratic, fixed $\rho$, small $\eta_t \to 0$ with $\sum\eta_t = \infty$ | Converges to the optimum | [`zsharp_tendsto_quadratic`](LeanSharp/Theory/Dynamics/SharperFloor.lean) |
| Full batch, strongly convex, $\rho_t \to 0$, small $\eta_t$ with $\sum\eta_t = \infty$ | Converges to the optimum | [`zsharp_tendsto_of_vanishing_radius`](LeanSharp/Theory/Dynamics/VanishingRadius.lean) |
| Minibatch, the two samples below, start on the line through $d$, fixed $\rho > 0$, any $\eta_t \ge 0$ with $\sum\eta_t = \infty$ | Mean squared distance to the optimum does not tend to zero | [`not_tendsto_minibatch_fixed_radius`](LeanSharp/Stochastic/Minibatch/FloorNecessity.lean) |

Here $\eta_t$ is small if $\eta_t K^2 \le \mu/4$ and $\eta_t\mu \le 2$, for a $K$-smooth and $\mu$-strongly convex loss.

All three non-convergence examples use $Q_p = 1/3$ in three dimensions. In the first and last, the filter removes only a
coordinate that is already zero, so ZSharp takes exactly SAM's steps. The second starts at $(r, -r, r/8)$, where
$r = \eta\rho/((2-\eta)\sqrt2)$. The filter removes the third coordinate at every step, so the ascent step always
differs from SAM's, but the first two coordinates still cycle. The third coordinate shrinks by a factor of $|1-\eta|$ per step, so
the difference from SAM fades. We have no minibatch example in which the filter changes the step.

**Why minibatches differ.** With $d = (1, -1, 0)$, take the sample losses $\frac12\|w - d\|^2$ and
$\frac32\|w + d/3\|^2$, each drawn with probability one half. Their average is minimized at $0$. There the two
ascent steps are opposite and equally long, but the second loss has three times the curvature, so their
effects on the descent do not cancel. The mean update keeps a bias proportional to $\rho$
([`average_drift_ge`](LeanSharp/Stochastic/Minibatch/OpposedSamples.lean)), which a smaller learning rate slows
down but does not remove. A decaying radius would shrink the bias itself.

## 4. Numerical checks

The scripts are in [`experiments`](experiments). They need only NumPy, SciPy and scikit-learn.

**Toy problems agree with the theory** ([`toy.py`](experiments/toy.py)).

- With two spikes among $10^5$ coordinates of $\pm1$ noise, SAM's share of the best gain is 0.02 and ZSharp's
  is 0.99.
- In 10,000 dimensions with Gaussian noise and $Q_p = 0.95$, ZSharp loses when the signal is dense or no larger
  than the noise. With signal in every coordinate its share is about 0.22, against 0.71 to 0.995 for SAM.
- On the two samples of Section 3 with $\eta_t = 1/(t + 10)$, the root mean squared distance to the optimum
  levels off at 0.0501 for $\rho = 0.1$ and 0.1001 for $\rho = 0.2$. This is close to $\rho/2$, the point where
  the mean update vanishes. With $\rho_t = 0.2/\sqrt{t + 1}$ it falls to 0.003 after $10^5$ steps, about the same
  as with $\rho = 0$.

**On a small network, filtering loses** ([`digits.py`](experiments/digits.py)). We trained a ReLU network with
26,122 parameters on scikit-learn's handwritten digits and took the training-set gradient as the true gradient
$s$. The table shows the share of the best gain at batch size 32 during SGD training, averaged over 5 seeds.

| Step | SAM | ZSharp, $Q_p = 0.5$ | ZSharp, $Q_p = 0.95$ |
| ---: | ---: | ---: | ---: |
| 0 | 0.764 | 0.762 | 0.604 |
| 200 | 0.448 | 0.448 | 0.333 |
| 1000 | 0.409 | 0.408 | 0.309 |
| 3000 | 0.216 | 0.216 | 0.174 |

We used 1,437 training images, learning rate 0.1 and 100 minibatches per checkpoint. At $Q_p = 0.95$, SAM's mean gain
was also higher at batch sizes 8 and 128 and for networks trained with SAM or ZSharp. A cutoff pooled over all layers
gives nearly the same numbers. Milder filtering only approached SAM.

**Why.** The largest 5% of the coordinates of $s$ hold about two thirds of its energy. The rest is spread too widely to
discard. The noise is also concentrated: its own largest 5% of coordinates hold 65% to 71% of its energy, against
about 28% for Gaussian noise of equal variance everywhere. So the filter can mistake noise for signal.

Two controls support this ([`noise_shape.py`](experiments/noise_shape.py)). Shuffling the noise within each layer
keeps its large entries but breaks their link to the signal. ZSharp's gain is then 42% to 75% of SAM's. Gaussian noise
of the same energy per layer has no large entries, and gives 80% to 88%. With the real noise the figure is 74% to 79%.
SAM wins for every seed in all three cases.

This is one small network on an easy dataset, far from the paper's architectures. It measures the ascent step
and not generalization: final test accuracy was about 98% for all three methods. If larger networks behave the
same way, the paper's accuracy gains would need an explanation other than a more accurate ascent step.

## 5. The official code uses a longer step

Equation (4) of the paper scales the whole perturbation to length $\rho$, as SAM does. The [official
code](https://github.com/YUNBLAK/Sharpness-Aware-Minimization-with-Z-Score-Gradient-Filtering/blob/52764f8fe1147cd6234c89ab999a7f6c6a1a29eb/main.py)
(`SAM.first_step`, commit `52764f8`) does this only for SAM. With filtering on, it scales the step of *each* weight
tensor to length $\rho$ separately. Biases and normalization parameters get SAM's step. With $k$ weight tensors the
whole step has length about $\sqrt k\,\rho$.

ResNet-56 for CIFAR has 55 convolutions and a final linear layer, so $k = 56$ if the shortcuts have no parameters. For
ResNet-110, $k = 110$. At the paper's $\rho = 0.05$, ZSharp's step would be 0.37 and 0.52 long, against 0.05 for SAM:
7.5 and 10.5 times as long. Separate scaling also changes the direction, since every weight tensor gets the same length
whatever the size of its gradient.

So a difference in accuracy between the two runs of this code need not come from filtering. We do not know
whether the published results used this version. It differs from the paper's description in other ways: it uses Adam
instead of AdamW, decays the learning rate every 30 epochs instead of 10, and has no option for ResNet-110.

**On a small network, the step length matters and the filter does not help** ([`radius.py`](experiments/radius.py)).
We trained the digits network of Section 4 on 200 images for 2,000 plain gradient steps with batch size 32 and $Q_p =
0.95$, tested it on the other 1,597, and compared SAM and ZSharp at equal total step length. The table shows mean test
accuracy over 20 seeds, with 95% intervals for the paired difference.

| Step length | SAM | ZSharp | ZSharp − SAM |
| :--- | ---: | ---: | :--- |
| $\rho$ | 92.59% | 92.57% | −0.02 (−0.08 to 0.05) |
| $\sqrt3\,\rho$ | 92.77% | 92.73% | −0.03 (−0.08 to 0.01) |
| $7.5\,\rho$ | 93.73% | 93.60% | −0.13 (−0.21 to −0.05) |

Without an ascent step, accuracy was 92.50%. Lengthening SAM's step from $\rho$ to $\sqrt3\rho$ added 0.18 points
(0.09 to 0.28), and lengthening it to $7.5\rho$ added 1.15 points (0.94 to 1.36), which helped for every seed.

The setup of the official code, ZSharp with per-layer scaling against ordinary SAM, favours ZSharp by 0.13 points
(0.02 to 0.23). With per-layer scaling for both, the difference is −0.07 (−0.14 to 0.01). The effect is small here
because the network has only 3 weight tensors, so the scaling lengthens the step by a factor of 1.7.

The eight comparisons were chosen before the full run, and the intervals are not corrected for their number. After a
Holm correction at the 5% level, both gains from a longer SAM step remain significant, and so does the loss from
filtering at $7.5\rho$. The 0.13-point advantage of the official setup does not (adjusted $p = 0.09$), and neither does
SAM's gain over no ascent step at $\rho$. We did not tune $\rho$. This experiment shows that a longer step alone can
improve accuracy. It does not show that this explains the paper's results, which use much larger networks.

## 6. Heavy-tailed noise

The theorem in Section 1 assumes bounded variance. This cannot be dropped in general: with additive noise of infinite
variance, one step on a strongly convex loss already has infinite expected squared gradient norm
([`second_moment_gradient_eq_top`](LeanSharp/Stochastic/Minibatch/InfiniteVariance.lean)). Weaker measures still
converge, without clipping, if the noise has mean zero given the past and a uniformly bounded $p$-th moment with
$1 < p \le 2$. The rates are $T^{-(p-1)/2}$ on smooth losses bounded below
([`moment_nonconvex_rate`](LeanSharp/Stochastic/Minibatch/MomentNonconvex.lean), which needs the moment bound given the
past) and $T^{-(p-1)}$ on strongly convex losses
([`moment_strongly_convex_fixed_radius`](LeanSharp/Stochastic/Minibatch/MomentRate.lean)), both up to a floor of order
$\rho^p$. The theorems give the step sizes and the exact measures. Like the theorem in Section 1, they use only
$\|\varepsilon\| \le \rho$ and say nothing in favour of filtering.

Such rates are known for plain SGD ([arXiv:2606.00520](https://arxiv.org/abs/2606.00520), Theorems 3.2 and 4.1;
[arXiv:2508.04860](https://arxiv.org/abs/2508.04860); [arXiv:2102.10346](https://arxiv.org/abs/2102.10346)). We add the
filtered ascent step, the floor and the formal proof. The closest result we found for sharpness-aware methods is for
nonconvex losses and other base optimizers ([arXiv:2610.32465](https://arxiv.org/abs/2610.32465)).

## What is not shown

- **Generalization.** We prove no generalization bound for SAM or ZSharp.
- **Large networks.** Section 4 covers one small network. Whether gradients in the paper's architectures
  satisfy the conditions of Section 2 is open.
- **Practical training.** The paper trains with AdamW. All results here are for plain gradient steps.

Three experiments would help: the comparison of Section 5 and the gradient measurement of Section 4, both on a network
from the paper, and a comparison of fixed with decaying $\rho$ late in training.

## Checking the results

The build covers every theorem named above, and a script confirms that the proofs use only Lean's standard
axioms:

```bash
lake build
```

```bash
./scripts/check_axioms.sh
```
