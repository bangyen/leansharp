# What a formalization of ZSharp shows

**Draft.** ZSharp ([arXiv:2505.02369](https://arxiv.org/abs/2505.02369)) is a variant of Sharpness-Aware
Minimization (SAM). It computes SAM's ascent step from a filtered gradient that keeps only the coordinates
with the largest absolute Z-scores in each layer. This note reports what we learned by formalizing the method
in Lean 4. Every statement marked with a theorem name is machine-checked in this repository. Section 4 is
numerical.

1. **The paper's convergence theorem is false as stated.** Theorem 4 and Corollary 5 describe an update that
   differs from the algorithm, and for that update both fail on $\|w\|^2/2$ without any noise. The algorithm
   itself is not affected, and a similar theorem holds for it.
2. **Filtering can help the ascent step by an unbounded factor**, if the gradient is sparse enough. On a small
   real network it was not, and filtering made the ascent step worse (Section 4).
3. **The paper's code gives ZSharp a much longer ascent step than SAM.** The comparison between them therefore
   mixes filtering with a larger radius. On a small network the longer step improved accuracy and filtering did
   not (Section 5).
4. **Filtering does not cure SAM's known convergence problem.** With minibatches and a fixed radius, ZSharp
   can fail to converge even on quadratics.

Nothing here proves or refutes the paper's empirical claim, which is about test accuracy.

## The method

Write $g_\Omega$ for the filtered gradient at percentile $Q_p$. With learning rate $\eta$ and radius $\rho$,

$$\varepsilon = \rho\,\frac{\nabla L(w)_\Omega}{\|\nabla L(w)_\Omega\|}, \qquad
w^+ = w - \eta\,\nabla L(w + \varepsilon).$$

If the filter removes everything, $\varepsilon$ is SAM's step. The descent starts from $w$ and uses the raw
gradient. In the minibatch version, the same batch supplies both gradients. The Lean definitions are
[`zsharpStep`](LeanSharp/Theory/Dynamics/Convergence.lean) and
[`zsharpMinibatchStep`](LeanSharp/Stochastic/Minibatch/Step.lean).

The paper is ambiguous about the cutoff. Its equation (3) takes the percentile over all layers together, but its
official code takes one in each layer. Our results use the per-layer cutoff. For a single layer the two agree
([`pooledTailMask_const`](LeanSharp/Core/PooledFilters.lean)), which covers every example in this note. We omit the paper's $\delta = 10^{-8}$ and
use the nearest-rank percentile, which the paper leaves unspecified.

## 1. Theorem 4 fails as stated

This section refers to version 6 of the paper. Theorem 4 is stated for

$$w_{t+1/2} = w_t + r\,\nabla L_t(w_t)_\Omega, \qquad w_{t+1} = w_{t+1/2} - \eta\,\nabla L_t(w_{t+1/2}),$$

with $\eta \le 1/(4\beta)$ and $\beta^2 r^2 \le 1/4$. The descent starts from the perturbed point
$w_{t+1/2}$, so the ascent is never undone.

**Counterexample.** Take $L(w) = \|w\|^2/2$ on $\mathbb{R}^3$, one layer, $Q_p = 1/3$, the exact gradient,
$\eta = 1/4$ and $r = 1/2$. Then $\beta = 1$, both conditions hold and the variance is zero. Start at
$w_0 = (1, -1, 0)$, where the filter removes only the zero coordinate. Each step multiplies $w$ by

$$(1 - \eta)(1 + r) = \tfrac34 \cdot \tfrac32 = \tfrac98,$$

so the iterates diverge. The theorem bounds the average squared gradient norm by
$\frac{4}{T\eta}(L(w_0) - L(w_T))$, which is at most zero here, while the average is positive. The bound fails
for every $T$ ([`half_point_rate_fails`](LeanSharp/Theory/Dynamics/HalfPointStep.lean)).

Corollary 5 fails in the same way. With $\eta_t = \frac{1}{4(t+1)}$ and $r_t = \frac{1}{2\sqrt{t+1}}$, all its
conditions hold, but the gradient norm never drops below its initial value
([`half_point_diminishing_fails`](LeanSharp/Theory/Dynamics/HalfPointStep.lean)).

**Where the proof goes wrong.** Equation (25) applies smoothness as if $w_{t+1} = w_t - \eta\,\nabla
L_t(w_{t+1/2})$. That is the algorithm's update, not the one in the theorem. Changing the statement to descend
from $w_t$ removes this counterexample, but two steps would still need an argument:

- Equation (36) bounds the variance of the *raw* gradient at $w_{t+1/2}$ by $\sigma_\Omega^2/b$. The
  hypothesis bounds only the *filtered* gradient's variance, at $w_t$.
- Equation (26) replaces $\nabla L_t(w_{t+1/2})$ by its population mean. The point $w_{t+1/2}$ depends on the
  same batch, so unbiasedness at $w_t$ does not justify this.

**What does hold.** For the algorithm's update, normalized as above, assume that $L$ and each minibatch loss
are $K$-smooth, $L$ is bounded below, and the raw gradient is unbiased with variance at most $\sigma^2$ at the
current iterate. If $\eta K \le 1/2$, then

$$\frac1T\sum_{t<T} \mathbb{E}\|\nabla L(w_t)\|^2 \le
\frac{4(L(w_0) - \inf L)}{\eta T} + 4K\eta\sigma^2 + 6K^2\rho^2$$

([`minibatch_nonconvex_rate`](LeanSharp/Stochastic/Minibatch/Rate.lean)). The analogue of Corollary 5 also
holds ([`minibatch_liminf_gradient`](LeanSharp/Stochastic/Minibatch/Diminishing.lean)). Both proofs use only
$\|\varepsilon\| \le \rho$, so they hold for SAM as well and say nothing in favour of filtering.

## 2. When filtering improves the ascent step

Let $s$ be the true gradient and $s + \xi$ the minibatch gradient. We measure an ascent step $\varepsilon$ by
its *gain* $\langle s, \varepsilon\rangle$, the first-order increase of the true loss. The best gain at radius
$\rho$ is $\rho\|s\|$.

**With an exact gradient, filtering only costs.** SAM's step then has the best possible gain. ZSharp's loss
increase falls short of SAM's worst case by $\rho(\|\nabla L\| - \|\nabla L_\Omega\|)$, up to $K\rho^2$
([`samObjective_sub_zsharp_ge`, `samObjective_sub_zsharp_le`](LeanSharp/Theory/FilterCost/Sharpness.lean)).
Any benefit must come from noise.

**With a sparse gradient in noise, filtering can win.** Suppose that

- $s$ vanishes outside a set $S$,
- the noise is at most $\tau$ in every coordinate,
- every entry of $s$ on $S$ exceeds $4\tau$ plus twice the absolute mean of $s$ over its layer, and
- $Q_p$ removes exactly as many coordinates per layer as lie outside $S$.

Then the filter keeps exactly $S$
([`filter_recovers_support`](LeanSharp/Theory/SparseSignal/Recovery.lean)), and ZSharp's gain is at least
$\frac35\rho\|s\|$ and at least SAM's. If the noise is random with $\mathbb{E}\|\xi\|^2 \le \sigma^2$, both
hold with probability at least $1 - \sigma^2/\tau^2$
([`prob_zsharp_gain_ge`](LeanSharp/Theory/SparseSignal/Random.lean)).

**The gap has no upper limit.** Let $s$ have two entries $5$ and $-5$ and $n$ zeros, and let every noise entry
be $\pm1$. SAM's gain is at most $125\rho/(2\sqrt n)$, because the noise dominates the norm it divides by.
ZSharp keeps $\frac35$ of the best gain in every dimension
([`exists_dimension_free_advantage`](LeanSharp/Theory/SparseSignal/Separation.lean)).

**A wrong percentile costs gradually.** In a single layer, if the filter keeps up to $k$ extra coordinates,
the gain is at least

$$\rho\,\frac{3\|s\|^2}{5\|s\| + 4\tau\sqrt k}$$

([`mild_filter_gain_ge`](LeanSharp/Theory/SparseSignal/Mismatch.lean)). If it removes too much, some signal is
lost whatever its strength
([`exists_signal_dropped`](LeanSharp/Theory/SparseSignal/Recovery.lean)), and the gain is at least
$\frac35\rho$ times the norm of the signal that survives
([`harsh_filter_gain_ge`](LeanSharp/Theory/SparseSignal/Mismatch.lean)).

**Caveats.** These are sufficient conditions. The probability bound is weak in high dimension, since $\sigma^2$
is the noise energy summed over all coordinates while $\tau$ is compared with single entries of $s$. A larger
gain also means a more faithful SAM step, not better generalization.

## 3. A fixed radius prevents convergence

This behaviour is known for SAM. Bartlett, Long and Bousquet show that SAM on quadratics settles into a cycle
for most initializations ([arXiv:2210.01513](https://arxiv.org/abs/2210.01513)). Si and Yun show that stochastic SAM with constant $\rho$
has an unavoidable $O(\rho^2)$ error term ([arXiv:2306.09850](https://arxiv.org/abs/2306.09850)). We check that filtering does not remove the problem.

| Setting | Result for ZSharp | Theorem |
| :--- | :--- | :--- |
| Full batch, constant $0 < \eta < 2$, $\Vert w\Vert^2/2$ | Some runs stay at distance $\eta\rho/(2-\eta)$ from the optimum forever | [`exists_zsharp_two_cycle`](LeanSharp/Theory/Dynamics/FloorNecessity.lean) |
| Full batch, quadratic, fixed $\rho$, small $\eta_t \to 0$ with $\sum\eta_t = \infty$ | Converges to the optimum | [`zsharp_tendsto_quadratic`](LeanSharp/Theory/Dynamics/SharperFloor.lean) |
| Full batch, strongly convex, $\rho_t \to 0$, small $\eta_t$ with $\sum\eta_t = \infty$ | Converges to the optimum | [`zsharp_tendsto_of_vanishing_radius`](LeanSharp/Theory/Dynamics/VanishingRadius.lean) |
| Minibatch, two quadratic samples, fixed $\rho$, any $\eta_t \ge 0$ with $\sum\eta_t = \infty$ | Mean squared distance to the optimum does not tend to zero | [`not_tendsto_minibatch_fixed_radius`](LeanSharp/Stochastic/Minibatch/FloorNecessity.lean) |

The filter is active in the first and last examples, so the fallback to SAM is not the cause.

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
  than the noise. With signal in every coordinate its share is about 0.22, against 0.71 to 0.99 for SAM.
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

At $Q_p = 0.95$, SAM's mean gain was also higher at batch sizes 8 and 128 and for networks trained with SAM or
ZSharp. A cutoff pooled over all layers gives nearly the same numbers. Milder filtering only approached SAM.

**Why.** The largest 5% of the coordinates of $s$ hold about two thirds of its energy. The rest is spread too widely to
discard. The noise is also heavy-tailed, with 65% to 71% of its energy in its own largest 5% of coordinates, so
the filter can mistake noise for signal. Replacing the noise by Gaussian noise of the same energy per layer
raises ZSharp's gain from 74–79% of SAM's to 80–88%, but SAM still wins for every seed
([`noise_shape.py`](experiments/noise_shape.py)).

This is one small network on an easy dataset, far from the paper's architectures. It measures the ascent step
and not generalization: final test accuracy was about 98% for all three methods. If larger networks behave the
same way, the paper's accuracy gains would need an explanation other than a more accurate ascent step.

## 5. The official code uses a longer step

Equation (4) of the paper scales the whole perturbation to length $\rho$, as SAM does. The
[official code](https://github.com/YUNBLAK/Sharpness-Aware-Minimization-with-Z-Score-Gradient-Filtering/blob/52764f8fe1147cd6234c89ab999a7f6c6a1a29eb/main.py)
(`SAM.first_step`, commit `52764f8`) does this only for SAM. With filtering on, it scales the step of *each* weight
tensor to length $\rho$ separately. With $k$ weight tensors the whole step has length about $\sqrt k\,\rho$.

Our reimplementation of ResNet-56 has 56 weight tensors and that of ResNet-110 has 110. At the paper's $\rho = 0.05$, ZSharp's step would be
0.37 and 0.52 long, against 0.05 for SAM: 7.5 and 10.5 times as long. Separate scaling also changes the direction,
since every layer gets the same length whatever the size of its gradient.

So a difference in accuracy between the two runs of this code need not come from filtering. We do not know
whether the published results used this version of the code.

**On a small network, the step length matters and the filter does not help**
([`radius.py`](experiments/radius.py)). We trained the digits network of Section 4 on 200 images with plain
gradient steps, tested it on the other 1,597, and compared SAM and ZSharp at equal total step length. The table
shows mean test accuracy over 20 seeds, with 95% intervals for the paired difference.

| Step length | SAM | ZSharp | ZSharp − SAM |
| :--- | ---: | ---: | :--- |
| $\rho$ | 92.59% | 92.57% | −0.02 (−0.08 to 0.05) |
| $\sqrt3\,\rho$ | 92.77% | 92.73% | −0.03 (−0.08 to 0.01) |
| $7.5\,\rho$ | 93.73% | 93.60% | −0.13 (−0.21 to −0.05) |

Without an ascent step, accuracy was 92.50%. Lengthening SAM's step from $\rho$ to $7.5\rho$ added 1.15 points
(0.94 to 1.36) and helped for every seed.

The setup of the official code, ZSharp with per-layer scaling against ordinary SAM, favours ZSharp by 0.13 points
(0.02 to 0.23). With per-layer scaling for both, the difference is −0.07 (−0.14 to 0.01). The effect is small here because
the network has only 3 weight tensors, so the scaling lengthens the step by a factor of 1.7.

The comparisons were fixed before the full run. The intervals are not corrected for the eight comparisons made, so
the 0.13-point results are borderline. We did not tune $\rho$. This shows that the confound can occur, not that it
explains the paper's results, which use much larger networks and AdamW.

## 6. Heavy-tailed noise

The rate of Section 1 assumes bounded variance, which is necessary for bounds on expected
squares: with infinite variance, one step on a strongly convex loss already has infinite expected squared gradient
norm ([`second_moment_gradient_eq_top`](LeanSharp/Stochastic/Minibatch/InfiniteVariance.lean)). Weaker measures of
convergence avoid this. We assume a finite $p$-th moment of the noise with $1 < p \le 2$ and leave the algorithm
unchanged.

On general smooth losses, with $\eta = \eta_0 T^{-1/p}$, the $p/2$-th moment of the average squared gradient norm is at
most $C\,T^{-(p-1)/2} + 12(K\rho)^p$ ([`moment_nonconvex_rate`](LeanSharp/Stochastic/Minibatch/MomentNonconvex.lean)).
Liu proves a bound of this kind for plain SGD ([arXiv:2606.00520](https://arxiv.org/abs/2606.00520), Theorem 4.1).

On strongly convex losses, $E\|w_T - w^*\|^p$ decreases at the rate $T^{-(p-1)}$ to a floor set by $\rho$
([`moment_strongly_convex_rate`](LeanSharp/Stochastic/Minibatch/MomentRate.lean)). The rate is not new for plain SGD.
Wang et al. come arbitrarily close to it under a stronger condition on the Hessian
([arXiv:2102.10346](https://arxiv.org/abs/2102.10346)). Fatkhullin, Hübler and Lan prove it when the stochastic gradients
themselves have bounded $p$-th moments, with an extra factor of $\log T$ at $p = 2$ ([arXiv:2508.04860](https://arxiv.org/abs/2508.04860)), and Liu proves it for smooth
losses under a bound on the noise alone (Theorem 3.2 of the paper above). We add the filtered ascent step, the floor
in $\rho$ and the formal proof. The closest work on sharpness-aware methods we found treats a method based on Muon
on nonconvex losses, with a remark on SAM with normalized momentum SGD, and also finds a floor set by $\rho$ ([arXiv:2610.32465](https://arxiv.org/abs/2610.32465)).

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
