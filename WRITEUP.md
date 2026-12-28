# What a formalization of ZSharp shows

**Draft.** ZSharp ([arXiv:2505.02369](https://arxiv.org/abs/2505.02369)) is a variant of Sharpness-Aware
Minimization (SAM). It computes SAM's ascent step from a filtered gradient that keeps only the coordinates
with the largest absolute Z-scores in each layer. This note reports what we learned by formalizing the method
in Lean 4. Every statement marked with a theorem name is machine-checked in this repository.

1. **The paper's convergence theorem is false as stated.** Theorem 4 and Corollary 5 describe an update that
   differs from the algorithm, and for that update both fail on $\|w\|^2/2$ without any noise. The algorithm
   itself is not affected, and a similar theorem holds for it.
2. **Filtering can help the ascent step by an unbounded factor**, but only under a sparsity condition on the
   gradient that we have not tested on real networks.
3. **Filtering does not cure SAM's known convergence problem.** With minibatches and a fixed radius, ZSharp
   can fail to converge even on quadratics.

Nothing here proves or refutes the paper's empirical claim, which is about test accuracy.

## The method

Write $g_\Omega$ for the filtered gradient at percentile $Q_p$. With learning rate $\eta$ and radius $\rho$,

$$\varepsilon = \rho\,\frac{\nabla L(w)_\Omega}{\|\nabla L(w)_\Omega\|}, \qquad
w^+ = w - \eta\,\nabla L(w + \varepsilon).$$

If the filter removes everything, $\varepsilon$ is SAM's step. The descent starts from $w$ and uses the raw
gradient. In the minibatch version, the same batch supplies both gradients. The Lean definitions are
[`zsharpStep`](LeanSharp/Theory/Dynamics/Convergence.lean) and
[`zsharpMinibatchStep`](LeanSharp/Stochastic/Minibatch/Step.lean). We omit the paper's $\delta = 10^{-8}$ and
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

## What is not shown

- **Generalization.** We prove no generalization bound for SAM or ZSharp.
- **Real gradients.** Whether minibatch gradients in deep networks satisfy the conditions of Section 2 is an
  empirical question.
- **Practical training.** The paper trains with AdamW. All results here are for plain gradient steps.
- **Heavy-tailed noise.** The stochastic rates assume bounded variance.

Two experiments would test the predictions: measure how much of the true gradient's norm lies in the
coordinates the filter keeps, and compare fixed with decaying $\rho$ late in training.

## Checking the results

The build covers every theorem named above, and a script confirms that the proofs use only Lean's standard
axioms:

```bash
lake build
```

```bash
./scripts/check_axioms.sh
```
