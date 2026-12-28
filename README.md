# LeanSharp

**Formal Verification of Sharpness-Aware Minimization with Z-Score Gradient Filtering in Lean 4.**

[![CI](https://github.com/bangyen/leansharp/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/bangyen/leansharp/actions/workflows/lean_action_ci.yml)
[![Lean 4 Version](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://leanprover.github.io/)
[![Mathlib4](https://img.shields.io/badge/Mathlib-4-brightgreen.svg)](https://github.com/leanprover-community/mathlib4)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

LeanSharp is the formal, mathematical sister project to [ZSharp](https://github.com/bangyen/zsharp). While ZSharp provides an empirical PyTorch implementation of Z-Score filtered SAM, reporting [a 2.65 percentage-point accuracy improvement over SGD](https://github.com/bangyen/zsharp#results), this repository develops a formal foundation for the algorithm using the [Lean 4](https://leanprover.github.io/) interactive theorem prover. Convergence proofs for deep learning optimizers often rely on informal heuristics or hidden assumptions about the loss landscape; the formal proofs here are checked by Lean's trusted kernel, from the Fréchet derivative of the loss function to the contraction properties of the gradient filter.

## Architecture

For a detailed overview of the project's design patterns, including the `W` parameter space abstraction and the recursive `Chain`/`ChainData` architecture, see [ARCHITECTURE.md](ARCHITECTURE.md).

The implementation is organized into `Core` (mathematical primitives), `Layers` (model components), `Stochastic` (optimization and noise models), `Theory` (formal results), `Examples` (concrete instantiations on toy landscapes), and `Tests`.

## Results

- **Convergence to an $O(\rho)$ Neighbourhood**: For a smooth, strongly convex loss and $\eta_t L^2 \le \mu/4$, the SAM-ZSharp iterates satisfy $\|w_T - w^*\|^2 \le \prod_t (1 - \eta_t\mu)\,\|w_0 - w^*\|^2 + (2L^2/\mu^2 + 1/2)\rho^2$ ([`zsharp_convergence`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Dynamics/Convergence.lean)). No alignment assumption is needed, and the tests instantiate it on two concrete losses. For $\rho > 0$ the pointwise alignment condition that would give exact convergence is unsatisfiable ([`not_forall_alignment_of_pos_radius`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Dynamics/AlignmentObstruction.lean)).
- **Minibatch Non-Convex Rate**: For the paper's stochastic update (filtered ascent, raw descent, one minibatch for both) on a $K$-smooth loss with $\eta K \le 1/2$, the average of $E\|\nabla L(w_t)\|^2$ over $T$ steps is at most $4(L(w_0) - \inf L)/(\eta T) + 4K\eta\sigma^2 + 6K^2\rho^2$ ([`minibatch_nonconvex_rate`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/Rate.lean)). The one-step descent is derived from conditional unbiasedness, bounded variance and per-sample smoothness ([`minibatch_conditional_descent`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/Descent.lean)), and the tests instantiate the rate with independent coin-flip noise.
- **Diminishing Schedules**: If $\sum\eta_t$ diverges while $\sum\eta_t^2$ and $\sum\eta_t\rho_t^2$ converge, the same update satisfies $\liminf_t E\|\nabla L(w_t)\|^2 = 0$, with no remaining floor ([`minibatch_liminf_gradient`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/Diminishing.lean)). This is the analogue of the paper's Corollary 5.
- **Almost-Sure Convergence**: When $\sum\eta_t^2$ and $\sum\eta_t\rho_t^2$ converge and the loss is bounded below, $L(w_t)$ converges along almost every trajectory of the same update ([`minibatch_almost_sure_convergence`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/AlmostSure.lean)). The supermartingale behind this is constructed from the descent bound, not assumed.
- **Strongly Convex Minibatch Rate**: With $\eta_t = 2/(\mu(t + \gamma))$ and $\gamma \ge \max(2, 8K^2/\mu^2)$, $E\|w_T - w^*\|^2 \le (\gamma\|w_0 - w^*\|^2 + 8\sigma^2/\mu^2)/(T + \gamma) + (2K^2/\mu^2 + 1/2)\rho^2$, the same perturbation floor as in the deterministic theorem ([`minibatch_strongly_convex_rate`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/StronglyConvex.lean)).
- **Strongly Convex Rate Under Infinite Variance**: If the noise has a $p$-th moment bounded by $M$ for some $1 < p \le 2$, unmodified ZSharp with $\eta_t = 4/(\mu(t + \gamma))$ brings $E\|w_T - w^*\|^p$ to within $O(T^{-(p-1)})$ of $(2K\rho/\mu)^p$ ([`moment_strongly_convex_fixed_radius`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/MomentRate.lean)), and to zero when $\rho$ decays ([`moment_strongly_convex_decaying_radius`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/MomentRate.lean)). The assumptions hold for independent infinite-variance noise in every minibatch ([`heavyGradient_converges`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/HeavyTailExample.lean)).
- **Nonconvex Rate Under Infinite Variance**: On a $K$-smooth loss bounded below, if the noise has a conditional $p$-th moment of at most $M$ for some $1 < p \le 2$, unmodified ZSharp with $\eta = \eta_0 T^{-1/p}$ satisfies $E[(\tfrac1T\sum_t\|\nabla L(w_t)\|^2)^{p/2}] \le C\,T^{-(p-1)/2} + 12(K\rho)^p$ ([`moment_nonconvex_rate`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/MomentNonconvex.lean)).
- **Alignment**: The [`AlignmentCondition`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Alignment.lean) condition on descent directions, and conditions under which Z-score filtering preserves it.
- **Sharpness Bound Comparison**: If the population risk satisfies the filtered sharpness bound ([`ZSharpPacBayesBound`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/PacBayes.lean)), it satisfies the standard SAM one, by the filter's $L_2$ contraction; the filtered bound also integrates to an expected-risk form. The bound itself is a hypothesis, not a proved generalization guarantee, and the filtered version is the stronger hypothesis: the converse implication fails wherever the filter removes energy.
- **The Neighbourhood Is Real**: On $\|w\|^2/2$ at a constant learning rate $\eta < 2$, some ZSharp runs stay at distance $\eta\rho/(2 - \eta)$ from the optimum forever ([`exists_zsharp_two_cycle`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Dynamics/FloorNecessity.lean)). This can happen even when the filter changes every ascent step ([`exists_filtered_nonconvergence`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Dynamics/FilteredCycle.lean)). If $\rho_t \to 0$ and $\sum\eta_t$ diverges, every run converges to the optimum ([`zsharp_tendsto_of_vanishing_radius`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Dynamics/VanishingRadius.lean)).
- **Sharper Neighbourhood for Smooth Hessians**: If the Hessian is $M$-Lipschitz and $M\rho \le \mu/4$, the squared radius improves to $4M^2\rho^4/\mu^2 + 4\eta L^2\rho^2/\mu$ ([`zsharp_sharper_convergence`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Dynamics/SharperFloor.lean)). On quadratics ZSharp converges exactly at a fixed radius when $\eta_t \to 0$ with divergent sum. Minibatches lose this: on two quadratic samples with different curvatures, the mean squared distance to the optimum does not tend to zero at any fixed $\rho > 0$, whatever learning rates with divergent sum are used ([`not_tendsto_minibatch_fixed_radius`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/FloorNecessity.lean)).
- **Implicit Regularizer**: At points where no two coordinates of a layer tie, ZSharp descends $L + \rho\|(\nabla L)_\Omega\|$ to first order in $\rho$, where SAM descends $L + \rho\|\nabla L\|$ ([`hasDerivAt_zsharp_gradient`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/ImplicitRegularizer.lean)).
- **When Filtering Helps**: If the true gradient is sparse, its entries exceed the noise by a fixed factor and $Q_p$ matches its support, the filter keeps exactly the signal and ZSharp's minibatch ascent gains at least as much on the true loss as SAM's ([`prob_zsharp_gain_ge`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/SparseSignal/Random.lean)). The gap is unbounded: for two spikes in unit noise, SAM's share of the best first-order gain tends to zero with the dimension while ZSharp keeps $3/5$ ([`exists_dimension_free_advantage`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/SparseSignal/Separation.lean)). If the percentile does not match, the advantage degrades gradually: $k$ surplus coordinates cost a term $4\tau\sqrt{k}$ in the denominator ([`mild_filter_gain_ge`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/SparseSignal/Mismatch.lean)), and a percentile that is too large leaves $3/5$ of the surviving signal ([`harsh_filter_gain_ge`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/SparseSignal/Mismatch.lean)).
- **First-Order Cost of Filtering**: On a $K$-smooth loss, the ZSharp ascent step raises the loss by $\rho\|g_\Omega\|$ up to $K\rho^2/2$, where $g_\Omega \ne 0$ is the filtered gradient, and SAM raises it by at least $\rho(\|g\| - \|g_\Omega\|) - K\rho^2$ more ([`sam_gain_sub_zsharp_gain_ge`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/FilterCost/Ascent.lean)). With the exact gradient, filtering never gives a stronger first-order ascent, and the loss at the ZSharp point underestimates the SAM objective by the same amount ([`samObjective_sub_zsharp_ge`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/FilterCost/Sharpness.lean)).
- **Energy Kept by the Filter**: A layer whose gradient has mean zero keeps at least its proportional share of the squared norm ([`kept_energy_ge_of_mean_zero`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/FilterCost/Energy.lean)). Without that condition no bound in $Q_p$ exists: the filter ranks by distance from the mean, so on a layer of ones with one small coordinate it keeps only the small one ([`exists_filtered_norm_le`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/FilterCost/Energy.lean)).
- **Percentile Filter Sparsity**: The paper's own thresholding rule, formalized by rank counting, retains at most $n - \lceil Q_p n\rceil$ of each layer's $n$ coordinates ([`percentile_mask_sparsity`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Core/PercentileFilters.lean)) — the fixed-fraction guarantee a $z\sigma$ threshold cannot give.
- **Concentration & Infinite-Width Stability**: Discrete vector concentration (Chebyshev) on Z-score mask coverage, plus infinite-width limits: with bounded gradient norms the filtered mean and standard deviation tend to zero — the CLT-substitute program ([`Concentration`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Concentration.lean), [`InfiniteLimit`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/InfiniteLimit.lean)).
- **Filter Statistical Guarantees**: Zero filter bias on symmetric noise whenever the filtered gradient is integrable: $E[\mathrm{filteredGradient}\ \eta] = E[\mathrm{zFilteredEmpiricalMean}\ \eta] = 0$ for a filtered sample mean ([`FilterBias`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/FilterBias.lean)). The inlier filter also keeps a coordinate with probability at least $1 - n\sigma^2/r^2$ when it lies inside the window by $(2 + z)r$ ([`preservation_prob_of_margin`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/PreservationMargin.lean)).
- **Estimator Breakdown Analysis**: The empirical mean has finite-sample breakdown point $1/n$ ([`mean_breakdown_point_zero`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/BreakdownPoint.lean)) while the geometric median's is at least $1/2$, with the matching adversarial side ([`geometric_median_breakdown_point_ge_half`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/BreakdownPoint.lean), [`median_breakdown`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/MedianComparison/Breakdown.lean)); under a strict-majority fixed subset, one movable outlier drives the mean unbounded while the median stays bounded ([`median_bounded_mean_unbounded_one_outlier_of_majority`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/ComparisonResults.lean)).

[`WRITEUP.md`](https://github.com/bangyen/leansharp/blob/main/WRITEUP.md) explains the main findings in a few pages.

## Immediate Roadmap

No theorem is currently planned. The open questions are experimental and are listed at the end of
[`WRITEUP.md`](https://github.com/bangyen/leansharp/blob/main/WRITEUP.md).

## Scope & Limitations

**Fidelity to the paper.** The deterministic update rule `zsharpStep` follows the algorithm of arXiv:2505.02369, with
the percentile taken inside each layer:
`zsharpPerturbation` computes the ascent step from the filtered gradient with the paper's fallback to the
unfiltered direction; the descent uses the *raw* gradient at the perturbed point, since the paper filters
step (i) only — "ZSharp keeps steps (ii) and (iii) identical to SAM"; `percentileTailMask` keeps the
largest absolute Z-scores; statistics are per layer, via a partition `π : ι → Λ` whose fibers are the
layers; and the threshold is the percentile $Q_p$, not a multiple of $\sigma$. Its stochastic
counterpart is `zsharpMinibatchStep`, which reduces to `zsharpStep` when the minibatch gradient is the full
one.

**Per-layer or pooled cutoff.** The paper's equation (3) takes the percentile over the whole vector of Z-scores,
so layers compete for the kept coordinates. Its [official code](https://github.com/YUNBLAK/Sharpness-Aware-Minimization-with-Z-Score-Gradient-Filtering/blob/52764f8fe1147cd6234c89ab999a7f6c6a1a29eb/main.py)
takes a separate percentile in each layer, and `percentileTailMask` follows the code. The pooled reading is
[`pooledTailMask`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Core/PooledFilters.lean). For a single layer the two agree ([`pooledTailMask_const`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Core/PooledFilters.lean)), so
every single-layer result holds for both. The multi-layer theorems are proved for the per-layer cutoff only.

**Step length.** The official code also rescales each layer's filtered step to length $\rho$ separately. The whole
step is then about $\sqrt{k}\rho$ long for $k$ weight tensors, while the paper's equation (4), and this project, use total
length $\rho$. [`WRITEUP.md`](https://github.com/bangyen/leansharp/blob/main/WRITEUP.md) discusses what this means for the paper's comparison with SAM.

Two further conventions are fixed here that the paper leaves open, and both are worth stating plainly. The paper
does not say which percentile convention it uses, so this formalization takes **nearest-rank** with the
paper's strict `>`, encoded by rank counting; ties are therefore kept together, and a constant layer
retains nothing. And the paper's numerical-stability term $\delta = 10^{-8}$ is omitted, since it guards a
floating-point division that cannot underflow over $\mathbb{R}$.

What this does *not* mean is that the paper's theorems are verified. The convergence results here remain
the ones described below — `zsharp_convergence` is geometric convergence to an $O(\rho)$ neighbourhood
under strong convexity, and `minibatch_nonconvex_rate` is a non-convex rate with the shape of the paper's
Theorem 4 but not its statement. The paper's theorem analyses an unnormalized ascent $r\,g$, takes the
descent from the perturbed point, and bounds only the variance of the *filtered* gradient. For that update the stated
bound is false, already on $\|w\|^2/2$ without noise ([`half_point_rate_fails`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Dynamics/HalfPointStep.lean)). The result here
follows the algorithm instead: a normalized ascent of length $\rho$, a descent from $w_t$, and a variance
bound on the raw gradient, which is what the descent uses. It also assumes that each minibatch loss is as
smooth as the full loss, because the ascent step and the descent gradient share a minibatch. The filter
enters both results only through $\|\varepsilon\| \le \rho$, so they hold equally for SAM and do not
show an advantage for filtering. The results that do concern the filter are about the ascent
direction: it is weaker for an exact gradient and can be much better for a sparse gradient in noise. Neither
establishes the paper's empirical claim, which is about generalization.

A layer with two coordinates always ties, so the filter removes both and the step falls back to SAM. The
two-dimensional examples in `Tests` therefore exercise only the fallback; `FloorNecessity` and `SparseSignal`
contain examples with an active filter.

The earlier `z * σ` filters (`zScoreMask`, `zScoreTailMask`, `layerZScoreTailMask`) are retained as library
API: the Chebyshev coverage and sparsity results are stated over them, and the robustness development —
`FilterBias`, `BreakdownPoint`, the median comparisons — stays on the inlier `zScoreMask`. Most of those
proofs are in fact direction-agnostic, resting on the $L_2$ contraction and the evenness of
$|g_i - \mu|$, which every one of these masks shares; the genuinely direction-dependent statements are the
coverage and non-emptiness results, whose duals are separate theorems.

**Robustness.** The filter's robustness guarantee is the bounded-outlier type — the filtered mean stays
bounded when a strict majority of points are fixed and the outliers are bounded
(`z_filtered_empirical_mean_bounded_subset`, `median_and_zfiltered_mean_bounded_subset`). It is not
breakdown-robust in the unbounded sense: a single concentrated outlier vector (σ = 0) passes the per-vector
mask untouched, so the strict finite-sample breakdown point is zero, as for the ordinary mean.

**Scope.** This project verifies the Z-Score filtered SAM algorithm itself — its convergence, stability,
robustness, and the statistical properties of the filter. Within generalization, it develops pointwise and
distributional consequences of an assumed **sharpness** bound (`ZSharpPacBayesBound`), but deliberately does not develop the
full KL-divergence PAC-Bayes risk form (with prior/posterior complexity term) or convergence results that
require idealized assumptions unmet by deep networks; that material is out of scope.

**Heavy-tailed noise.** Rates for expected squares assume bounded variance. Rates in a weaker moment need only a
finite $p$-th moment with $p > 1$, which covers centred $\alpha$-stable noise with $\alpha > 1$ but not Cauchy
noise. Bounded variance is necessary for bounds on expected squares: with infinite
variance, one step on a strongly convex loss already has infinite expected squared gradient norm
([`second_moment_gradient_eq_top`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Minibatch/InfiniteVariance.lean)). The filter-bias results need symmetry and an integrable filtered
gradient. That holds for symmetric noise with a finite mean, such as $\alpha$-stable noise with $\alpha > 1$, but
can fail for Cauchy noise: in one dimension the filter leaves its input unchanged.

**CLT.** The discrete Z-score mask is a discontinuous function, so a classical Central Limit Theorem for the
filtered gradient is not formally derivable here. Instead, the project provides non-asymptotic concentration
(discrete Chebyshev) and infinite-width filtered-statistic domination as the CLT substitute — formalized in
`Theory/Concentration` and `Theory/InfiniteLimit`.

## Installation & Building

Make sure you have [elan](https://github.com/leanprover/elan) installed for Lean 4 version management.

```bash
git clone --recurse-submodules https://github.com/bangyen/leansharp.git
cd leansharp
lake exe cache get  # Downloads the pre-compiled Mathlib libraries
lake build
```

## Contributing
This repo uses standard Mathlib naming conventions. If you're a Lean 4 wizard interested in ML optimization theory, feel free to submit PRs targeting the roadmap!

## Citation

If you use this work in your research, please cite:

```bibtex
@misc{pham_leansharp_2026,
  author = {Pham, Bangyen},
  title = {LeanSharp: Formal Verification of Sharpness-Aware Minimization with Z-Score Gradient Filtering in Lean 4},
  year = {2026},
  url = {https://github.com/bangyen/leansharp}
}
```
