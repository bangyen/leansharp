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
- **Conditional Stochastic Rates**: $O(1/T)$ from an assumed per-step contraction, and $O(1/\sqrt{T})$ for non-convex objectives from an assumed descent envelope. Both concern the older `stochasticZSharpStep`, which is not the paper's update (see [Scope & Limitations](#scope--limitations)).
- **Unified Alignment Framework**: The [`AlignmentCondition`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Alignment.lean) bridge linking deterministic gradient geometry to stochastic Z-score filtering.
- **Sharpness Bound Comparison**: If the population risk satisfies the filtered sharpness bound ([`ZSharpPacBayesBound`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/PacBayes.lean)), it satisfies the standard SAM one, by the filter's $L_2$ contraction; the filtered bound also integrates to an expected-risk form. The bound itself is a hypothesis, not a proved generalization guarantee.
- **Supermartingale Convergence**: Almost-sure convergence of the objective when it is assumed to be an $L^1$-bounded supermartingale ([`zsharp_heavy_tail_convergence`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Convergence/HeavyTail.lean)). The statement also carries Cauchy or $\alpha$-stable tail hypotheses, but the proof does not use them.
- **Percentile Filter Sparsity**: The paper's own thresholding rule, formalized by rank counting, retains at most $n - \lceil Q_p n\rceil$ of each layer's $n$ coordinates ([`percentile_mask_sparsity`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Core/PercentileFilters.lean)) — the fixed-fraction guarantee a $z\sigma$ threshold cannot give.
- **Concentration & Infinite-Width Stability**: Discrete vector concentration (Chebyshev) on Z-score mask coverage, plus infinite-width filtered-norm/mean/std domination under convergent gradient norms — the CLT-substitute program ([`Concentration`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Concentration.lean), [`InfiniteLimit`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/InfiniteLimit.lean)).
- **Filter Statistical Guarantees**: Zero filter bias on symmetric heavy-tailed noise (Cauchy, $\alpha$-stable): $E[\mathrm{filteredGradient}\ \eta] = E[\mathrm{zFilteredEmpiricalMean}\ \eta] = 0$ for the sample estimator the algorithm uses ([`FilterBias`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/FilterBias.lean)).
- **Estimator Breakdown Analysis**: The empirical mean has finite-sample breakdown point $1/n$ ([`mean_breakdown_point_zero`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/BreakdownPoint.lean)) while the geometric median's is at least $1/2$, with the matching adversarial side ([`geometric_median_breakdown_point_ge_half`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/BreakdownPoint.lean), [`median_breakdown`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/MedianComparison/Breakdown.lean)); under a strict-majority fixed subset, one movable outlier drives the mean unbounded while the median stays bounded ([`median_bounded_mean_unbounded_one_outlier_of_majority`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Theory/Robustness/ComparisonResults.lean)).
- **SAM Non-Convex Rate**: The conditional $O(1/\sqrt{T})$ result with explicit $2L^2\rho^2$ perturbation penalty ([`sam_nonconvex_rate_complete`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Foundations/Schedules/SamNonconvex.lean), [`SAMDescent`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Convergence/Process/SamDescent.lean), [`SAMOracle`](https://github.com/bangyen/leansharp/blob/main/LeanSharp/Stochastic/Foundations/SAMOracle.lean)).

## Immediate Roadmap

| Task | Priority | Details |
| :--- | :--- | :--- |
| **Retire the Old Stochastic Step** | Medium | The results over `stochasticZSharpStep` are conditional and concern a different algorithm. Port what is worth keeping to `zsharpMinibatchStep` and remove the rest. |
| **Use the Heavy-Tail Oracle** | Medium | `zsharp_heavy_tail_convergence` assumes the supermartingale property and ignores its tail bound. Either derive the former from the latter or drop the oracle from the statement. |
| **Unbounded Heavy-Tailed Witness** | Low | The $\alpha$-stable and Cauchy oracles are only instantiated with constant noise. Mathlib's `paretoMeasure` is a candidate for a genuinely polynomial-tailed one. |

## Scope & Limitations

**Fidelity to the paper.** The deterministic update rule `zsharpStep` matches the algorithm of arXiv:2505.02369:
`zsharpPerturbation` computes the ascent step from the filtered gradient with the paper's fallback to the
unfiltered direction; the descent uses the *raw* gradient at the perturbed point, since the paper filters
step (i) only — "ZSharp keeps steps (ii) and (iii) identical to SAM"; `percentileTailMask` keeps the
largest absolute Z-scores; statistics are per layer, via a partition `π : ι → Λ` whose fibers are the
layers; and the threshold is the percentile $Q_p$, not a multiple of $\sigma$. Its stochastic
counterpart is `zsharpMinibatchStep`, which reduces to `zsharpStep` when the minibatch gradient is the full
one. The older `stochasticZSharpStep` is a different algorithm: it filters the descent gradient with the
inlier `zScoreMask`.

Two conventions are fixed here that the paper leaves open, and both are worth stating plainly. The paper
does not say which percentile convention it uses, so this formalization takes **nearest-rank** with the
paper's strict `>`, encoded by rank counting; ties are therefore kept together, and a constant layer
retains nothing. And the paper's numerical-stability term $\delta = 10^{-8}$ is omitted, since it guards a
floating-point division that cannot underflow over $\mathbb{R}$.

What this does *not* mean is that the paper's theorems are verified. The convergence results here remain
the ones described below — `zsharp_convergence` is geometric convergence to an $O(\rho)$ neighbourhood
under strong convexity, and `minibatch_nonconvex_rate` is a non-convex rate with the shape of the paper's
Theorem 4 but not its statement. The paper's theorem analyses an unnormalized ascent $r\,g$, takes the
descent from the perturbed point, and bounds only the variance of the *filtered* gradient. The result here
follows the algorithm instead: a normalized ascent of length $\rho$, a descent from $w_t$, and a variance
bound on the raw gradient, which is what the descent uses. It also assumes that each minibatch loss is as
smooth as the full loss, because the ascent step and the descent gradient share a minibatch. The filter
enters both results only through $\|\varepsilon\| \le \rho$, so they hold equally for SAM and do not
show an advantage for filtering.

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

**Conditional SAM rate.** `sam_nonconvex_rate_complete` concerns `stochasticZSharpStep` and holds conditional
on the `SAMDescentEnvelope` premise, which is not derived for that step. `minibatch_nonconvex_rate` needs no
such premise. Its $6K^2\rho^2$ floor does not decay with $T$, whereas the assumed envelope makes the
perturbation penalty decay like $1/\sqrt{T}$.

**Heavy-tail oracles.** The `AlphaStableProbabilityOracle`/`CauchyProbabilityOracle` predicates are
polynomial-tail *upper bounds* (`ℙ[‖ξ‖ ≥ r] ≤ C/r^α`), and any bounded noise satisfies them. The heavy-tail
convergence theorem does not use them at all: it assumes that the objective is an $L^1$-bounded
supermartingale, which already implies almost-sure convergence.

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
