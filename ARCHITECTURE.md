# LeanSharp Architecture

This document provides a technical overview of the `LeanSharp` project's design patterns and core abstractions. It is intended for developers who wish to contribute to the formal verification of Sharpness-Aware Minimization (SAM).

## Core Abstractions

### Parameter Space (`W`)
The project uses `W ι` (equivalent to `EuclideanSpace ℝ ι`) as the primary representation for parameter tensors. This allows for a unified treatment of weights, gradients, and perturbations as vectors in an inner product space.

### Layer and Chain
The project models neural networks as a composition of abstract layers.

- **`Layer In Out`**: A structure containing the parameter dimension (`ParamDim`), a forward pass, and a backward pass.
- **`Chain In Out`**: An inductive type representing a sequence of layers.
- **`ChainData c`**: A type-indexed structure that stores the actual parameters (of type `W`) for each layer in a `Chain`.

> [!TIP]
> When implementing a new layer, ensure you define a corresponding `ParamDim` and provide a `Fintype` instance for it. This allows the `Layer` structure to automatically manage the parameter space.

## Statistical Filtering Framework

Z-Score filtering is implemented via three core operators in `LeanSharp.Core.Filters`:

1.  **`zScoreMask g z`**: Generates a boolean-valued vector in $\{0, 1\}^d$. It marks components that deviate from the vector mean by more than `z` standard deviations.
2.  **`hadamard a b`**: Performs element-wise multiplication, used to apply masks to gradient tensors.
3.  **`filteredGradient g z`**: Returns the product of the gradient and its Z-score mask.

The framework provides proofs for **Mask Contraction** ($\|g_{filt}\| \le \|g\|$) and **Non-emptiness** (the filter preserves at least one component for $z \ge 1$).

## The Alignment Bridge

The `AlignmentCondition` links the geometry of the loss landscape to the behavior of the gradient filter.

- **`AlignmentCondition`**: Defines when a descent direction is "well-aligned" with the global minimum.
- **`alignment_filtered_gradient`**: A core theorem proving that Z-score filtering preserves alignment under specific signal-noise conditions.
- **`not_forall_alignment_of_pos_radius`**: For $\rho > 0$, `AlignmentCondition` cannot hold along the ZSharp update at every point of a smooth strongly convex loss. `zsharp_convergence` therefore does not assume it and proves convergence to an $O(\rho)$ neighbourhood instead.

## The Minibatch Step

`LeanSharp.Stochastic.Minibatch` holds the stochastic theory of the paper's update.

- **`zsharpMinibatchStep G w`**: One update from a minibatch gradient field `G : W ι → W ι`, evaluated at `w` for the filtered ascent and at the perturbed point for the raw descent.
- **`MinibatchOracle`**: The assumptions on the random fields along the iterates: per-sample smoothness, conditional unbiasedness and bounded conditional variance. Integrability of the iterates is derived, not assumed.
- **`sampledMean`**: The expectation over a fair choice between two samples at every step, defined by recursion. `FloorNecessity` uses it to show that a fixed radius prevents convergence.
- **`minibatch_step_descent`**: A pathwise bound that is linear in the noise and its square, so the conditional and expected bounds follow by taking expectations.
- **`minibatchPotential`**: The suboptimality plus all penalties still to come, a supermartingale that yields almost-sure convergence of the loss.

## What Filtering Costs

`LeanSharp.Theory.FilterCost` compares the filtered ascent step with SAM's.

- **`inner_zsharpAscent`**: A $0/1$ mask satisfies $\langle g, g_\Omega\rangle = \|g_\Omega\|^2$, so the first-order gain is exactly $\rho\|g_\Omega\|$ when the filter keeps something nonzero.
- **`outlierGradient`**: The worst case, a layer of ones with one small coordinate. The filter ranks by distance from the layer mean and keeps only the small one.

## When Filtering Helps

`LeanSharp.Theory.SparseSignal` drives both ascent steps with a noisy gradient `s + ξ` and measures the gain along the true gradient `s`.

- **`filter_recovers_support`**: The filter keeps exactly the support of `s` when signal entries exceed $4\tau$ plus twice the layer's mean signal, the noise is bounded by $\tau$, and the percentile matches.
- **`samAscent_gain_le_zsharpAscent_gain`**: Removing only noise leaves the inner product with `s` unchanged and shrinks the norm, so the normalized step gains more.

## Radius and Convergence

- **`HasTaylorHessian`**: The gradient is linear up to a quadratic error with symmetric slope. A Lipschitz Hessian provides it.
- **`inner_perturbed_gradient_ge`**: The first-order effect of the ascent step on the distance to the optimum is $\langle\varepsilon, \nabla L(w)\rangle \ge 0$, which is why the neighbourhood shrinks to order $\rho^4$ when curvature varies slowly.
- **`percentileTailMask_eventually_eq`**: Without ties the mask is locally constant, which makes the implicit penalty differentiable.

## Stability Certificates

To support Hessian-based analysis, LeanSharp enforces regularity constraints through `StabilityCertificate`.

- **`StabilityCertificate α β`**: Bundles a mapping `f: α → β` with a Lipschitz constant `K` and a proof of $C^2$ smoothness (`ContDiff ℝ 2`).
- **Composition**: Certificates are composable; the composition of two $C^2$ layers is guaranteed to be $C^2$ with a product Lipschitz constant.

## Proof Automation

### `zsharp_solve`
To simplify proofs involving Z-score filtering and Hadamard products, use the `zsharp_solve` tactic. It automates:
1. Unfolding of core filtering definitions (`filteredGradient`, `zScoreMask`).
2. Simplification of `WithLp` and `EuclideanSpace` projections.
3. Case splitting on `if-then-else` blocks (common in filtering logic).
4. Terminal calls to `linarith`, `positivity`, and `aesop`.

## Project Structure

- `LeanSharp/Core`: Foundations (Landscape, Models, Stats, Filters).
- `LeanSharp/Theory`: Mathematical proofs.
    - `Alignment.lean`: The core bridge theory and certificates.
    - `Robustness/`: Generalization bounds (PAC-Bayes) and breakdown analysis.
    - `Structural/`: Layer-specific regularity and invariance properties.
    - `Dynamics.lean`: Convergence and stability over time.
- `LeanSharp/Layers`: Specific neural network components (Linear, ReLU, Normalization).
- `LeanSharp/Tactic`: Custom proof automation.
- `Tests/`: Structural and functional verification.
