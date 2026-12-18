# Gaussian mixture density estimation in Lean 4

The main pdf is https://github.com/AlkisK/optimal_density_estimation_GMMs/blob/main/optimal_density_GMM.pdf

The main result is **`GMM.Full.iid_gaussian_mixtures` in `GMMIID.lean`**. It treats every \(d,k\ge1\), \(0<\varepsilon\le1\), arbitrary means, positive definite covariance matrices, and nonnegative weights summing to one. It requires no lower bound on the weights or covariance eigenvalues, and no component separation.

## Statistical guarantee

The estimator `GMM.Full.iidLearner hd hk ε` takes a finite array of observations and independent internal randomness. The input law is the product of the i.i.d. mixture law and the auxiliary law of the directions and the fitting seed. The definition of the estimator has no access to the mixture parameters.

The theorem proves joint measurability, normalization of the output density on every input, and
\[
 \Pr\!\left[\frac12\int |p(x)-\widehat p(x)|\,dx\le\varepsilon\right]\ge\frac9{10},
 \qquad
 \#\text{target draws}\le (10^{12}dk)^{487010k}\varepsilon^{-2}.
\]

The constants are sufficient upper bounds. The learner uses the original uniform cube directions without rounding, and the comparison proof uses the infinite Hermite series. The earlier rounded-direction variant in `GMM.Concrete` and the alternative Taylor proof remain in the project. The audit checks that the main proof depends on the unrounded reconstruction and the infinite series.

## Where to start

| Question | Lean name, relative to `GMM.Full` | Source |
|---|---|---|
| What is the estimator on i.i.d. samples? | `iidLearner`, `iid_gaussian_mixtures`, `draw_law` | GMMIID.lean |
| How many mixture observations does it take? | `DrawIndex`, `drawEquiv`, `sample_count_exact`, `sample_count` | GMMGuarantees.lean |
| What do the two reference theorems say? | `one_threshold`, `adaptive_references` | GMMGuarantees.lean |
| Why are adaptive choices valid? | `stage_past`, `next_level`, `conditional_bound`, `coarse_bound` | GMMFull.lean |
| How do the local successes certify the tree? | `valid_tree`, `execute_spec`, `prefix_width` | GMMFullTree.lean |
| Which work assumptions remain? | `charged_time` | GMMFull.lean |

## Computation

`GMM.Full.charged_time` bounds a supplied operation count by
\[
 b^{k(s+400000+(D+2)+7003+120010)}\varepsilon^{-2}\log(2/\varepsilon)
\]
under the three implementation bounds `hcalls`, `hpr`, and `ht₂`, along with the stated numeric hypotheses. These cover node processing, pruning and final fitting. The statistical result is independent of these hypotheses.

The code formalizes mathematical functions over exact reals. It does not verify an end-to-end finite-time implementation of the feasibility decisions, search, projection, or sampling. The checked abort condition specifies the returned list. A cost proof would also need a traversal that stops charging work as soon as an overflow occurs. See `COVERAGE.md` for the eight proof components and the remaining implementation issues.

## Verification

Use Lean 4.35.0 and the mathlib revision pinned in `lakefile.toml`. With elan installed, run the following from the extracted project directory.

```sh
sh verify.sh
```

The first invocation needs network access for dependencies. The recorded checks used the matching precompiled mathlib cache and a local Lean search path. They did not test downloading a fresh mathlib checkout. The source modules were checked individually with Lean before the all-module dependency audit. `checks/` contains their output, the audit result and SHA-256 hashes. `INDEX.md` lists statements and their line numbers.

The audit rejects every project axiom and every transitive dependency outside `propext`, `Classical.choice` and `Quot.sound`. It inspects private and generated declarations and checks the project dependency graph of the final theorem and estimator. Read the theorem statements for the hypotheses and scope. Classical choice, exact real arithmetic and existence proofs occur in this code.

## Source map

| File | Contents |
|---|---|
| GMM.lean | Original reductions, Gaussian moments, finite algorithms, tree invariants, schedule and costs |
| GMMHeat.lean | Root counts, branch analysis, exceptional times, general cut and transport |
| GMMReferences.lean | Randomized reconstruction, scalar bisection, pilot coordinates and concentration |
| GMMTaylor.lean | Hermite basis, finite Taylor approximation and PSD comparison |
| GMMConcentration.lean | VC growth, entropy, chaining, empirical events and windowed moments |
| GMMGaussian.lean | Nonsingular Gaussian model, aligned coordinates, sampling envelope, padded estimator |
| GMMExtras.lean | Polynomial constraints, query traces, cache, matrix windows, projection laws and boosting |
| GMMNode.lean | Measurable reference selection, projection, envelope sampling, fitting, TV, fresh node trials and a conditional reduction |
| GMMGeometry.lean | Inverse window, charts, transport between charts, central regions, terminal laws and volume |
| GMMWindow.lean | Concrete tree, window law, bisection measurability, rounded directions |
| GMMHermite.lean | Infinite series, tails, rotation and Gaussian PSD inputs |
| GMMSearch.lean | Deterministic tree correctness, measurable charts, product probability induction |
| GMMAdaptive.lean | Fresh sampling by slot, causal histories, measurable frontiers and multiscale reduction |
| GMMMain.lean | Rounded-direction estimator, shared numerical parameters and sample budget |
| GMMLabels.lean | Exact parameter labels and distinct pilot and direction slots |
| GMMSymbols.lean | Exact reconstruction from continuous directions, measurable split axes, voting and clustering |
| GMMFullTree.lean | Unrounded tree correctness, past observations, adaptive selection and measurability |
| GMMFull.lean | Unrounded statistical theorem, multiscale estimator and separate work implication |
| GMMGuarantees.lean | Standalone reference theorems and the exact number of target draws |
| GMMIID.lean | Product measure identification and final i.i.d. theorem |
| Audit.lean | Checks axioms in all twenty proof modules and the dependencies of the final learner and theorem |
