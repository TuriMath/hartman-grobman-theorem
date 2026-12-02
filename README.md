# Hartman–Grobman theorem

Let `u*` be a hyperbolic equilibrium of the smooth autonomous system `du/dt = f(u)` on `ℝⁿ`, that is `f(u*) = 0` and the Jacobian `A` of `f` at `u*` has no eigenvalue with real part `0`. Then there is a neighbourhood `N` of `u*` and a homeomorphism `h` from `N` onto an open subset of `ℝⁿ` with `h(u*) = 0`, such that on `N` the flow of `du/dt = f(u)` is conjugated by `U = h(u)` to the flow of the linearization `dU/dt = AU`. In Lean, `h` is an `OpenPartialHomeomorph`, and conjugacy means `h (γ t) = exp(tA) h(γ 0)` for every solution `γ` that stays in `N` between times `0` and `t` (forwards or backwards).

**Source:** Hartman 1960, Grobman 1959; Wikipedia, "Hartman–Grobman theorem" (Main theorem); Guckenheimer–Holmes, Thm 1.3.1.
**Status:** verified, Tier 3.

## What is checked

`Theorems/HartmanGrobman/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Mathlib has no hyperbolic splitting or linearization theory, so about 3000 lines are built from scratch:

1. Splitting of a real hyperbolic matrix into stable and unstable parts, with adapted norms (via `Module.End` generalized eigenspaces).
2. A Lipschitz cut-off, the global flow of a bounded Lipschitz perturbation of a linear field, and its time-one map.
3. The discrete Hartman–Grobman theorem, by a contraction on bounded maps, with uniqueness among bounded perturbations of the identity.
4. Flow-level conjugacy via that uniqueness, restriction to a ball where the cut-off is inactive, and ODE uniqueness to identify the local solutions of statement A with flow orbits.

Main Mathlib lemmas: `NormedSpace.exp`, `dist_le_of_trajectories_ODE`, `ODE_solution_unique_of_mem_Icc_right`, `IsPicardLindelof`, `Submodule.prodEquivOfIsCompl`, `OpenPartialHomeomorph.trans`, `BoundedContinuousFunction`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
