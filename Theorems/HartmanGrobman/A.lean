import Mathlib

/-!
# Hartman–Grobman theorem: statement A (Noether)

Source: Wikipedia, "Hartman–Grobman theorem", section "Main theorem" (quoted in TuriMath/hartman-grobman-theorem#1).
Grobman (1959), Hartman (1960); Guckenheimer–Holmes, Thm 1.3.1.
-/

open scoped ContDiff Matrix

namespace TuriMath.HartmanGrobman.A

/-- The Jacobian matrix `[∂fᵢ/∂xⱼ]` of `f : ℝⁿ → ℝⁿ` at `x`: entry `(i, j)` is the `i`-th coordinate of the
derivative of `f` at `x` applied to the `j`-th standard basis vector. -/
noncomputable def jacobian {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (Pi.single j 1) i

/-- A real square matrix is hyperbolic if none of its (complex) eigenvalues, i.e. the complex roots of its
characteristic polynomial, has real part `0`. -/
def IsHyperbolic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≠ 0

/-- **Hartman–Grobman theorem.** Line by line against the source quote:

* "state u(t) ∈ ℝⁿ": states are `Fin n → ℝ`, for every `n : ℕ`. (The product topology and smooth structure are
  those of ℝⁿ; the choice of norm on ℝⁿ affects none of the notions used.)
* "du/dt = f(u) for some smooth map f : ℝⁿ → ℝⁿ": `f` with `ContDiff ℝ ∞ f`. Smooth = C^∞ (`∞`, not the
  analytic `ω`), per the issue's note.
* "hyperbolic equilibrium state u*: f(u*) = 0": `f u₀ = 0`.
* "the Jacobian matrix A = [∂fᵢ/∂xⱼ] of f at state u*": `A = jacobian f u₀`.
* "has no eigenvalue with real part equal to zero": `IsHyperbolic A`, eigenvalues taken over ℂ as roots of
  the characteristic polynomial.
* "there exists a neighbourhood N of the equilibrium u* and a homeomorphism h : N → ℝⁿ": an
  `OpenPartialHomeomorph` `h` of ℝⁿ with `N = h.source` open and `u₀ ∈ N`; `h` is a homeomorphism from `N` onto
  `h.target`. (`h.target` open is no extra demand: by invariance of domain the image of an open set of ℝⁿ under
  an injective continuous map is open.)
* "h(u*) = 0": `h u₀ = 0`.
* "in the neighbourhood N the flow of du/dt = f(u) is topologically conjugate by U = h(u) to the flow of its
  linearization dU/dt = AU": for every `u ∈ N`, every time `t : ℝ` (forward or backward) and every solution `γ`
  of `du/dt = f(u)` on the closed interval between `0` and `t` with `γ 0 = u` that stays in `N` on that interval,
  `h (γ t) = exp (t • A) *ᵥ h u`, where `exp (t • A)` is the matrix exponential, the time-`t` map of
  `dU/dt = AU`. Solutions are quantified over rather than taken from a global flow, so no global existence is
  assumed (f smooth gives uniqueness, so this is the flow wherever it exists). Derivatives at the interval
  endpoints are one-sided (`HasDerivWithinAt` on `Set.uIcc 0 t`).
-/
def Statement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : Fin n → ℝ),
    ContDiff ℝ ∞ f →
    f u₀ = 0 →
    IsHyperbolic (jacobian f u₀) →
    ∃ h : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      u₀ ∈ h.source ∧ h u₀ = 0 ∧
      ∀ (u : Fin n → ℝ) (t : ℝ) (γ : ℝ → (Fin n → ℝ)),
        u ∈ h.source →
        γ 0 = u →
        (∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt γ (f (γ s)) (Set.uIcc 0 t) s) →
        (∀ s ∈ Set.uIcc 0 t, γ s ∈ h.source) →
        h (γ t) = NormedSpace.exp (t • jacobian f u₀) *ᵥ h u

/-! ## Sanity section

The hypotheses of `Statement` can all hold at once: in ℝ¹, `f u = u` is smooth, vanishes at `0`, and its
Jacobian at `0` is the identity matrix, whose only eigenvalue `1` has real part `1 ≠ 0`. -/

example : ContDiff ℝ ∞ (fun u : Fin 1 → ℝ => u) ∧ (fun u : Fin 1 → ℝ => u) 0 = 0 ∧
    IsHyperbolic (jacobian (fun u : Fin 1 → ℝ => u) 0) := by
  refine ⟨contDiff_id, rfl, ?_⟩
  have hJ : jacobian (fun u : Fin 1 → ℝ => u) 0 = 1 := by
    ext i j
    simp [jacobian, Pi.single_apply, Matrix.one_apply]
  intro μ hμ
  rw [hJ, Matrix.map_one _ (map_zero _) (map_one _), Matrix.charpoly_one] at hμ
  simp [Polynomial.IsRoot, sub_eq_zero] at hμ
  simp [hμ]

/-- A saddle matrix (eigenvalues `1` and `-1`, the Jacobian of `(x, y) ↦ (x, -y)` at `0`) is hyperbolic too,
so the hyperbolicity condition is not just "all eigenvalues on one side". -/
example : IsHyperbolic (Matrix.diagonal ![(1 : ℝ), -1]) := by
  intro μ hμ
  rw [Matrix.diagonal_map (map_zero _), Matrix.charpoly_diagonal] at hμ
  simp [Polynomial.IsRoot, Fin.prod_univ_two, sub_eq_zero] at hμ
  rcases hμ with rfl | h
  · simp
  · rw [eq_neg_of_add_eq_zero_left h]; simp

/-- The predicate is not vacuous: the zero matrix (eigenvalue `0`) is not hyperbolic. -/
example : ¬ IsHyperbolic (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro h
  apply h 0 _ rfl
  rw [Matrix.map_zero _ (map_zero _), Matrix.charpoly_zero]
  simp

end TuriMath.HartmanGrobman.A
