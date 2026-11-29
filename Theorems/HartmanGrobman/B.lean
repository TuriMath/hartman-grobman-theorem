import Mathlib

/-!
# Hartman–Grobman theorem — statement B (Gauss, blind formalization)

Source (Wikipedia, "Hartman–Grobman theorem", Main theorem; see issue #1), mapped line by line:

* "state u(t) ∈ ℝⁿ"                         → the state space is `Fin n → ℝ`, any `n : ℕ`.
* "smooth map f : ℝⁿ → ℝⁿ"                  → `ContDiff ℝ ∞ f` (C^∞, not analytic).
* "equilibrium state u*, f(u*) = 0"         → point `p` with `f p = 0`.
* "Jacobian matrix A = [∂fᵢ/∂xⱼ] at u*"     → `jacobian f p`, entry `(i, j)` is the derivative of
                                               `s ↦ fᵢ(p with j-th coordinate set to s)` at `s = pⱼ`.
* "no eigenvalue with real part zero"       → `IsHyperbolic`: every complex eigenpair `A v = z v`,
                                               `v ≠ 0`, of `A` (viewed over ℂ) has `z.re ≠ 0`.
* "a neighbourhood N of u*"                 → `IsOpen N ∧ p ∈ N`.
* "homeomorphism h : N → ℝⁿ" (onto its open image) → `h` continuous on `N`, image `h '' N` open,
                                               and a left inverse `g` on `N` continuous on `h '' N`.
* "h(u*) = 0"                               → `h p = 0`.
* "in N the flow of du/dt = f(u) is topologically conjugate by U = h(u) to the flow of dU/dt = AU"
      → for every solution `γ` of `γ' = f γ` on the interval between `0` and `t` that starts at
        `u ∈ N` and stays in `N` on that interval, and every solution `U` of the linear system
        `U' = A U` with `U 0 = h u`, we have `h (γ t) = U t`. (No global flow is assumed:
        solutions are only required on the time interval where they stay in `N`.)
        The linear flow is phrased through its ODE, not through `exp (t • A)`; the sanity section
        shows such `U` always exist (`U s = exp (s • A) *ᵥ v`), so this is not vacuous.
        Only the direction "nonlinear orbit in N ↦ linear orbit" is stated; the reverse direction
        follows from it because `h` is a homeomorphism of `N` onto the open set `h '' N`.
* `Fin n → ℝ` carries the product (sup-norm) topology, which is the usual topology of ℝⁿ.
-/

namespace TuriMath.HartmanGrobman.B

open scoped ContDiff
open Matrix

/-- Jacobian matrix of `f` at `p` via partial derivatives: entry `(i, j)` is `∂fᵢ/∂xⱼ (p)`. -/
noncomputable def jacobian {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (p : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => deriv (fun s : ℝ => f (Function.update p j s) i) (p j)

/-- A real square matrix is hyperbolic: none of its complex eigenvalues has real part zero. -/
def IsHyperbolic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (z : ℂ) (v : Fin n → ℂ), v ≠ 0 → (A.map (fun x : ℝ => (x : ℂ))) *ᵥ v = z • v → z.re ≠ 0

/-- Hartman–Grobman: near a hyperbolic equilibrium, the flow of `u' = f u` is topologically
conjugate to the flow of its linearization `U' = A U`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (p : Fin n → ℝ),
    ContDiff ℝ ∞ f → f p = 0 → IsHyperbolic (jacobian f p) →
    ∃ (N : Set (Fin n → ℝ)) (h g : (Fin n → ℝ) → (Fin n → ℝ)),
      IsOpen N ∧ p ∈ N ∧
      ContinuousOn h N ∧ IsOpen (h '' N) ∧ ContinuousOn g (h '' N) ∧ (∀ x ∈ N, g (h x) = x) ∧
      h p = 0 ∧
      ∀ (u : Fin n → ℝ) (t : ℝ) (γ U : ℝ → (Fin n → ℝ)),
        u ∈ N → γ 0 = u →
        (∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt γ (f (γ s)) (Set.uIcc 0 t) s) →
        (∀ s ∈ Set.uIcc 0 t, γ s ∈ N) →
        U 0 = h u → (∀ s, HasDerivAt U (jacobian f p *ᵥ U s) s) →
        h (γ t) = U t

/-! ## Sanity section -/

section Sanity

/-- Solutions of the linear system always exist: `U s = exp (s • A) *ᵥ v` solves `U' = A U`,
`U 0 = v`. So the universally quantified `U` in `Statement` is never vacuous. -/
theorem linear_solution_exists {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∃ U : ℝ → (Fin n → ℝ), U 0 = v ∧ ∀ s, HasDerivAt U (A *ᵥ U s) s := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨fun s => NormedSpace.exp (s • A) *ᵥ v, by simp, fun s => ?_⟩
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ v
        map_add' := fun M N => Matrix.add_mulVec M N v
        map_smul' := fun c M => Matrix.smul_mulVec c M v }
  have := L.hasFDerivAt.comp_hasDerivAt s hE
  show HasDerivAt _ (A *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) s
  rw [Matrix.mulVec_mulVec]
  exact this


/-- Helper: `a * w = z * w` with `Re z ≠ Re a` forces `w = 0`. -/
theorem eq_zero_of_mul_eq {a z w : ℂ} (h : a * w = z * w) (hz : z.re ≠ a.re) : w = 0 := by
  have h' : (a - z) * w = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact absurd (by simpa using congrArg Complex.re (sub_eq_zero.1 h'')) (Ne.symm hz)
  · exact h''

/-- The saddle field `f (x, y) = (x, -y)` on ℝ². -/
def saddle (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, -x 1]

theorem saddle_contDiff : ContDiff ℝ ∞ saddle := by
  unfold saddle
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simpa using contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0
  · simpa using (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).neg

theorem saddle_zero : saddle 0 = 0 := by
  ext i; fin_cases i <;> simp [saddle]

/-- Its Jacobian at the origin is `diag(1, -1)`, as ∂fᵢ/∂xⱼ predicts. -/
theorem saddle_jacobian : jacobian saddle 0 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, saddle, deriv_const]

/-- `diag(1, -1)` is hyperbolic: its eigenvalues are `1` and `-1`. -/
theorem diag_hyperbolic : IsHyperbolic !![(1 : ℝ), 0; 0, -1] := by
  intro z v hv hEig hre
  have h0 := congrFun hEig 0
  have h1 := congrFun hEig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  simp at h0 h1
  apply hv
  ext i
  fin_cases i
  · exact eq_zero_of_mul_eq (a := 1) (by simpa using h0) (by simp [hre])
  · exact eq_zero_of_mul_eq (a := -1) (by simpa using h1) (by simp [hre])

/-- All hypotheses of `Statement` hold at once (saddle point at the origin of ℝ²). -/
example : ContDiff ℝ ∞ saddle ∧ saddle 0 = 0 ∧ IsHyperbolic (jacobian saddle 0) :=
  ⟨saddle_contDiff, saddle_zero, saddle_jacobian ▸ diag_hyperbolic⟩

/-- Concrete case: the rotation `[[0, -1], [1, 0]]` (a centre) is not hyperbolic:
`v = (1, -i)` is an eigenvector with eigenvalue `i`, real part `0`. -/
example : ¬ IsHyperbolic !![(0 : ℝ), -1; 1, 0] := by
  intro hH
  refine hH Complex.I ![1, -Complex.I] ?_ ?_ (by simp)
  · intro h; have := congrFun h 0; simp at this
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Concrete case: in dimension 1 the zero matrix (`u' = 0`) is not hyperbolic (eigenvalue `0`). -/
example : ¬ IsHyperbolic (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro hH
  exact hH 0 ![1] (by intro h; have := congrFun h 0; simp at this) (by ext i; simp) (by simp)

/-- Concrete case: in dimension 1, `u' = -u` is hyperbolic (eigenvalue `-1`). -/
example : IsHyperbolic !![(-1 : ℝ)] := by
  intro z v hv hEig hre
  have h0 := congrFun hEig 0
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h0
  simp at h0
  apply hv; ext i; fin_cases i
  exact eq_zero_of_mul_eq (a := -1) (by simpa using h0) (by simp [hre])

end Sanity

end TuriMath.HartmanGrobman.B
