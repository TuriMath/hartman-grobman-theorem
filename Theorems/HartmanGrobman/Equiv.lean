import Theorems.HartmanGrobman.A
import Theorems.HartmanGrobman.B

/-!
# Hartman–Grobman: statements A and B are equivalent (Euler)

The proof matches the two statements piece by piece:
* the two Jacobians agree for differentiable `f` (`jacobian_eq`);
* the two notions of hyperbolic agree (charpoly roots ↔ eigenvectors, `hyperbolic_iff`);
* an `OpenPartialHomeomorph` is the same data as `(N, h, g)` with `h`, `g` continuous, `g` left inverse,
  `h '' N` open (`A → B` takes `N = h.source`, `g = h.symm`; `B → A` builds the partial homeomorphism);
* the linear flow `exp (t • A) *ᵥ ·` is the unique solution of `U' = A U` (ODE uniqueness).
-/

open scoped ContDiff Matrix

namespace TuriMath.HartmanGrobman

theorem jacobian_eq {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f x) : A.jacobian f x = B.jacobian f x := by
  ext i j
  simp only [A.jacobian, B.jacobian, Matrix.of_apply]
  have h1 : HasDerivAt (fun s : ℝ => Function.update x j s) (Pi.single j 1) (x j) := by
    have : HasDerivAt (fun s : ℝ => x + (s - x j) • (Pi.single j (1 : ℝ) : Fin n → ℝ))
        ((1 : ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ)) (x j) :=
      (((hasDerivAt_id (x j)).sub_const (x j)).smul_const _).const_add x
    rw [one_smul] at this
    convert this using 1
    funext s
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hx : Function.update x j (x j) = x := Function.update_eq_self j x
  have h2 : HasDerivAt (f ∘ fun s : ℝ => Function.update x j s) (fderiv ℝ f x (Pi.single j 1)) (x j) := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
      rw [hx]; exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (x j) h1
  have h3 := (hasDerivAt_pi.1 h2) i
  exact h3.deriv.symm

theorem root_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ (M.map (fun x : ℝ => (x : ℂ))) *ᵥ v = μ • v := by
  set C : Matrix (Fin n) (Fin n) ℂ := M.map (algebraMap ℝ ℂ) with hC
  have hC' : M.map (fun x : ℝ => (x : ℂ)) = C := rfl
  rw [hC', Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero]
  simp [Matrix.scalar_apply]
  constructor <;> intro h <;> exact h.symm

theorem hyperbolic_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    A.IsHyperbolic M ↔ B.IsHyperbolic M := by
  constructor
  · intro h z v hv hz
    exact h z ((root_iff M z).2 ⟨v, hv, hz⟩)
  · intro h z hz
    obtain ⟨v, hv, hz⟩ := (root_iff M z).1 hz
    exact h z v hv hz

/-- The explicit solution of `U' = A U`. -/
theorem hasDerivAt_exp_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • M) *ᵥ v)
      (M *ᵥ (NormedSpace.exp (s • M) *ᵥ v)) s := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) M s
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ v
        map_add' := fun M N => Matrix.add_mulVec M N v
        map_smul' := fun c M => Matrix.smul_mulVec c M v }
  have := L.hasFDerivAt.comp_hasDerivAt s hE
  show HasDerivAt _ (M *ᵥ (NormedSpace.exp (s • M) *ᵥ v)) s
  rw [Matrix.mulVec_mulVec]
  exact this

theorem linear_unique {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (U : ℝ → (Fin n → ℝ))
    (h0 : U 0 = v) (hU : ∀ s, HasDerivAt U (M *ᵥ U s) s) (t : ℝ) :
    U t = NormedSpace.exp (t • M) *ᵥ v := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  have hL : ∀ x, L x = M *ᵥ x := fun x => rfl
  have key : U = fun s : ℝ => NormedSpace.exp (s • M) *ᵥ v := by
    refine ODE_solution_unique_univ (v := fun _ x => L x) (s := fun _ => Set.univ) (K := ‖L‖₊)
      (t₀ := 0) (fun _ => L.lipschitzWith.lipschitzOnWith) (fun s => ⟨?_, trivial⟩)
      (fun s => ⟨?_, trivial⟩) ?_
    · simpa [hL] using hU s
    · simpa [hL] using hasDerivAt_exp_mulVec M v s
    · simp [h0]
  rw [key]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n f p hf hp hhyp
    have hj := jacobian_eq f p (hf.differentiable (by simp)).differentiableAt
    rw [← hj] at hhyp ⊢
    obtain ⟨h, hsrc, h0, hconj⟩ := hA n f p hf hp ((hyperbolic_iff _).2 hhyp)
    refine ⟨h.source, h, h.symm, h.open_source, hsrc, h.continuousOn, ?_, h.symm.continuousOn.mono ?_, ?_, h0, ?_⟩
    · rw [h.image_source_eq_target]; exact h.open_target
    · rw [h.image_source_eq_target]; exact fun x hx => hx
    · intro x hx; exact h.left_inv hx
    · intro u t γ U hu hγ0 hγ hγN hU0 hU
      rw [hconj u t γ hu hγ0 hγ hγN, ← linear_unique _ _ U hU0 hU t]
  · intro hB n f p hf hp hhyp
    have hj := jacobian_eq f p (hf.differentiable (by simp)).differentiableAt
    rw [hj] at hhyp ⊢
    obtain ⟨N, h, g, hN, hpN, hh, hopen, hg, hgh, h0, hconj⟩ :=
      hB n f p hf hp ((hyperbolic_iff _).1 hhyp)
    let H : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) :=
      { toFun := h
        invFun := g
        source := N
        target := h '' N
        map_source' := fun x hx => ⟨x, hx, rfl⟩
        map_target' := by
          rintro _ ⟨x, hx, rfl⟩
          rw [hgh x hx]; exact hx
        left_inv' := fun x hx => hgh x hx
        right_inv' := by
          rintro _ ⟨x, hx, rfl⟩
          rw [hgh x hx]
        open_source := hN
        open_target := hopen
        continuousOn_toFun := hh
        continuousOn_invFun := hg }
    refine ⟨H, hpN, h0, ?_⟩
    intro u t γ hu hγ0 hγ hγN
    have := hconj u t γ (fun s => NormedSpace.exp (s • B.jacobian f p) *ᵥ h u) hu hγ0 hγ hγN
      (by simp) (fun s => hasDerivAt_exp_mulVec _ _ s)
    exact this


end TuriMath.HartmanGrobman
