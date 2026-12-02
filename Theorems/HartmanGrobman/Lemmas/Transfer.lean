import Mathlib
import Theorems.HartmanGrobman.A
import Theorems.HartmanGrobman.Lemmas.Splitting
import Theorems.HartmanGrobman.Lemmas.Abstract
import Theorems.HartmanGrobman.Lemmas.Wrap

/-!
# Lemma 4d: from `ℝⁿ` to the adapted product space (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#7`.
-/

set_option linter.unusedSectionVars false

open scoped NNReal Matrix ContDiff
open Set NormedSpace

namespace TuriMath.HartmanGrobman.Transfer

section Conj

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem conj_pow (e : E ≃L[ℝ] F) (B : F →L[ℝ] F) (k : ℕ) (z : E) :
    ((e.symm : F →L[ℝ] E).comp (B.comp (e : E →L[ℝ] F)) ^ k) z = e.symm ((B ^ k) (e z)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih]
    simp

theorem exp_conj_apply (e : E ≃L[ℝ] F) (B : F →L[ℝ] F) (t : ℝ) (z : E) :
    exp (t • ((e.symm : F →L[ℝ] E).comp (B.comp (e : E →L[ℝ] F)))) z = e.symm (exp (t • B) (e z)) := by
  set AE := (e.symm : F →L[ℝ] E).comp (B.comp (e : E →L[ℝ] F)) with hAE
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • AE)).mapL (ContinuousLinearMap.apply ℝ E z)
  have h2 := ((exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).mapL (ContinuousLinearMap.apply ℝ F (e z))).mapL
    (e.symm : F →L[ℝ] E)
  have h3 : HasSum (fun k : ℕ => (ContinuousLinearMap.apply ℝ E z) ((k.factorial : ℝ)⁻¹ • (t • AE) ^ k))
      (e.symm (exp (t • B) (e z))) := by
    convert h2 using 1
    swap
    · rfl
    funext k
    simp only [Function.comp, ContinuousLinearMap.apply_apply, map_smul, smul_pow,
      ContinuousLinearMap.smul_apply]
    rw [conj_pow]
    rfl
  exact h1.unique h3

theorem exp_conj_apply' (e : E ≃L[ℝ] F) (B : F →L[ℝ] F) (t : ℝ) (z : E) :
    e (exp (t • ((e.symm : F →L[ℝ] E).comp (B.comp (e : E →L[ℝ] F)))) z) = exp (t • B) (e z) := by
  rw [exp_conj_apply]; simp

theorem fderiv_conj (e : E ≃L[ℝ] F) (f : F → F) (u₀ : F) (hf : DifferentiableAt ℝ f u₀) :
    fderiv ℝ (fun z => e.symm (f (u₀ + e z))) 0 =
      (e.symm : F →L[ℝ] E).comp ((fderiv ℝ f u₀).comp (e : E →L[ℝ] F)) := by
  have hfd : HasFDerivAt f (fderiv ℝ f u₀) (u₀ + e 0) := by
    rw [map_zero, add_zero]; exact hf.hasFDerivAt
  have h1 : HasFDerivAt (fun z => u₀ + e z) (e : E →L[ℝ] F) 0 := e.hasFDerivAt.const_add u₀
  have h3 : HasFDerivAt (fun z => e.symm (f (u₀ + e z)))
      ((e.symm : F →L[ℝ] E).comp ((fderiv ℝ f u₀).comp (e : E →L[ℝ] F))) 0 :=
    HasFDerivAt.comp (g := e.symm) (g' := (e.symm : F →L[ℝ] E)) (0 : E) (e.symm.hasFDerivAt) (hfd.comp (0 : E) h1)
  exact h3.fderiv

end Conj

section Mat

open TuriMath.HartmanGrobman.Splitting

variable {n : ℕ}

theorem exp_mvL_apply (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v : Fin n → ℝ) :
    exp (t • mvL A) v = exp (t • A) *ᵥ v := by
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • mvL A)).mapL (ContinuousLinearMap.apply ℝ _ v)
  refine h1.unique ?_
  convert exp_mulVec_hasSum A t v using 1
  funext k
  simp only [ContinuousLinearMap.apply_apply, smul_pow, ContinuousLinearMap.smul_apply, mvL_pow]
  rw [mul_smul]

theorem pow_mulVec_mem (A : Matrix (Fin n) (Fin n) ℝ) (P : Submodule ℝ (Fin n → ℝ))
    (hP : ∀ v ∈ P, A *ᵥ v ∈ P) (k : ℕ) {v : Fin n → ℝ} (hv : v ∈ P) : (A ^ k) *ᵥ v ∈ P := by
  induction k with
  | zero => simpa using hv
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hP _ ih

theorem exp_mulVec_mem (A : Matrix (Fin n) (Fin n) ℝ) (P : Submodule ℝ (Fin n → ℝ))
    (hP : ∀ v ∈ P, A *ᵥ v ∈ P) (t : ℝ) {v : Fin n → ℝ} (hv : v ∈ P) : exp (t • A) *ᵥ v ∈ P := by
  have h := exp_mulVec_hasSum A t v
  exact (Submodule.isClosed_of_finiteDimensional P).mem_of_tendsto h
    (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (pow_mulVec_mem A P hP k hv))

theorem eq_mvL (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    L = mvL (Matrix.of fun i j => L (Pi.single j 1) i) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [mvL_apply]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : Fin n → ℝ) = v j • Pi.single j 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul]
  simp [mul_comm]

end Mat

section DataBuilder

open TuriMath.HartmanGrobman.Norms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P Q : Submodule ℝ V} {ps pu : Seminorm ℝ V} {hps : ∀ v, ‖v‖ ≤ ps v} {hpu : ∀ v, ‖v‖ ≤ pu v}

/-- Restriction of a linear map sending `P` into `Q`, as a map between the wrapped subspaces. -/
noncomputable def restr (T : V →L[ℝ] V) {P Q : Submodule ℝ V} {ps pu : Seminorm ℝ V}
    {hps : ∀ v, ‖v‖ ≤ ps v} {hpu : ∀ v, ‖v‖ ≤ pu v} (h : ∀ v ∈ P, T v ∈ Q) :
    Wrap ps hps P →L[ℝ] Wrap pu hpu Q :=
  LinearMap.toContinuousLinearMap
    (show Wrap ps hps P →ₗ[ℝ] Wrap pu hpu Q from ((T : V →ₗ[ℝ] V).restrict h))

theorem restr_val (T : V →L[ℝ] V) (h : ∀ v ∈ P, T v ∈ Q) (x : Wrap ps hps P) :
    (restr (hpu := hpu) T h x).val = T x.val := rfl

/-- Hyperbolic splitting data on `P × Q` with the norms `ps`, `pu`. -/
noncomputable def mkData (S S' : V →L[ℝ] V) (hSS' : ∀ v, S (S' v) = v) (hS'S : ∀ v, S' (S v) = v)
    (hSP : ∀ v ∈ P, S v ∈ P) (hSQ : ∀ v ∈ Q, S v ∈ Q) (hS'P : ∀ v ∈ P, S' v ∈ P)
    (hS'Q : ∀ v ∈ Q, S' v ∈ Q) (a : ℝ≥0) (ha : a < 1)
    (hA : ∀ v ∈ P, ps (S v) ≤ a * ps v) (hBi : ∀ v ∈ Q, pu (S' v) ≤ a * pu v) :
    Discrete.Data (Wrap ps hps P) (Wrap pu hpu Q) where
  A := restr S hSP
  Ai := restr S' hS'P
  B := restr S hSQ
  Bi := restr S' hS'Q
  a := a
  c := max (max ‖(restr S' hS'P : Wrap ps hps P →L[ℝ] Wrap ps hps P)‖₊
    ‖(restr S hSQ : Wrap pu hpu Q →L[ℝ] Wrap pu hpu Q)‖₊) a
  a_lt := ha
  a_le_c := le_max_right _ _
  hA := ContinuousLinearMap.opNorm_le_bound _ a.2 fun x => by
    rw [Wrap.norm_def, Wrap.norm_def, restr_val]; exact hA _ x.val_mem
  hBi := ContinuousLinearMap.opNorm_le_bound _ a.2 fun x => by
    rw [Wrap.norm_def, Wrap.norm_def, restr_val]; exact hBi _ x.val_mem
  hAi := by
    rw [← coe_nnnorm]
    exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  hB := by
    rw [← coe_nnnorm]
    exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
  A_Ai v := Wrap.val_injective (by simp only [restr_val]; exact hSS' _)
  Ai_A v := Wrap.val_injective (by simp only [restr_val]; exact hS'S _)
  B_Bi v := Wrap.val_injective (by simp only [restr_val]; exact hSS' _)
  Bi_B v := Wrap.val_injective (by simp only [restr_val]; exact hS'S _)

end DataBuilder

section Main

open TuriMath.HartmanGrobman.Norms TuriMath.HartmanGrobman.Splitting

/-- `P × Q ≃ ℝⁿ` for complementary subspaces, with the adapted norms on the factors. -/
noncomputable def eL {n : ℕ} (P Q : Submodule ℝ (Fin n → ℝ)) (hPQ : IsCompl P Q) (ps pu : Seminorm ℝ (Fin n → ℝ))
    (hps : ∀ v, ‖v‖ ≤ ps v) (hpu : ∀ v, ‖v‖ ≤ pu v) :
    (Wrap ps hps P × Wrap pu hpu Q) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    (show (Wrap ps hps P × Wrap pu hpu Q) ≃ₗ[ℝ] (Fin n → ℝ) from Submodule.prodEquivOfIsCompl P Q hPQ)

theorem eL_apply {n : ℕ} (P Q : Submodule ℝ (Fin n → ℝ)) (hPQ : IsCompl P Q) (ps pu : Seminorm ℝ (Fin n → ℝ))
    (hps : ∀ v, ‖v‖ ≤ ps v) (hpu : ∀ v, ‖v‖ ≤ pu v) (z : Wrap ps hps P × Wrap pu hpu Q) :
    eL P Q hPQ ps pu hps hpu z = z.1.val + z.2.val := rfl

theorem main_aux {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : Fin n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : f u₀ = 0) (hJ : fderiv ℝ f u₀ = mvL M)
    (P Q : Submodule ℝ (Fin n → ℝ)) (hPQ : IsCompl P Q) (hP : ∀ v ∈ P, M *ᵥ v ∈ P) (hQ : ∀ v ∈ Q, M *ᵥ v ∈ Q)
    (ps pu : Seminorm ℝ (Fin n → ℝ)) (hps : ∀ v, ‖v‖ ≤ ps v) (hpu : ∀ v, ‖v‖ ≤ pu v)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hps3 : ∀ v ∈ P, ps (exp M *ᵥ v) ≤ a * ps v) (hpu3 : ∀ v ∈ Q, pu (exp (-M) *ᵥ v) ≤ a * pu v) :
    ∃ h : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ), u₀ ∈ h.source ∧ h u₀ = 0 ∧
      ∀ (u : Fin n → ℝ) (t : ℝ) (γ : ℝ → (Fin n → ℝ)), u ∈ h.source → γ 0 = u →
        (∀ s ∈ uIcc 0 t, HasDerivWithinAt γ (f (γ s)) (uIcc 0 t) s) →
        (∀ s ∈ uIcc 0 t, γ s ∈ h.source) → h (γ t) = exp (t • M) *ᵥ h u := by
  have hSS' : ∀ v, exp ((1 : ℝ) • mvL M) (exp ((-1 : ℝ) • mvL M) v) = v := fun v =>
    Flow.exp_neg_apply (mvL M) 1 v
  have hS'S : ∀ v, exp ((-1 : ℝ) • mvL M) (exp ((1 : ℝ) • mvL M) v) = v := fun v =>
    Abstract.exp_neg_apply' (mvL M) 1 v
  have hSP : ∀ v ∈ P, exp ((1 : ℝ) • mvL M) v ∈ P := fun v hv => by
    rw [exp_mvL_apply]; exact exp_mulVec_mem M P hP 1 hv
  have hSQ : ∀ v ∈ Q, exp ((1 : ℝ) • mvL M) v ∈ Q := fun v hv => by
    rw [exp_mvL_apply]; exact exp_mulVec_mem M Q hQ 1 hv
  have hS'P : ∀ v ∈ P, exp ((-1 : ℝ) • mvL M) v ∈ P := fun v hv => by
    rw [exp_mvL_apply]; exact exp_mulVec_mem M P hP (-1) hv
  have hS'Q : ∀ v ∈ Q, exp ((-1 : ℝ) • mvL M) v ∈ Q := fun v hv => by
    rw [exp_mvL_apply]; exact exp_mulVec_mem M Q hQ (-1) hv
  have ha1' : a.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ha0]; simpa using ha1
  let D := mkData (hps := hps) (hpu := hpu) (exp ((1 : ℝ) • mvL M)) (exp ((-1 : ℝ) • mvL M)) hSS' hS'S hSP hSQ
    hS'P hS'Q a.toNNReal ha1'
    (fun v hv => by
      rw [Real.coe_toNNReal _ ha0, exp_mvL_apply, one_smul]; exact hps3 v hv)
    (fun v hv => by
      rw [Real.coe_toNNReal _ ha0, exp_mvL_apply, neg_one_smul]; exact hpu3 v hv)
  let e := eL P Q hPQ ps pu hps hpu
  let AE : (Wrap ps hps P × Wrap pu hpu Q) →L[ℝ] (Wrap ps hps P × Wrap pu hpu Q) :=
    (e.symm : (Fin n → ℝ) →L[ℝ] _).comp ((mvL M).comp (e : _ →L[ℝ] (Fin n → ℝ)))
  have hL : ∀ z, exp AE z = D.L z := by
    intro z
    have h1 := exp_conj_apply e (mvL M) 1 z
    have h2 : exp AE z = exp ((1 : ℝ) • AE) z := by rw [one_smul]
    rw [h2, h1, ContinuousLinearEquiv.symm_apply_eq]
    obtain ⟨x, y⟩ := z
    exact map_add (exp ((1 : ℝ) • mvL M)) x.val y.val
  let g : (Wrap ps hps P × Wrap pu hpu Q) → (Wrap ps hps P × Wrap pu hpu Q) :=
    fun z => e.symm (f (u₀ + e z))
  have hg : ContDiff ℝ 1 g :=
    e.symm.contDiff.comp ((hf.of_le (by exact_mod_cast le_top)).comp (contDiff_const.add e.contDiff))
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgA : fderiv ℝ g 0 = AE := by
    rw [fderiv_conj e f u₀ (hf.differentiable (by simp)).differentiableAt, hJ]
  obtain ⟨hE, hE0, hEz, hEsol⟩ := Abstract.local_conj D AE hL g hg hg0 hgA
  let ρ : (Fin n → ℝ) ≃ₜ (Wrap ps hps P × Wrap pu hpu Q) :=
    (Homeomorph.subRight u₀).trans e.symm.toHomeomorph
  let σ : (Wrap ps hps P × Wrap pu hpu Q) ≃ₜ (Fin n → ℝ) := e.toHomeomorph
  have hρ : ∀ x, ρ x = e.symm (x - u₀) := fun x => rfl
  let h := ρ.transOpenPartialHomeomorph (hE.transHomeomorph σ)
  have hval : ∀ x, h x = e (hE (e.symm (x - u₀))) := fun x => rfl
  have hsrc : ∀ x, x ∈ h.source ↔ e.symm (x - u₀) ∈ hE.source := fun x => Iff.rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [hsrc]; simpa using hE0
  · rw [hval]; simpa using hEz
  · intro u t γ hu hγ0 hγ hγs
    let γ' : ℝ → (Wrap ps hps P × Wrap pu hpu Q) := fun s => e.symm (γ s - u₀)
    have hd : ∀ s ∈ uIcc 0 t, HasDerivWithinAt γ' (g (γ' s)) (uIcc 0 t) s := by
      intro s hs
      have h1 := (hγ s hs).sub_const u₀
      have h2 := e.symm.hasFDerivAt.comp_hasDerivWithinAt s h1
      have hg' : g (γ' s) = e.symm (f (γ s)) := by
        simp only [g, γ', ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      rw [hg']
      exact h2
    have hmem : ∀ s ∈ uIcc 0 t, γ' s ∈ hE.source := fun s hs => (hsrc _).1 (hγs s hs)
    have hγ'0 : γ' 0 = e.symm (u - u₀) := by simp [γ', hγ0]
    have key := hEsol (γ' 0) t γ' (by rw [hγ'0]; exact (hsrc u).1 hu) rfl hd hmem
    rw [hval, hval u, ← hγ'0]
    show e (hE (γ' t)) = _
    rw [key, exp_conj_apply', exp_mvL_apply]

end Main

end TuriMath.HartmanGrobman.Transfer
