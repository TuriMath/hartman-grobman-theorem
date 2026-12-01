import Mathlib

/-!
# Lemma 2b: global flow and time-1 map (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#5`.  Let `E` be a Banach space, `A : E →L[ℝ] E`
and `φ : E → E` bounded and `ε`-Lipschitz.  Then `x' = A x + φ x` has a global flow `Φ`
(each `Φ t` a homeomorphism, `Φ (s + t) = Φ s ∘ Φ t`), `Φ t x - exp (t A) x` is bounded for each `t`,
and the time-one perturbation `ψ = Φ 1 - exp A` is bounded and `C ε`-Lipschitz with `C` depending
only on `A` (for `ε ≤ 1`).

Existence uses Mathlib's Picard–Lindelöf in the interaction picture `y' = e^{-tA} φ (e^{tA} y)`,
whose right-hand side is bounded and globally Lipschitz, so a solution exists on every `[-T, T]`.
-/

set_option linter.unusedSectionVars false

open scoped NNReal
open Set NormedSpace

namespace TuriMath.HartmanGrobman.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A bound for `exp (s A)` on a compact time interval. -/
theorem exists_bound_exp (A : E →L[ℝ] E) (T : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s ∈ Icc (-T) T, ‖exp (s • A)‖ ≤ c := by
  have hc : Continuous fun s : ℝ => exp (s • A) :=
    (differentiable_exp_smul_const ℝ A).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩

theorem exp_smul_mul_neg (A : E →L[ℝ] E) (t : ℝ) :
    exp (t • A) * exp ((-t) • A) = 1 := by
  have hr : ∀ x : E →L[ℝ] E, x ∈ Metric.eball (0 : E →L[ℝ] E) (expSeries ℝ (E →L[ℝ] E)).radius :=
    fun x => (expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _
  rw [← exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl A).smul_left t |>.smul_right (-t)) (hr _) (hr _),
    ← add_smul]
  simp

section Gronwall

/-- Two global solutions of the same Lipschitz autonomous ODE separate at most exponentially, in both
time directions. -/
theorem dist_le_two_sided {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (V (f t)) t) (hg : ∀ t, HasDerivAt g (V (g t)) t) (t : ℝ) :
    dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp (K * |t|) := by
  rcases le_total 0 t with ht | ht
  · have := dist_le_of_trajectories_ODE (v := fun _ => V) (fun _ => hV)
      (f := f) (g := g) (a := 0) (b := t) (hf := (continuous_iff_continuousAt.2 fun s => (hf s).continuousAt).continuousOn)
      (fun s _ => (hf s).hasDerivWithinAt)
      (continuous_iff_continuousAt.2 fun s => (hg s).continuousAt).continuousOn
      (fun s _ => (hg s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
    rw [abs_of_nonneg ht]; simpa using this
  · have hn : LipschitzWith K (fun x => -V x) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [dist_neg_neg] using hV.dist_le_mul x y
    have hrev : ∀ {h : ℝ → E}, (∀ s, HasDerivAt h (V (h s)) s) →
        ∀ s, HasDerivAt (fun r => h (-r)) (-V (h (-s))) s := by
      intro h hh s
      have := (hh (-s)).scomp s (hasDerivAt_neg s)
      convert this using 1
      all_goals first | rfl | simp
    have := dist_le_of_trajectories_ODE (v := fun _ => fun x => -V x) (fun _ => hn)
      (f := fun r => f (-r)) (g := fun r => g (-r)) (a := 0) (b := -t) (δ := dist (f 0) (g 0))
      (continuous_iff_continuousAt.2 fun s => (hrev hf s).continuousAt).continuousOn
      (fun s _ => (hrev hf s).hasDerivWithinAt)
      (continuous_iff_continuousAt.2 fun s => (hrev hg s).continuousAt).continuousOn
      (fun s _ => (hrev hg s).hasDerivWithinAt) (by simp) (-t) ⟨by linarith, le_rfl⟩
    simp only [neg_neg, sub_zero, neg_zero] at this
    rwa [abs_of_nonpos ht]

/-- The vector field `A x + φ x` is `‖A‖ + ε`-Lipschitz. -/
theorem lipschitz_field (A : E →L[ℝ] E) {φ : E → E} {ε : ℝ≥0} (hφ : LipschitzWith ε φ) :
    LipschitzWith (‖A‖₊ + ε) (fun x => A x + φ x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm]
  have h1 : A x + φ x - (A y + φ y) = A (x - y) + (φ x - φ y) := by simp; abel
  rw [h1]
  calc ‖A (x - y) + (φ x - φ y)‖ ≤ ‖A (x - y)‖ + ‖φ x - φ y‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖x - y‖ + ε * dist x y := by
        gcongr
        · exact A.le_opNorm _
        · rw [← dist_eq_norm]; exact hφ.dist_le_mul x y
    _ = _ := by rw [dist_eq_norm]; push_cast; ring

end Gronwall

section Existence

/-- Local-in-time but uniform existence: a solution on `[-T, T]` from any starting point. -/
theorem exists_solution_Icc (A : E →L[ℝ] E) {φ : E → E} {ε : ℝ≥0} (hφ : LipschitzWith ε φ) {M : ℝ}
    (hM : ∀ x, ‖φ x‖ ≤ M) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt α (A (α t) + φ (α t)) (Icc (-T) T) t := by
  obtain ⟨c, hc0, hc⟩ := exists_bound_exp A T
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let f : ℝ → E → E := fun t y => exp ((-t) • A) (φ (exp (t • A) y))
  let c' : ℝ≥0 := ⟨c, hc0⟩
  let M' : ℝ≥0 := ⟨M, hM0⟩
  have e1 : (c' : ℝ) = c := rfl
  have e2 : (M' : ℝ) = M := rfl
  have hcn : ∀ t ∈ Icc (-T) T, ‖exp ((-t) • A)‖ ≤ c := fun t ht =>
    hc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hPL : IsPicardLindelof f (tmin := -T) (tmax := T) ⟨0, by simp [hT], hT⟩ 0
      (‖x‖₊ + c' * M' * ⟨T, hT⟩) ‖x‖₊ (c' * M') (ε * c' * c') := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y _ => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
      simp only [f, dist_eq_norm]
      rw [← map_sub]
      calc ‖exp ((-t) • A) (φ (exp (t • A) y) - φ (exp (t • A) z))‖
          ≤ ‖exp ((-t) • A)‖ * ‖φ (exp (t • A) y) - φ (exp (t • A) z)‖ := (exp ((-t) • A)).le_opNorm _
        _ ≤ c * (ε * (‖exp (t • A)‖ * ‖y - z‖)) := by
            gcongr
            · exact hcn t ht
            · rw [← dist_eq_norm]
              refine (hφ.dist_le_mul _ _).trans ?_
              gcongr
              rw [dist_eq_norm, ← map_sub]
              exact (exp (t • A)).le_opNorm _
        _ ≤ c * (ε * (c * ‖y - z‖)) := by
            gcongr
            exact hc t ht
        _ = _ := by push_cast; try simp only [e1, e2]
                    ring
    · refine Continuous.continuousOn ?_
      have h1 : Continuous fun t : ℝ => exp ((-t) • A) :=
        (differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg
      have h2 : Continuous fun t : ℝ => exp (t • A) y := by
        have := ((differentiable_exp_smul_const ℝ A).continuous)
        exact this.clm_apply continuous_const
      exact h1.clm_apply (hφ.continuous.comp h2)
    · calc ‖f t y‖ ≤ ‖exp ((-t) • A)‖ * ‖φ (exp (t • A) y)‖ := (exp ((-t) • A)).le_opNorm _
        _ ≤ c * M := by gcongr; exacts [hcn t ht, hM _]
        _ = _ := by push_cast; try simp only [e1, e2]
    · have : max (T - 0) (0 - -T) = T := by simp
      have h' : ((c' * M' : ℝ≥0) : ℝ) * max ((T : ℝ) - ((⟨0, by simp [hT], hT⟩ : Icc (-T) T) : ℝ))
          (((⟨0, by simp [hT], hT⟩ : Icc (-T) T) : ℝ) - -T) ≤ ((‖x‖₊ + c' * M' * ⟨T, hT⟩ : ℝ≥0) : ℝ) - ‖x‖₊ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, coe_nnNorm, add_sub_cancel_left]
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        simp only [NNReal.coe_mul, NNReal.coe_mk, e1, e2]
        exact le_rfl
      exact h'
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := x) (by simp)
  refine ⟨fun t => exp (t • A) (α t), by simpa using hα0, fun t ht => ?_⟩
  have h1 : HasDerivWithinAt (fun t : ℝ => exp (t • A)) (A * exp (t • A)) (Icc (-T) T) t :=
    (hasDerivAt_exp_smul_const' A t).hasDerivWithinAt
  have h2 := h1.clm_apply (hα t ht)
  convert h2 using 1
  simp only [f]
  have key : ∀ w : E, exp (t • A) (exp ((-t) • A) w) = w := fun w => by
    rw [← ContinuousLinearMap.mul_apply, exp_smul_mul_neg]; rfl
  simp only [f, key]; rfl

end Existence

section Global

/-- `Φ` is a global flow of `x' = A x + φ x`. -/
structure IsFlow (A : E →L[ℝ] E) (φ : E → E) (Φ : ℝ → E → E) : Prop where
  zero : ∀ x, Φ 0 x = x
  deriv : ∀ x t, HasDerivAt (fun s => Φ s x) (A (Φ t x) + φ (Φ t x)) t

/-- Global existence of solutions for the bounded Lipschitz perturbation of a linear field. -/
theorem exists_global (A : E →L[ℝ] E) {φ : E → E} {ε : ℝ≥0} (hφ : LipschitzWith ε φ) {M : ℝ}
    (hM : ∀ x, ‖φ x‖ ≤ M) (x : E) :
    ∃ α : ℝ → E, α 0 = x ∧ ∀ t, HasDerivAt α (A (α t) + φ (α t)) t := by
  have hV := lipschitz_field A hφ
  choose sol h0 hd using fun T : {T : ℝ // 0 ≤ T} => exists_solution_Icc A hφ hM T.2 x
  have cons : ∀ (T T' : ℝ) (hT : 1 ≤ T) (hTT' : T ≤ T'),
      ∀ s ∈ Icc (-T) T, sol ⟨T, by linarith⟩ s = sol ⟨T', by linarith⟩ s := by
    intro T T' hT hTT'
    have hint : ∀ (U : ℝ) (hU : 1 ≤ U), ∀ t ∈ Ioo (-T) T, U ≥ T →
        HasDerivAt (sol ⟨U, by linarith⟩) (A (sol ⟨U, by linarith⟩ t) + φ (sol ⟨U, by linarith⟩ t)) t := by
      intro U hU t ht hUT
      exact (hd ⟨U, by linarith⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
        (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    have hcont : ∀ (U : ℝ) (hU : 1 ≤ U), U ≥ T → ContinuousOn (sol ⟨U, by linarith⟩) (Icc (-T) T) := by
      intro U hU hUT t ht
      exact ((hd ⟨U, by linarith⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousWithinAt).mono
        (Icc_subset_Icc (by linarith) (by linarith))
    exact ODE_solution_unique_of_mem_Icc (v := fun _ => fun y => A y + φ y) (s := fun _ => univ)
      (t₀ := 0) (fun t _ => hV.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (hcont T hT le_rfl) (fun t ht => hint T hT t ht le_rfl) (fun _ _ => trivial)
      (hcont T' (hT.trans hTT') hTT') (fun t ht => hint T' (hT.trans hTT') t ht hTT') (fun _ _ => trivial)
      ((h0 _).trans (h0 _).symm)
  have hT1 : ∀ t : ℝ, 1 ≤ |t| + 1 := fun t => by linarith [abs_nonneg t]
  refine ⟨fun t => sol ⟨|t| + 1, by positivity⟩ t, by simpa using h0 ⟨1, zero_le_one⟩, fun t => ?_⟩
  have key : ∀ s ∈ Metric.ball t 1, sol ⟨|s| + 1, by positivity⟩ s = sol ⟨|t| + 2, by positivity⟩ s := by
    intro s hs
    have hs' : |s| ≤ |t| + 1 := by
      have := abs_sub_abs_le_abs_sub s t
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith
    exact cons (|s| + 1) (|t| + 2) (hT1 s) (by linarith) s
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hnb : Metric.ball t 1 ∈ nhds t := Metric.ball_mem_nhds t one_pos
  have h2 : HasDerivAt (sol ⟨|t| + 2, by positivity⟩)
      (A (sol ⟨|t| + 2, by positivity⟩ t) + φ (sol ⟨|t| + 2, by positivity⟩ t)) t :=
    (hd ⟨|t| + 2, by positivity⟩ t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))
  have hat := key t (Metric.mem_ball_self one_pos)
  show HasDerivAt (fun t => sol ⟨|t| + 1, by positivity⟩ t) (A (sol ⟨|t| + 1, by positivity⟩ t) + φ (sol ⟨|t| + 1, by positivity⟩ t)) t
  rw [hat]
  exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem hnb key)

theorem exists_isFlow (A : E →L[ℝ] E) {φ : E → E} {ε : ℝ≥0} (hφ : LipschitzWith ε φ) {M : ℝ}
    (hM : ∀ x, ‖φ x‖ ≤ M) : ∃ Φ : ℝ → E → E, IsFlow A φ Φ := by
  choose α h0 hd using exists_global A hφ hM
  exact ⟨fun t x => α x t, ⟨fun x => h0 x, fun x t => hd x t⟩⟩

end Global

section FlowTheory

variable {A : E →L[ℝ] E} {φ : E → E} {ε : ℝ≥0} {Φ : ℝ → E → E}

/-- Uniqueness of global solutions. -/
theorem IsFlow.unique (hΦ : IsFlow A φ Φ) (hφ : LipschitzWith ε φ) {γ : ℝ → E} {x : E} (h0 : γ 0 = x)
    (hγ : ∀ t, HasDerivAt γ (A (γ t) + φ (γ t)) t) (t : ℝ) : γ t = Φ t x := by
  have := dist_le_two_sided (lipschitz_field A hφ) hγ (hΦ.deriv x) t
  rw [h0, hΦ.zero, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

theorem IsFlow.add (hΦ : IsFlow A φ Φ) (hφ : LipschitzWith ε φ) (s t : ℝ) (x : E) :
    Φ (s + t) x = Φ s (Φ t x) := by
  have := hΦ.unique hφ (γ := fun r => Φ (r + t) x) (x := Φ t x) (by simp) (fun r => by
    have h := (hΦ.deriv x (r + t)).comp_add_const r t
    exact h) s
  exact this

theorem IsFlow.dist_le (hΦ : IsFlow A φ Φ) (hφ : LipschitzWith ε φ) (t : ℝ) (x y : E) :
    dist (Φ t x) (Φ t y) ≤ Real.exp ((‖A‖₊ + ε : ℝ≥0) * |t|) * dist x y := by
  have := dist_le_two_sided (lipschitz_field A hφ) (hΦ.deriv x) (hΦ.deriv y) t
  rw [hΦ.zero, hΦ.zero] at this
  linarith

theorem IsFlow.continuous (hΦ : IsFlow A φ Φ) (hφ : LipschitzWith ε φ) (t : ℝ) : Continuous (Φ t) := by
  refine LipschitzWith.continuous (K := ⟨Real.exp ((‖A‖₊ + ε : ℝ≥0) * |t|), (Real.exp_pos _).le⟩) ?_
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  exact hΦ.dist_le hφ t x y

theorem IsFlow.homeo (hΦ : IsFlow A φ Φ) (hφ : LipschitzWith ε φ) (t : ℝ) :
    ∃ F : E ≃ₜ E, ∀ x, F x = Φ t x := by
  refine ⟨⟨⟨Φ t, Φ (-t), fun x => ?_, fun x => ?_⟩, hΦ.continuous hφ t, hΦ.continuous hφ (-t)⟩,
    fun x => rfl⟩
  · rw [← hΦ.add hφ, neg_add_cancel, hΦ.zero]
  · rw [← hΦ.add hφ, add_neg_cancel, hΦ.zero]

/-- The interaction-picture variable `u s = e^{-sA} Φ s x` has derivative `e^{-sA} φ (Φ s x)`. -/
theorem IsFlow.hasDerivAt_u (hΦ : IsFlow A φ Φ) (x : E) (s : ℝ) :
    HasDerivAt (fun r => exp ((-r) • A) (Φ r x)) (exp ((-s) • A) (φ (Φ s x))) s := by
  have h1 : HasDerivAt (fun r : ℝ => exp ((-r) • A)) (exp ((-s) • A) * (-A)) s := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) s
    have e : (fun r : ℝ => exp ((-r) • A)) = fun r : ℝ => exp (r • (-A)) := by
      funext r; rw [smul_neg, neg_smul]
    rw [e]
    have e2 : exp ((-s) • A) = exp (s • (-A)) := by rw [smul_neg, neg_smul]
    rw [e2]; exact this
  have h2 := h1.clm_apply (hΦ.deriv x s)
  convert h2 using 1
  rw [map_add, ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, map_neg]
  abel

theorem exp_neg_apply (A : E →L[ℝ] E) (t : ℝ) (w : E) : exp (t • A) (exp ((-t) • A) w) = w := by
  rw [← ContinuousLinearMap.mul_apply, exp_smul_mul_neg]; rfl

theorem IsFlow.eq_exp_u (hΦ : IsFlow A φ Φ) (x : E) (t : ℝ) :
    Φ t x = exp (t • A) (exp ((-t) • A) (Φ t x)) := (exp_neg_apply A t _).symm

/-- Deviation from the linear flow is bounded for each fixed time. -/
theorem IsFlow.dev_bound (hΦ : IsFlow A φ Φ) {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M) (t : ℝ) :
    ∃ B, ∀ x, ‖Φ t x - exp (t • A) x‖ ≤ B := by
  obtain ⟨c, hc0, hc⟩ := exists_bound_exp A |t|
  refine ⟨c * (c * M * |t|), fun x => ?_⟩
  have hsub : uIcc 0 t ⊆ Icc (-|t|) |t| := by
    intro s hs
    rw [mem_uIcc] at hs
    constructor <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | linarith [abs_nonneg t, le_abs_self t, neg_abs_le t] | skip
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => exp ((-r) • A) (Φ r x)) (f' := fun s => exp ((-s) • A) (φ (Φ s x)))
    (C := c * M) (s := uIcc 0 t) (x := 0) (y := t)
    (fun s _ => (hΦ.hasDerivAt_u x s).hasDerivWithinAt)
    (fun s hs => by
      calc ‖exp ((-s) • A) (φ (Φ s x))‖ ≤ ‖exp ((-s) • A)‖ * ‖φ (Φ s x)‖ := (exp ((-s) • A)).le_opNorm _
        _ ≤ c * M := by
          have hs' := hsub hs
          gcongr
          · exact hc (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
          · exact hM _)
    (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  simp only [neg_zero, zero_smul, exp_zero, ContinuousLinearMap.one_apply, hΦ.zero, sub_zero, Real.norm_eq_abs] at hmv
  have hΦt : Φ t x - exp (t • A) x = exp (t • A) (exp ((-t) • A) (Φ t x) - x) := by
    rw [map_sub, exp_neg_apply]
  rw [hΦt]
  calc ‖exp (t • A) (exp ((-t) • A) (Φ t x) - x)‖ ≤ ‖exp (t • A)‖ * ‖exp ((-t) • A) (Φ t x) - x‖ :=
        (exp (t • A)).le_opNorm _
    _ ≤ c * (c * M * |t|) := by
        gcongr
        all_goals first | exact hmv | exact hc t ⟨by linarith [neg_abs_le t], le_abs_self t⟩

/-- Lipschitz bound for the time-one perturbation `Φ 1 - exp A`. -/
theorem IsFlow.psi_lip (hΦ : IsFlow A φ Φ) (hφ : LipschitzWith ε φ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ s ∈ Icc (-1 : ℝ) 1, ‖exp (s • A)‖ ≤ c) (x y : E) :
    ‖(Φ 1 x - exp ((1 : ℝ) • A) x) - (Φ 1 y - exp ((1 : ℝ) • A) y)‖ ≤
      c * c * ε * Real.exp ((‖A‖₊ + ε : ℝ≥0)) * ‖x - y‖ := by
  set K : ℝ := ((‖A‖₊ + ε : ℝ≥0) : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => exp ((-r) • A) (Φ r x) - exp ((-r) • A) (Φ r y))
    (f' := fun s => exp ((-s) • A) (φ (Φ s x)) - exp ((-s) • A) (φ (Φ s y)))
    (C := c * (ε * (Real.exp K * ‖x - y‖))) (s := uIcc (0 : ℝ) 1) (x := 0) (y := 1)
    (fun s _ => ((hΦ.hasDerivAt_u x s).sub (hΦ.hasDerivAt_u y s)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
      rw [← map_sub]
      calc ‖exp ((-s) • A) (φ (Φ s x) - φ (Φ s y))‖
          ≤ ‖exp ((-s) • A)‖ * ‖φ (Φ s x) - φ (Φ s y)‖ := (exp ((-s) • A)).le_opNorm _
        _ ≤ c * (ε * (Real.exp K * ‖x - y‖)) := by
          have h1 : ‖exp ((-s) • A)‖ ≤ c := hc (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
          have h2 : ‖φ (Φ s x) - φ (Φ s y)‖ ≤ ε * (Real.exp K * ‖x - y‖) := by
            rw [← dist_eq_norm]
            refine (hφ.dist_le_mul _ _).trans ?_
            gcongr
            refine (hΦ.dist_le hφ s x y).trans ?_
            rw [dist_eq_norm, abs_of_nonneg hs'.1]
            gcongr
            have hh := mul_le_mul_of_nonneg_left hs'.2 hK0
            rw [mul_one] at hh
            exact hh
          exact mul_le_mul h1 h2 (norm_nonneg _) hc0)
    (convex_uIcc 0 1) left_mem_uIcc right_mem_uIcc
  simp only [neg_zero, zero_smul, exp_zero, ContinuousLinearMap.one_apply, hΦ.zero, sub_zero,
    Real.norm_eq_abs, abs_one, mul_one] at hmv
  have e : (Φ 1 x - exp ((1 : ℝ) • A) x) - (Φ 1 y - exp ((1 : ℝ) • A) y) =
      exp ((1 : ℝ) • A) ((exp ((-(1 : ℝ)) • A) (Φ 1 x) - exp ((-(1 : ℝ)) • A) (Φ 1 y)) - (x - y)) := by
    have k1 := exp_neg_apply A 1 (Φ 1 x)
    have k2 := exp_neg_apply A 1 (Φ 1 y)
    simp only [map_sub, k1, k2]; abel
  rw [e]
  have h1 : ‖exp ((1 : ℝ) • A)‖ ≤ c := hc 1 ⟨by norm_num, le_rfl⟩
  calc _ ≤ ‖exp ((1 : ℝ) • A)‖ * ‖(exp ((-(1 : ℝ)) • A) (Φ 1 x) - exp ((-(1 : ℝ)) • A) (Φ 1 y)) - (x - y)‖ :=
        (exp ((1 : ℝ) • A)).le_opNorm _
    _ ≤ c * (c * (ε * (Real.exp K * ‖x - y‖))) := by gcongr
    _ = _ := by ring

end FlowTheory

/-- **Time-one map of a bounded Lipschitz perturbation of a linear flow.** For fixed `A` there is a constant
`C` such that for every bounded `ε`-Lipschitz `φ` with `ε ≤ 1` the flow `Φ` of `x' = A x + φ x` is global, a
group of homeomorphisms, at bounded distance from `exp (t A)`, and `Φ 1 - exp A` is `C ε`-Lipschitz. -/
theorem time_one (A : E →L[ℝ] E) : ∃ C : ℝ≥0, ∀ {φ : E → E} {ε : ℝ≥0}, ε ≤ 1 → LipschitzWith ε φ →
    (∃ M, ∀ x, ‖φ x‖ ≤ M) →
    ∃ Φ : ℝ → E → E, IsFlow A φ Φ ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ t, Continuous (Φ t)) ∧ (∀ t, ∃ F : E ≃ₜ E, ∀ x, F x = Φ t x) ∧
      (∀ t, ∃ B, ∀ x, ‖Φ t x - exp (t • A) x‖ ≤ B) ∧
      LipschitzWith (C * ε) (fun x => Φ 1 x - exp A x) ∧
      (∀ (γ : ℝ → E) (x : E), γ 0 = x → (∀ t, HasDerivAt γ (A (γ t) + φ (γ t)) t) →
        ∀ t, γ t = Φ t x) := by
  obtain ⟨c, hc0, hc⟩ := exists_bound_exp A 1
  refine ⟨⟨c * c * Real.exp (‖A‖ + 1), by positivity⟩, fun {φ ε} hε1 hφ ⟨M, hM⟩ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_isFlow A hφ hM
  refine ⟨Φ, hΦ, hΦ.add hφ, hΦ.continuous hφ, hΦ.homeo hφ, hΦ.dev_bound hM, ?_, fun γ x h0 hγ => hΦ.unique hφ h0 hγ⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm]
  have h := hΦ.psi_lip hφ hc0 hc x y
  rw [one_smul] at h
  have hexp : Real.exp ((‖A‖₊ + ε : ℝ≥0) : ℝ) ≤ Real.exp (‖A‖ + 1) := by
    apply Real.exp_le_exp.2
    have : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
    rw [NNReal.coe_add, coe_nnNorm]; linarith
  calc _ ≤ c * c * ε * Real.exp ((‖A‖₊ + ε : ℝ≥0)) * ‖x - y‖ := h
    _ ≤ c * c * ε * Real.exp (‖A‖ + 1) * ‖x - y‖ := by gcongr
    _ = _ := by
        show _ = (c * c * Real.exp (‖A‖ + 1) * (ε : ℝ)) * ‖x - y‖
        ring
