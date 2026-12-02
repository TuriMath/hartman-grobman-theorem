import Mathlib
import Theorems.HartmanGrobman.Lemmas.Cutoff
import Theorems.HartmanGrobman.Lemmas.Discrete
import Theorems.HartmanGrobman.Lemmas.Flow
import Theorems.HartmanGrobman.Lemmas.LocalUnique

/-!
# Lemma 4b: flow conjugacy and restriction to a ball, in the adapted product norm (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#7`.  On a product `E₁ × E₂` of Banach spaces carrying hyperbolic
splitting data `D` with `exp A = D.L`, a `C¹` vector field `g` with `g 0 = 0`, `Dg 0 = A` is locally conjugate, on
a ball, to its linearisation: this is the whole content of Hartman–Grobman once the splitting is in place.
-/

set_option linter.unusedSectionVars false

open scoped NNReal
open Set NormedSpace Metric

namespace TuriMath.HartmanGrobman.Abstract

section

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

theorem exp_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (s t : ℝ) (u : E) :
    exp (s • A) (exp (t • A) u) = exp (t • A) (exp (s • A) u) := by
  have hr : ∀ x : E →L[ℝ] E, x ∈ Metric.eball (0 : E →L[ℝ] E) (expSeries ℝ (E →L[ℝ] E)).radius :=
    fun x => (expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply,
    ← exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl A).smul_left s |>.smul_right t) (hr _) (hr _),
    ← exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl A).smul_left t |>.smul_right s) (hr _) (hr _),
    add_comm]

theorem exp_neg_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (t : ℝ) (w : E) : exp ((-t) • A) (exp (t • A) w) = w := by
  simpa using Flow.exp_neg_apply A (-t) w

/-- The flow of the cut-off field conjugates, at every time, to the linear flow, by the discrete conjugacy. -/
theorem flow_conj (D : Discrete.Data E₁ E₂) (A : E₁ × E₂ →L[ℝ] E₁ × E₂) (hL : ∀ z, exp A z = D.L z)
    {φ : E₁ × E₂ → E₁ × E₂} {ε ε' : ℝ≥0} (hφ : LipschitzWith ε φ) (hM : ∃ M, ∀ x, ‖φ x‖ ≤ M)
    {Φ : ℝ → E₁ × E₂ → E₁ × E₂} (hΦ : Flow.IsFlow A φ Φ)
    (hψ : LipschitzWith ε' (fun x => Φ 1 x - exp A x)) (hε : ε' + D.a < 1) (hεc : D.c * ε' < 1) :
    ∃ H : E₁ × E₂ ≃ₜ E₁ × E₂, ∀ t z, H (Φ t z) = exp (t • A) (H z) := by
  obtain ⟨M, hM⟩ := hM
  have hdev1 := hΦ.dev_bound hM 1
  simp only [one_smul] at hdev1
  obtain ⟨B1, hB1⟩ := hdev1
  obtain ⟨H, ⟨MH, hMH⟩, hHF, huniq⟩ := D.discrete_hartman_grobman (fun x => Φ 1 x - exp A x) hψ
    ⟨B1, hB1⟩ hε hεc
  have hF : ∀ z, Φ 1 z = D.L z + (Φ 1 z - exp A z) := by
    intro z; rw [hL]; abel
  refine ⟨H, fun t z => ?_⟩
  obtain ⟨B, hB⟩ := hΦ.dev_bound hM t
  have key := huniq (fun z => exp ((-t) • A) (H (Φ t z)))
    ⟨‖exp ((-t) • A)‖ * MH + ‖exp ((-t) • A)‖ * B, fun z => by
      have e : exp ((-t) • A) (H (Φ t z)) - z =
          exp ((-t) • A) (H (Φ t z) - Φ t z) + exp ((-t) • A) (Φ t z - exp (t • A) z) := by
        have := exp_neg_apply' A t z
        rw [map_sub, map_sub]
        rw [this]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((exp ((-t) • A)).le_opNorm _).trans (by gcongr; exact hMH _)
      · exact ((exp ((-t) • A)).le_opNorm _).trans (by gcongr; exact hB _)⟩
    (fun z => by
      have h1 : Φ t (D.L z + (Φ 1 z - exp A z)) = Φ 1 (Φ t z) := by
        rw [← hF, ← hΦ.add hφ, ← hΦ.add hφ, add_comm]
      rw [h1, hF (Φ t z), hHF, ← hL, ← hL]
      have := exp_comm A (-t) 1 (H (Φ t z))
      rwa [one_smul] at this)
    z
  have := congrArg (fun w => exp (t • A) w) key
  rw [Flow.exp_neg_apply] at this
  exact this

theorem exists_eps (C a c : ℝ≥0) (ha : a < 1) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ 1 ∧ C * ε + a < 1 ∧ c * (C * ε) < 1 := by
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  set m : ℝ := min ((1 - a) / 2) (1 / (2 * (c + 1))) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by positivity)
  set e : ℝ := min 1 (m / (C + 1)) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have hCe : (C : ℝ) * e ≤ m := by
    have h1 : e ≤ m / (C + 1) := min_le_right _ _
    calc (C : ℝ) * e ≤ C * (m / (C + 1)) := by gcongr
      _ ≤ m := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hm0, C.2]
  refine ⟨e.toNNReal, by simpa using he0, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]; rw [Real.coe_toNNReal _ he0.le]; exact min_le_left _ _
  · rw [← NNReal.coe_lt_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    have : m ≤ (1 - a) / 2 := min_le_left _ _
    linarith
  · rw [← NNReal.coe_lt_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    have h2 : m ≤ 1 / (2 * (c + 1)) := min_le_right _ _
    have hc0 : (0 : ℝ) ≤ c := c.2
    calc (c : ℝ) * (C * e) ≤ c * (1 / (2 * (c + 1))) := by gcongr; exact hCe.trans h2
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-- **Abstract local Hartman–Grobman**, in the adapted product norm. -/
theorem local_conj (D : Discrete.Data E₁ E₂) (A : E₁ × E₂ →L[ℝ] E₁ × E₂) (hL : ∀ z, exp A z = D.L z)
    (g : E₁ × E₂ → E₁ × E₂) (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) (hA : fderiv ℝ g 0 = A) :
    ∃ h : OpenPartialHomeomorph (E₁ × E₂) (E₁ × E₂), (0 : E₁ × E₂) ∈ h.source ∧ h 0 = 0 ∧
      ∀ (u : E₁ × E₂) (t : ℝ) (γ : ℝ → E₁ × E₂), u ∈ h.source → γ 0 = u →
        (∀ s ∈ uIcc 0 t, HasDerivWithinAt γ (g (γ s)) (uIcc 0 t) s) →
        (∀ s ∈ uIcc 0 t, γ s ∈ h.source) → h (γ t) = exp (t • A) (h u) := by
  obtain ⟨C, hC⟩ := Flow.time_one A
  obtain ⟨ε, hε0, hε1, hε2, hε3⟩ := exists_eps C D.a D.c D.a_lt
  obtain ⟨φ, hφL, hφB, r, hr, hball⟩ := Cutoff.exists_cutoff g A hg h0 hA hε0
  obtain ⟨Φ, hflow, hadd, -, -, -, hψ, -⟩ := hC hε1 hφL hφB
  obtain ⟨H, hH⟩ := flow_conj D A hL hφL hφB hflow hψ (ε' := C * ε) (by exact_mod_cast hε2) hε3
  have hφ0 : φ 0 = 0 := by
    have := hball 0 (mem_ball_self hr)
    simpa [h0] using this.symm
  have hΦ0 : ∀ t, Φ t 0 = 0 := fun t => by
    symm
    exact hflow.unique hφL (γ := fun _ => 0) (x := 0) rfl (fun s => by
      simpa [hφ0] using hasDerivAt_const s (0 : E₁ × E₂)) t
  have hH0 : H 0 = 0 := by
    have h1 := hH 1 0
    rw [hΦ0, one_smul, hL] at h1
    rcases hx : H 0 with ⟨p, q⟩
    rw [hx] at h1
    have hfix : D.L (p, q) = (p, q) := h1.symm
    simp only [Discrete.Data.L, Prod.mk.injEq] at hfix
    have hp : p = 0 := by
      have : ‖p‖ ≤ D.a * ‖p‖ := by
        calc ‖p‖ = ‖D.A p‖ := by rw [hfix.1]
          _ ≤ ‖D.A‖ * ‖p‖ := D.A.le_opNorm _
          _ ≤ D.a * ‖p‖ := by gcongr; exact D.hA
      have ha : (D.a : ℝ) < 1 := by exact_mod_cast D.a_lt
      have : ‖p‖ ≤ 0 := by nlinarith [norm_nonneg p]
      exact norm_le_zero_iff.1 this
    have hq : q = 0 := by
      have : ‖q‖ ≤ D.a * ‖q‖ := by
        calc ‖q‖ = ‖D.Bi (D.B q)‖ := by rw [D.Bi_B]
          _ = ‖D.Bi q‖ := by rw [hfix.2]
          _ ≤ ‖D.Bi‖ * ‖q‖ := D.Bi.le_opNorm _
          _ ≤ D.a * ‖q‖ := by gcongr; exact D.hBi
      have ha : (D.a : ℝ) < 1 := by exact_mod_cast D.a_lt
      have : ‖q‖ ≤ 0 := by nlinarith [norm_nonneg q]
      exact norm_le_zero_iff.1 this
    rw [hp, hq]; rfl
  have : Nonempty (E₁ × E₂) := ⟨0⟩
  refine ⟨(H.isOpenEmbedding.toOpenPartialHomeomorph H).restrOpen (ball 0 r) isOpen_ball, ?_, ?_, ?_⟩
  · simp [hr]
  · simpa using hH0
  · intro u t γ hu hγ0 hγ hγs
    have hu' : ∀ s ∈ uIcc 0 t, γ s ∈ ball (0 : E₁ × E₂) r := fun s hs => by
      have := hγs s hs
      simpa using this
    have hsol : ∀ s ∈ uIcc 0 t, HasDerivWithinAt γ (A (γ s) + φ (γ s)) (uIcc 0 t) s := fun s hs => by
      have := hγ s hs
      rwa [hball _ (hu' s hs)] at this
    have heq := LocalUnique.eq_at (Flow.lipschitz_field A hφL) t hsol
      (f := γ) (g := fun s => Φ s u) (fun s _ => (hflow.deriv u s).hasDerivWithinAt)
      (by rw [hγ0, hflow.zero])
    show H (γ t) = _
    rw [heq, hH]
    rfl

end

end TuriMath.HartmanGrobman.Abstract
