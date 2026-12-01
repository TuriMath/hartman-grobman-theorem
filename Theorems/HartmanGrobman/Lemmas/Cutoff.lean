import Mathlib

/-!
# Lemma 2a: cut-off of the nonlinear part (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#5`.  If `g` is `C¹` near `0` with `g 0 = 0` and
`Dg(0) = A`, then for every `ε > 0` there is a globally bounded, globally `ε`-Lipschitz map `φ`
with `g x = A x + φ x` on a small ball around `0`.  The cut-off is a Lipschitz (not smooth) bump,
which is all that is needed.
-/

set_option linter.unusedSectionVars false

open scoped NNReal
open Metric

namespace TuriMath.HartmanGrobman.Cutoff

/-- The radial bump: `1` on the ball of radius `r`, `0` outside the ball of radius `2r`. -/
noncomputable def chi {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) : ℝ :=
  max 0 (min 1 (2 - ‖x‖ / r))

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chi_nonneg (r : ℝ) (x : E) : 0 ≤ chi r x := le_max_left _ _

theorem chi_le_one (r : ℝ) (x : E) : chi r x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem chi_of_le {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) : chi r x = 1 := by
  have : 1 ≤ 2 - ‖x‖ / r := by
    have : ‖x‖ / r ≤ 1 := (div_le_one hr).2 hx
    linarith
  simp [chi, this]

theorem chi_of_ge {r : ℝ} (hr : 0 < r) {x : E} (hx : 2 * r ≤ ‖x‖) : chi r x = 0 := by
  have : 2 ≤ ‖x‖ / r := by rw [le_div_iff₀ hr]; linarith
  have : 2 - ‖x‖ / r ≤ 0 := by linarith
  exact le_antisymm (max_le le_rfl ((min_le_right _ _).trans this)) (le_max_left _ _)

theorem abs_chi_sub_le {r : ℝ} (hr : 0 < r) (x y : E) : |chi r x - chi r y| ≤ ‖x - y‖ / r := by
  have h1 : |‖x‖ / r - ‖y‖ / r| ≤ ‖x - y‖ / r := by
    rw [← sub_div, abs_div, abs_of_pos hr]
    gcongr
    simpa using abs_norm_sub_norm_le x y
  rw [abs_le] at h1 ⊢
  unfold chi
  constructor <;>
  · simp only [max_def, min_def]
    split_ifs <;> linarith [h1.1, h1.2]

/-- Cut-off lemma. -/
theorem exists_cutoff (g : E → E) (A : E →L[ℝ] E) (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0)
    (hA : fderiv ℝ g 0 = A) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ φ : E → E, LipschitzWith ε φ ∧ (∃ M, ∀ x, ‖φ x‖ ≤ M) ∧
      ∃ r > 0, ∀ x ∈ ball (0 : E) r, g x = A x + φ x := by
  set δ : ℝ≥0 := ε / 3 with hδ
  have hδpos : 0 < δ := by positivity
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hev : ∀ᶠ x in nhds (0 : E), ‖fderiv ℝ g x - A‖ < δ := by
    have := (hcont.tendsto 0).sub_const A |>.norm
    rw [hA, sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by exact_mod_cast hδpos))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set φ0 : E → E := fun x => g x - A x with hφ0
  have hdiff : Differentiable ℝ g := (hg.differentiable (by simp))
  have hφ0L : LipschitzOnWith δ φ0 (ball 0 ρ) := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x _ => ?_) (fun x hx => ?_)
      (convex_ball 0 ρ)
    · exact (hdiff x).sub A.differentiableAt
    · have : fderiv ℝ φ0 x = fderiv ℝ g x - A := by
        rw [hφ0, fderiv_fun_sub (hdiff x) A.differentiableAt, A.fderiv]
      rw [this, ← NNReal.coe_le_coe]
      exact (hball x hx).le
  set r := ρ / 2 with hr
  have hrpos : 0 < r := by positivity
  have hφ0zero : φ0 0 = 0 := by simp [hφ0, h0]
  have hφ0bd : ∀ x, ‖x‖ < 2 * r → ‖φ0 x‖ ≤ 2 * r * δ := by
    intro x hx
    have hx' : x ∈ ball (0 : E) ρ := by rw [mem_ball_zero_iff]; linarith
    have := hφ0L.dist_le_mul x hx' 0 (mem_ball_self hρ)
    rw [dist_zero_right, hφ0zero, dist_zero_right] at this
    calc ‖φ0 x‖ ≤ δ * ‖x‖ := by simpa [dist_eq_norm] using this
      _ ≤ δ * (2 * r) := by gcongr
      _ = _ := by ring
  set φ : E → E := fun x => chi r x • φ0 x with hφ
  have hφ0in : ∀ x y, ‖x‖ < 2 * r → ‖y‖ < 2 * r → ‖φ0 x - φ0 y‖ ≤ δ * ‖x - y‖ := by
    intro x y hx hy
    have hx' : x ∈ ball (0 : E) ρ := by rw [mem_ball_zero_iff]; linarith
    have hy' : y ∈ ball (0 : E) ρ := by rw [mem_ball_zero_iff]; linarith
    simpa [dist_eq_norm] using hφ0L.dist_le_mul x hx' y hy'
  -- one point inside, one outside
  have mixed : ∀ x y : E, ‖x‖ < 2 * r → 2 * r ≤ ‖y‖ → ‖φ x - φ y‖ ≤ 2 * δ * ‖x - y‖ := by
    intro x y hx hy
    have hy0 : φ y = 0 := by simp [hφ, chi_of_ge hrpos hy]
    rw [hy0, sub_zero]
    have h1 : chi r x ≤ ‖x - y‖ / r := by
      have : chi r x = chi r x - chi r y := by rw [chi_of_ge hrpos hy, sub_zero]
      rw [this]; exact (le_abs_self _).trans (abs_chi_sub_le hrpos x y)
    calc ‖φ x‖ = chi r x * ‖φ0 x‖ := by
          simp [hφ, norm_smul, abs_of_nonneg (chi_nonneg r x)]
      _ ≤ (‖x - y‖ / r) * (2 * r * δ) := by
          gcongr
          exact hφ0bd x hx
      _ = _ := by field_simp
  refine ⟨φ, ?_, ⟨2 * r * δ, fun x => ?_⟩, r, hrpos, fun x hx => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [dist_eq_norm]
    have hε3 : (ε : ℝ) = 3 * δ := by simp [hδ]; ring
    rw [hε3]
    have hδ0 : (0 : ℝ) ≤ δ := δ.2
    rcases lt_or_ge ‖x‖ (2 * r) with hx | hx <;> rcases lt_or_ge ‖y‖ (2 * r) with hy | hy
    · have hdec : φ x - φ y = chi r x • (φ0 x - φ0 y) + (chi r x - chi r y) • φ0 y := by
        simp only [hφ, smul_sub, sub_smul]; abel
      rw [hdec]
      calc ‖chi r x • (φ0 x - φ0 y) + (chi r x - chi r y) • φ0 y‖
          ≤ ‖chi r x • (φ0 x - φ0 y)‖ + ‖(chi r x - chi r y) • φ0 y‖ := norm_add_le _ _
        _ ≤ δ * ‖x - y‖ + (‖x - y‖ / r) * (2 * r * δ) := by
            gcongr
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg r x)]
              calc chi r x * ‖φ0 x - φ0 y‖ ≤ 1 * ‖φ0 x - φ0 y‖ := by
                    gcongr; exact chi_le_one r x
                _ ≤ _ := by rw [one_mul]; exact hφ0in x y hx hy
            · rw [norm_smul, Real.norm_eq_abs]
              gcongr
              · exact abs_chi_sub_le hrpos x y
              · exact hφ0bd y hy
        _ = 3 * δ * ‖x - y‖ := by field_simp; ring
    · have := mixed x y hx hy
      nlinarith [norm_nonneg (x - y)]
    · have := mixed y x hy hx
      rw [norm_sub_rev (φ y) (φ x), norm_sub_rev y x] at this
      nlinarith [norm_nonneg (x - y)]
    · have hx0 : φ x = 0 := by simp [hφ, chi_of_ge hrpos hx]
      have hy0 : φ y = 0 := by simp [hφ, chi_of_ge hrpos hy]
      rw [hx0, hy0]; simp
      positivity
  · have hbd : ‖φ x‖ ≤ 2 * r * δ := by
      rcases lt_or_ge ‖x‖ (2 * r) with hx | hx
      · calc ‖φ x‖ = chi r x * ‖φ0 x‖ := by
              simp [hφ, norm_smul, abs_of_nonneg (chi_nonneg r x)]
          _ ≤ 1 * (2 * r * δ) := by
              gcongr
              · exact chi_le_one r x
              · exact hφ0bd x hx
          _ = _ := one_mul _
      · have : φ x = 0 := by simp [hφ, chi_of_ge hrpos hx]
        rw [this]; simp
        positivity
    exact hbd
  · have hx' : ‖x‖ ≤ r := by rw [mem_ball_zero_iff] at hx; exact hx.le
    simp only [hφ, chi_of_le hrpos hx', one_smul, hφ0]
    abel

end

end TuriMath.HartmanGrobman.Cutoff
