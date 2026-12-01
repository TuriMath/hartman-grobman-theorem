import Mathlib
import Theorems.HartmanGrobman.A

/-!
# Lemma 1: hyperbolic splitting, exponential bounds, adapted norm (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#4`.  For a real hyperbolic matrix `A` we prove
(`exists_adapted_splitting`):

* `ℝⁿ = P ⊕ Q` with `P`, `Q` both `A`-invariant (`P` is the stable and `Q` the unstable subspace);
* `‖exp (t A) v‖ ≤ C e^{-l t} ‖v‖` for `v ∈ P`, `t ≥ 0`, and `‖exp (-t A) v‖ ≤ C e^{-l t} ‖v‖` for `v ∈ Q`,
  `t ≥ 0` (matrix exponential, sup norm on `ℝⁿ`);
* seminorms `ps`, `pu`, equivalent to the sup norm (`‖v‖ ≤ p v ≤ K ‖v‖`, so definite norms on `P`, `Q`), in
  which `exp A` is a strict contraction on `P` (`ps (exp A v) ≤ a ps v`) and `exp (-A)` on `Q`, `a < 1`.

The proof complexifies: `ℂⁿ` splits into generalized eigenspaces of `A_ℂ`, `Ws`/`Wu` collect those with
`Re μ < 0`/`Re μ > 0`.  On one generalized eigenspace `exp (t A_ℂ) = e^{μ t} exp (t N)` with `N` nilpotent, which
is `e^{μ t}` times a polynomial in `t`; finitely many eigenvalues give a uniform rate.  `Ws`, `Wu` are invariant
under coordinatewise conjugation, so they descend to real subspaces.
-/

set_option linter.unusedSectionVars false

namespace TuriMath.HartmanGrobman.Splitting

open NormedSpace Module Matrix


section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]

theorem exp_apply_hasSum (N : W →L[ℂ] W) (v : W) (t : ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k) • (N ^ k) v) (exp ((t : ℂ) • N) v) := by
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N)).mapL (ContinuousLinearMap.apply ℂ W v)
  convert h1 using 1
  · ext k
    simp [smul_pow, mul_smul, Complex.coe_smul]
    rw [← Complex.ofReal_pow, Complex.coe_smul]
  · rfl

theorem exp_apply_eq_sum (N : W →L[ℂ] W) (v : W) (d : ℕ) (hv : (N ^ d) v = 0) (t : ℝ) :
    exp ((t : ℂ) • N) v = ∑ k ∈ Finset.range d, ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k) • (N ^ k) v := by
  have h2 := exp_apply_hasSum N v t
  have h3 : ∀ k ∉ Finset.range d, ((k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k) • (N ^ k) v = 0 := by
    intro k hk
    have hk' : d ≤ k := by simpa using hk
    have : (N ^ k) v = 0 := by
      rw [show k = (k - d) + d by omega, pow_add]
      simp [hv]
    simp [this]
  exact h2.unique (hasSum_sum_of_ne_finset_zero h3)

/-- norm bound of the nilpotent part -/
theorem norm_exp_nilp_le (N : W →L[ℂ] W) (v : W) (d : ℕ) (hv : (N ^ d) v = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • N) v‖ ≤ (1 + t) ^ d * (∑ k ∈ Finset.range d, ‖N‖ ^ k) * ‖v‖ := by
  rw [exp_apply_eq_sum N v d hv t]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k < d := Finset.mem_range.1 hk
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht]
  have h1 : ‖(N ^ k) v‖ ≤ ‖N‖ ^ k * ‖v‖ :=
    ((N ^ k).le_opNorm v).trans (by
      gcongr
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp; exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' N hk0)
  have h2 : ((k.factorial : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k))
  have h3 : t ^ k ≤ (1 + t) ^ d := by
    calc t ^ k ≤ (1 + t) ^ k := by gcongr; linarith
      _ ≤ (1 + t) ^ d := pow_le_pow_right₀ (by linarith) hk'.le
  calc (k.factorial : ℝ)⁻¹ * t ^ k * ‖(N ^ k) v‖ ≤ 1 * (1 + t) ^ d * (‖N‖ ^ k * ‖v‖) := by
        gcongr
    _ = _ := by ring

/-- `(1+t)^D ≤ (1 + 2D/a)^D e^{(a/2) t}`. -/
theorem poly_le_exp {a : ℝ} (ha : 0 < a) (D : ℕ) (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ D ≤ (1 + 2 * D / a) ^ D * Real.exp (a / 2 * t) := by
  have hε : 0 < a / (2 * D) := by positivity
  set ε := a / (2 * D) with hεdef
  have h1 : t ≤ Real.exp (ε * t) / ε := by
    rw [le_div_iff₀ hε]
    have := Real.add_one_le_exp (ε * t)
    nlinarith
  have h2 : 1 + t ≤ (1 + ε⁻¹) * Real.exp (ε * t) := by
    have e1 : 1 ≤ Real.exp (ε * t) := Real.one_le_exp (by positivity)
    calc 1 + t ≤ Real.exp (ε * t) + Real.exp (ε * t) / ε := add_le_add e1 h1
      _ = _ := by field_simp
  have h3 : ε⁻¹ = 2 * D / a := by rw [hεdef]; field_simp
  rw [h3] at h2
  calc (1 + t) ^ D ≤ ((1 + 2 * D / a) * Real.exp (ε * t)) ^ D := by gcongr
    _ = (1 + 2 * D / a) ^ D * Real.exp (a / 2 * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      rw [hεdef]; field_simp

theorem exp_bound_genEigen (T : W →L[ℂ] W) (μ : ℂ) {a : ℝ} (ha : 0 < a) (hμ : μ.re ≤ -a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ, ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • T) v‖ ≤ C * Real.exp (-(a / 2) * t) * ‖v‖ := by
  set d := finrank ℂ W with hd
  set N : W →L[ℂ] W := T - μ • 1 with hN
  set K : ℝ := ∑ k ∈ Finset.range d, ‖N‖ ^ k with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun k _ => by positivity
  set D := d + 1 with hD
  refine ⟨K * (1 + 2 * D / a) ^ D, by positivity, fun v hv t ht => ?_⟩
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at hv
  have hv' : (N ^ d) v = 0 := by
    have e : ((T : W →ₗ[ℂ] W) - μ • 1) = (N : W →ₗ[ℂ] W) := by
      rw [hN]; simp
    rw [e] at hv
    rw [← ContinuousLinearMap.toLinearMap_pow] at hv
    exact hv
  have hsplit : exp ((t : ℂ) • T) v = exp ((t : ℂ) * μ) • exp ((t : ℂ) • N) v := by
    have hT : (t : ℂ) • T = ((t : ℂ) * μ) • (1 : W →L[ℂ] W) + (t : ℂ) • N := by
      rw [hN, smul_sub, smul_smul]; abel
    have hc : Commute (((t : ℂ) * μ) • (1 : W →L[ℂ] W)) ((t : ℂ) • N) :=
      ((Commute.one_left N).smul_left _).smul_right _
    have hr : ∀ x : W →L[ℂ] W, x ∈ Metric.eball (0 : W →L[ℂ] W) (expSeries ℂ (W →L[ℂ] W)).radius :=
      fun x => (expSeries_radius_eq_top ℂ (W →L[ℂ] W)).symm ▸ edist_lt_top _ _
    rw [hT, exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hc (hr _) (hr _)]
    have : ∀ (c : ℂ) (w : W), exp (c • (1 : W →L[ℂ] W)) w = exp c • w := by
      intro c w
      have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) (c • (1 : W →L[ℂ] W))).mapL
        (ContinuousLinearMap.apply ℂ W w)
      have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const w
      refine h1.unique ?_
      convert h2 using 1
      ext k
      simp [smul_pow, mul_smul]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, this]
  have hn := norm_exp_nilp_le N v d hv' ht
  have hexp : ‖exp ((t : ℂ) * μ)‖ ≤ Real.exp (-a * t) := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
    apply Real.exp_le_exp.2
    simp
    nlinarith
  have hpoly := poly_le_exp ha D (Nat.succ_pos _) ht
  have hpow : (1 + t) ^ d ≤ (1 + t) ^ D := pow_le_pow_right₀ (by linarith) (Nat.le_succ d)
  rw [hsplit, norm_smul]
  calc ‖exp ((t : ℂ) * μ)‖ * ‖exp ((t : ℂ) • N) v‖
      ≤ Real.exp (-a * t) * ((1 + t) ^ D * K * ‖v‖) := by
        gcongr
        exact hn.trans (by gcongr)
    _ ≤ Real.exp (-a * t) * ((1 + 2 * D / a) ^ D * Real.exp (a / 2 * t) * K * ‖v‖) := by gcongr
    _ = (K * (1 + 2 * D / a) ^ D) * Real.exp (-(a / 2) * t) * ‖v‖ := by
        have : Real.exp (-a * t) * Real.exp (a / 2 * t) = Real.exp (-(a / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = (Real.exp (-a * t) * Real.exp (a / 2 * t)) * (1 + 2 * D / a) ^ D * K * ‖v‖ := by ring
          _ = _ := by rw [this]; ring

/-- Exponential decay of `exp (t T)` on a subspace `U`, at rate `l`. -/
def Bdd (T : W →L[ℂ] W) (U : Submodule ℂ W) (l : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ U, ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • T) v‖ ≤ C * Real.exp (-l * t) * ‖v‖

theorem Bdd.bot (T : W →L[ℂ] W) (l : ℝ) : Bdd T ⊥ l :=
  ⟨0, le_rfl, fun v hv t _ => by simp [(Submodule.mem_bot ℂ).1 hv]⟩

theorem Bdd.mono {T : W →L[ℂ] W} {U V : Submodule ℂ W} {l : ℝ} (h : Bdd T V l) (hUV : U ≤ V) : Bdd T U l := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun v hv => h v (hUV hv)⟩

theorem Bdd.mono_rate {T : W →L[ℂ] W} {U : Submodule ℂ W} {l l' : ℝ} (h : Bdd T U l) (hl : l' ≤ l) : Bdd T U l' := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun v hv t ht => (h v hv t ht).trans ?_⟩
  gcongr

theorem Bdd.sup {T : W →L[ℂ] W} {U₁ U₂ : Submodule ℂ W} {l : ℝ} (hd : Disjoint U₁ U₂)
    (h₁ : Bdd T U₁ l) (h₂ : Bdd T U₂ l) : Bdd T (U₁ ⊔ U₂) l := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  let f : (U₁ × U₂) →ₗ[ℂ] W := (U₁.subtype.coprod U₂.subtype)
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have hab' : (a : W) + b = 0 := by simpa [f] using hab
    have ha : (a : W) ∈ U₁ ⊓ U₂ := ⟨a.2, by
      have : (a : W) = -(b : W) := eq_neg_of_add_eq_zero_left hab'
      rw [this]; exact U₂.neg_mem b.2⟩
    rw [hd.eq_bot] at ha
    have ha0 : a = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 ha)
    have hb0 : b = 0 := by
      apply Subtype.ext
      simpa [ha0] using hab'
    simp [ha0, hb0]
  obtain ⟨K, hK0, hK⟩ := f.exists_antilipschitzWith hker
  have key : ∀ (a : U₁) (b : U₂), ‖(a : W)‖ ≤ K * ‖(a : W) + b‖ ∧ ‖(b : W)‖ ≤ K * ‖(a : W) + b‖ := by
    intro a b
    have := hK.le_mul_dist (a, b) 0
    have e : f (a, b) = (a : W) + b := by simp [f]
    rw [map_zero, e, dist_zero_right, dist_zero_right, Prod.norm_def] at this
    exact ⟨(le_max_left (‖a‖) ‖b‖).trans this, (le_max_right (‖a‖) ‖b‖).trans this⟩
  refine ⟨(C₁ + C₂) * K, by positivity, fun v hv t ht => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨ka, kb⟩ := key ⟨a, ha⟩ ⟨b, hb⟩
  simp only at ka kb
  rw [map_add]
  refine (norm_add_le _ _).trans ?_
  have e := Real.exp_nonneg (-l * t)
  calc _ ≤ C₁ * Real.exp (-l * t) * ‖a‖ + C₂ * Real.exp (-l * t) * ‖b‖ :=
        add_le_add (h₁ a ha t ht) (h₂ b hb t ht)
    _ ≤ C₁ * Real.exp (-l * t) * (K * ‖a + b‖) + C₂ * Real.exp (-l * t) * (K * ‖a + b‖) := by gcongr
    _ = _ := by ring

theorem Bdd.biSup {T : W →L[ℂ] W} {l : ℝ} (F : Finset ℂ)
    (hF : ∀ μ ∈ F, Bdd T (Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) l) :
    Bdd T (⨆ μ ∈ F, Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) l := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using Bdd.bot T l
  | insert a s ha ih =>
    rw [Finset.iSup_insert]
    refine Bdd.sup ?_ (hF a (Finset.mem_insert_self _ _)) (ih fun μ hμ => hF μ (Finset.mem_insert_of_mem hμ))
    have := (Module.End.independent_maxGenEigenspace (T : W →ₗ[ℂ] W)).disjoint_biSup (x := a) (y := (s : Set ℂ))
      (by simpa using ha)
    simpa using this

/-- Stable part: the sum of the generalized eigenspaces of eigenvalues with negative real part. -/
noncomputable def Ws (T : W →L[ℂ] W) : Submodule ℂ W :=
  ⨆ μ ∈ {μ : ℂ | μ.re < 0}, Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ

/-- Unstable part. -/
noncomputable def Wu (T : W →L[ℂ] W) : Submodule ℂ W :=
  ⨆ μ ∈ {μ : ℂ | 0 < μ.re}, Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ

theorem maxGen_eq_bot_of_not_hasEigenvalue (T : W →L[ℂ] W) {μ : ℂ}
    (h : ¬ Module.End.HasEigenvalue (T : W →ₗ[ℂ] W) μ) : Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ = ⊥ := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
  by_contra hne
  exact h (Module.End.hasEigenvalue_of_hasGenEigenvalue (Module.End.hasGenEigenvalue_iff.2 hne))

theorem disjoint_Ws_Wu (T : W →L[ℂ] W) : Disjoint (Ws T) (Wu T) := by
  refine (Module.End.independent_maxGenEigenspace (T : W →ₗ[ℂ] W)).disjoint_biSup_biSup ?_
  rw [Set.disjoint_left]
  intro μ h1 h2
  have h1' : μ.re < 0 := h1
  have h2' : 0 < μ.re := h2
  linarith

theorem codisjoint_Ws_Wu (T : W →L[ℂ] W) (hT : ∀ μ, Module.End.HasEigenvalue (T : W →ₗ[ℂ] W) μ → μ.re ≠ 0) :
    Codisjoint (Ws T) (Wu T) := by
  rw [codisjoint_iff, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (T : W →ₗ[ℂ] W)]
  refine iSup_le fun μ => ?_
  by_cases he : Module.End.HasEigenvalue (T : W →ₗ[ℂ] W) μ
  · rcases lt_or_gt_of_ne (hT μ he) with h | h
    · exact le_sup_of_le_left (le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℂ | μ.re < 0}) =>
        Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) μ h)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℂ | 0 < μ.re}) =>
        Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) μ h)
  · rw [maxGen_eq_bot_of_not_hasEigenvalue T he]; exact bot_le

theorem isCompl_Ws_Wu (T : W →L[ℂ] W) (hT : ∀ μ, Module.End.HasEigenvalue (T : W →ₗ[ℂ] W) μ → μ.re ≠ 0) :
    IsCompl (Ws T) (Wu T) := ⟨disjoint_Ws_Wu T, codisjoint_Ws_Wu T hT⟩

theorem mapsTo_Ws (T : W →L[ℂ] W) {v : W} (hv : v ∈ Ws T) : T v ∈ Ws T := by
  have : ∀ μ, Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ ≤
      (Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ).comap (T : W →ₗ[ℂ] W) := fun μ x hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (T : W →ₗ[ℂ] W)) μ hx
  have h2 : Ws T ≤ (Ws T).comap (T : W →ₗ[ℂ] W) := by
    refine iSup₂_le fun μ hμ => (this μ).trans ?_
    refine Submodule.comap_mono ?_
    exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℂ | μ.re < 0}) =>
        Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) μ hμ
  exact h2 hv

theorem mapsTo_Wu (T : W →L[ℂ] W) {v : W} (hv : v ∈ Wu T) : T v ∈ Wu T := by
  have : ∀ μ, Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ ≤
      (Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ).comap (T : W →ₗ[ℂ] W) := fun μ x hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (T : W →ₗ[ℂ] W)) μ hx
  have h2 : Wu T ≤ (Wu T).comap (T : W →ₗ[ℂ] W) := by
    refine iSup₂_le fun μ hμ => (this μ).trans ?_
    refine Submodule.comap_mono ?_
    exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℂ | 0 < μ.re}) =>
        Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) μ hμ
  exact h2 hv

theorem exists_rate (F : Finset ℂ) (hF : ∀ μ ∈ F, μ.re < 0) : ∃ a : ℝ, 0 < a ∧ ∀ μ ∈ F, μ.re ≤ -a := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert x s hx ih =>
    obtain ⟨a, ha, h⟩ := ih fun μ hμ => hF μ (Finset.mem_insert_of_mem hμ)
    have hx' := hF x (Finset.mem_insert_self _ _)
    refine ⟨min a (-x.re), lt_min ha (by linarith), fun μ hμ => ?_⟩
    rcases Finset.mem_insert.1 hμ with rfl | hμ
    · have := min_le_right a (-μ.re); linarith
    · have := min_le_left a (-x.re); linarith [h μ hμ]

theorem bdd_Ws (T : W →L[ℂ] W) : ∃ l : ℝ, 0 < l ∧ Bdd T (Ws T) l := by
  classical
  set F : Finset ℂ := (Module.End.finite_hasEigenvalue (T : W →ₗ[ℂ] W)).toFinset.filter (fun μ => μ.re < 0) with hF
  obtain ⟨a, ha, hra⟩ := exists_rate F (fun μ hμ => (Finset.mem_filter.1 hμ).2)
  refine ⟨a / 2, by positivity, ?_⟩
  have h1 : Bdd T (⨆ μ ∈ F, Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) (a / 2) := by
    refine Bdd.biSup F fun μ hμ => ?_
    obtain ⟨C, hC, hb⟩ := exp_bound_genEigen T μ ha (hra μ hμ)
    exact ⟨C, hC, hb⟩
  refine h1.mono ?_
  refine iSup₂_le fun μ hμ => ?_
  by_cases he : Module.End.HasEigenvalue (T : W →ₗ[ℂ] W) μ
  · exact le_iSup₂ (f := fun μ (_ : μ ∈ F) => Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) μ
      (by simp [hF, he]; exact hμ)
  · rw [maxGen_eq_bot_of_not_hasEigenvalue T he]; exact bot_le

theorem maxGen_neg (T : W →L[ℂ] W) (μ : ℂ) :
    Module.End.maxGenEigenspace ((-T : W →L[ℂ] W) : W →ₗ[ℂ] W) (-μ) =
      Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ := by
  ext x
  simp only [Module.End.mem_maxGenEigenspace]
  have e : (((-T : W →L[ℂ] W) : W →ₗ[ℂ] W) - (-μ) • (1 : Module.End ℂ W)) =
      -((T : W →ₗ[ℂ] W) - μ • 1) := by
    ext y; simp; abel
  rw [e]
  refine exists_congr fun k => ?_
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_pow]
  · rw [h.neg_pow]; simp

theorem Wu_eq (T : W →L[ℂ] W) : Wu T = Ws (-T) := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    rw [← maxGen_neg]
    exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℂ | μ.re < 0}) =>
      Module.End.maxGenEigenspace ((-T : W →L[ℂ] W) : W →ₗ[ℂ] W) μ) (-μ) (by
        show (-μ).re < 0
        have : 0 < μ.re := hμ
        simp; linarith)
  · refine iSup₂_le fun μ hμ => ?_
    have : Module.End.maxGenEigenspace ((-T : W →L[ℂ] W) : W →ₗ[ℂ] W) μ =
        Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) (-μ) := by
      rw [← maxGen_neg T (-μ), neg_neg]
    rw [this]
    exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℂ | 0 < μ.re}) =>
      Module.End.maxGenEigenspace (T : W →ₗ[ℂ] W) μ) (-μ) (by
        show 0 < (-μ).re
        have : μ.re < 0 := hμ
        simp; linarith)

theorem bdd_Wu (T : W →L[ℂ] W) : ∃ l : ℝ, 0 < l ∧ Bdd (-T) (Wu T) l := by
  rw [Wu_eq]; exact bdd_Ws (-T)
end

section MatrixExp
variable {n : ℕ}
section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem exp_mulVec_hasSum (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * t ^ k) • ((A ^ k) *ᵥ x)) (exp (t • A) *ᵥ x) := by
  have h1 := exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  let g : Matrix (Fin n) (Fin n) ℝ →+ (Fin n → ℝ) :=
    ⟨⟨fun M => M *ᵥ x, zero_mulVec _⟩, fun M N => by simp [add_mulVec]⟩
  have hg : Continuous g := by
    show Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ x
    exact continuous_id.matrix_mulVec continuous_const
  have h2 := h1.map g hg
  convert h2 using 1
  · ext k
    simp [g, smul_pow, smul_mulVec]
    ring
  · rfl
end
end MatrixExp

/-! ## The real matrix case -/

section Real

variable {n : ℕ}

/-- The inclusion `ℝⁿ → ℂⁿ`. -/
def ι (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

/-- Coordinatewise complex conjugation on `ℂⁿ`. -/
def cj (v : Fin n → ℂ) : Fin n → ℂ := fun i => starRingEnd ℂ (v i)

/-- The complexification of a real matrix, as a continuous `ℂ`-linear map of `ℂⁿ`. -/
noncomputable def TC (A : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map (algebraMap ℝ ℂ)))

theorem TC_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) :
    TC A v = (A.map (algebraMap ℝ ℂ)) *ᵥ v := by
  simp [TC]

theorem TC_ι (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : TC A (ι x) = ι (A *ᵥ x) := by
  ext i
  rw [TC_apply]
  have := RingHom.map_mulVec (algebraMap ℝ ℂ) A x i
  show _ = ((A *ᵥ x) i : ℂ)
  exact this.symm

theorem TC_cj (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) : cj (TC A v) = TC A (cj v) := by
  ext i
  simp [cj, TC_apply, Matrix.mulVec, dotProduct, map_sum]

theorem ι_add (x y : Fin n → ℝ) : ι (x + y) = ι x + ι y := by
  ext i; simp [ι]

theorem ι_smul (r : ℝ) (x : Fin n → ℝ) : ι (r • x) = (r : ℂ) • ι x := by
  ext i; simp [ι]

theorem ι_norm (x : Fin n → ℝ) : ‖ι x‖ = ‖x‖ := by
  simp only [Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  simp [ι]

theorem ι_zero : ι (0 : Fin n → ℝ) = 0 := by ext i; simp [ι]

theorem ι_injective : Function.Injective (ι : (Fin n → ℝ) → Fin n → ℂ) := by
  intro x y h
  ext i
  have := congrFun h i
  simpa [ι] using this

theorem ι_continuous : Continuous (ι : (Fin n → ℝ) → Fin n → ℂ) := by
  unfold ι
  fun_prop

/-- `exp (t A)` and the complex exponential agree on real vectors. -/
theorem ι_exp (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    ι (NormedSpace.exp (t • A) *ᵥ x) = NormedSpace.exp ((t : ℂ) • TC A) (ι x) := by
  have h1 := exp_mulVec_hasSum A t x
  have h2 := exp_apply_hasSum (TC A) (ι x) t
  let g : (Fin n → ℝ) →+ (Fin n → ℂ) := ⟨⟨ι, ι_zero⟩, ι_add⟩
  have h3 := h1.map g ι_continuous
  refine h3.unique ?_
  convert h2 using 1
  ext k
  have hk : ∀ k : ℕ, (TC A ^ k) (ι x) = ι ((A ^ k) *ᵥ x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, TC_ι, pow_succ',
        ← Matrix.mulVec_mulVec]
  simp only [Function.comp_apply, g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hk, ι_smul]
  simp

end Real

section Descent

variable {n : ℕ}

/-- Conjugation as a semilinear map. -/
def cjL : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) where
  toFun := cj
  map_add' x y := by ext i; simp [cj]
  map_smul' c x := by ext i; simp [cj]

theorem cj_cj (v : Fin n → ℂ) : cj (cj v) = v := by ext i; simp [cj]

theorem cj_ι (x : Fin n → ℝ) : cj (ι x) = ι x := by ext i; simp [cj, ι]

theorem cj_maxGen (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) {v : Fin n → ℂ}
    (hv : v ∈ Module.End.maxGenEigenspace (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ) :
    cj v ∈ Module.End.maxGenEigenspace (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (starRingEnd ℂ μ) := by
  rw [Module.End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have key : ∀ (k : ℕ) (w : Fin n → ℂ),
      cj ((((TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) - μ • 1) ^ k) w) =
        (((TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) - (starRingEnd ℂ μ) • 1) ^ k) (cj w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      have : ∀ u : Fin n → ℂ, cj (((TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) - μ • 1) u) =
          ((TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) - (starRingEnd ℂ μ) • 1) (cj u) := by
        intro u
        ext i
        have := congrFun (TC_cj A u) i
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, cj,
          smul_eq_mul, map_sub, map_mul] at this ⊢
        simp only [ContinuousLinearMap.coe_coe]
        rw [this]
      rw [ih, this]
  rw [← key, hk]
  ext i; simp [cj]

theorem cj_mem_biSup (A : Matrix (Fin n) (Fin n) ℝ) (S : Set ℂ) (hS : ∀ μ ∈ S, starRingEnd ℂ μ ∈ S)
    {v : Fin n → ℂ}
    (hv : v ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ) :
    cj v ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ := by
  have h : (⨆ μ ∈ S, Module.End.maxGenEigenspace (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ) ≤
      (⨆ μ ∈ S, Module.End.maxGenEigenspace (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ).comap cjL := by
    refine iSup₂_le fun μ hμ w hw => ?_
    have := cj_maxGen A μ hw
    exact (le_iSup₂ (f := fun μ (_ : μ ∈ S) =>
      Module.End.maxGenEigenspace (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ) (starRingEnd ℂ μ) (hS μ hμ)) this
  exact h hv

theorem cj_Ws (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℂ} (hv : v ∈ Ws (TC A)) : cj v ∈ Ws (TC A) :=
  cj_mem_biSup A {μ : ℂ | μ.re < 0} (fun μ hμ => by simpa using hμ) hv

theorem cj_Wu (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℂ} (hv : v ∈ Wu (TC A)) : cj v ∈ Wu (TC A) :=
  cj_mem_biSup A {μ : ℂ | 0 < μ.re} (fun μ hμ => by simpa using hμ) hv

end Descent

section Final

variable {n : ℕ}

/-- `ι` as a real-linear map. -/
def ιL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := ι
  map_add' := ι_add
  map_smul' r x := by simpa using ι_smul r x

theorem hyp_eigen {A : Matrix (Fin n) (Fin n) ℝ} (hA : TuriMath.HartmanGrobman.A.IsHyperbolic A) :
    ∀ μ, Module.End.HasEigenvalue (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) μ → μ.re ≠ 0 := by
  intro μ hμ
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly] at hμ
  apply hA μ
  have : (TC A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = Matrix.toLin' (A.map (algebraMap ℝ ℂ)) := by
    simp [TC]
  rw [this, Matrix.charpoly_toLin'] at hμ
  exact hμ

theorem real_isCompl {A : Matrix (Fin n) (Fin n) ℝ} (hA : TuriMath.HartmanGrobman.A.IsHyperbolic A) :
    IsCompl (((Ws (TC A)).restrictScalars ℝ).comap (ιL (n := n)))
      (((Wu (TC A)).restrictScalars ℝ).comap (ιL (n := n))) := by
  have hc := isCompl_Ws_Wu (TC A) (hyp_eigen hA)
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have h1 : ι x ∈ Ws (TC A) := hx1
    have h2 : ι x ∈ Wu (TC A) := hx2
    have := (disjoint_Ws_Wu (TC A)).eq_bot ▸ (show ι x ∈ Ws (TC A) ⊓ Wu (TC A) from ⟨h1, h2⟩)
    have h0 : ι x = 0 := (Submodule.mem_bot ℂ).1 this
    exact ι_injective (h0.trans ι_zero.symm)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : ι x ∈ Ws (TC A) ⊔ Wu (TC A) := by rw [hc.sup_eq_top]; trivial
    obtain ⟨s, hs, u, hu, hsu⟩ := Submodule.mem_sup.1 hx
    have e1 : cj s + cj u = ι x := by
      have := congrArg cj hsu
      rw [cj_ι] at this
      rw [← this]; ext i; simp [cj]
    have e2 : s - cj s = cj u - u := by
      have : s + u = cj s + cj u := hsu.trans e1.symm
      calc s - cj s = (s + u) - (cj s + u) := by abel
        _ = (cj s + cj u) - (cj s + u) := by rw [this]
        _ = cj u - u := by abel
    have hmem1 : s - cj s ∈ Ws (TC A) := (Ws (TC A)).sub_mem hs (cj_Ws A hs)
    have hmem2 : s - cj s ∈ Wu (TC A) := e2 ▸ (Wu (TC A)).sub_mem (cj_Wu A hu) hu
    have h0 : s - cj s = 0 := by
      have := (disjoint_Ws_Wu (TC A)).eq_bot ▸ (show s - cj s ∈ Ws (TC A) ⊓ Wu (TC A) from ⟨hmem1, hmem2⟩)
      exact (Submodule.mem_bot ℂ).1 this
    have hsreal : ∀ i, (((s i).re : ℝ) : ℂ) = s i := by
      intro i
      have := congrFun h0 i
      simp only [Pi.sub_apply, cj, Pi.zero_apply, sub_eq_zero] at this
      exact Complex.conj_eq_iff_re.1 this.symm
    let y : Fin n → ℝ := fun i => (s i).re
    have hy : ι y = s := by ext i; exact hsreal i
    refine Submodule.mem_sup.2 ⟨y, ?_, x - y, ?_, by abel⟩
    · show ι y ∈ Ws (TC A); rw [hy]; exact hs
    · show ι (x - y) ∈ Wu (TC A)
      have : ι (x - y) = u := by
        ext i
        have := congrFun hsu i
        have h' := hsreal i
        simp only [ι, Pi.add_apply] at this ⊢
        simp only [y, Pi.sub_apply, Complex.ofReal_sub, h']
        linear_combination -this
      rw [this]; exact hu

end Final

section Final2

variable {n : ℕ}

/-- **Hyperbolic splitting with exponential bounds.** A real hyperbolic matrix splits `ℝⁿ = P ⊕ Q` into
`A`-invariant subspaces, `exp (t A)` decays exponentially on `P` for `t ≥ 0` and `exp (-t A)` decays
exponentially on `Q` for `t ≥ 0`. -/
theorem exists_splitting (A : Matrix (Fin n) (Fin n) ℝ) (hA : TuriMath.HartmanGrobman.A.IsHyperbolic A) :
    ∃ P Q : Submodule ℝ (Fin n → ℝ), IsCompl P Q ∧ (∀ v ∈ P, A *ᵥ v ∈ P) ∧ (∀ v ∈ Q, A *ᵥ v ∈ Q) ∧
      ∃ C l : ℝ, 0 ≤ C ∧ 0 < l ∧
        (∀ v ∈ P, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ C * Real.exp (-l * t) * ‖v‖) ∧
        (∀ v ∈ Q, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((-t) • A) *ᵥ v‖ ≤ C * Real.exp (-l * t) * ‖v‖) := by
  obtain ⟨l₁, hl₁, C₁, hC₁, h₁⟩ := bdd_Ws (TC A)
  obtain ⟨l₂, hl₂, C₂, hC₂, h₂⟩ := bdd_Wu (TC A)
  refine ⟨((Ws (TC A)).restrictScalars ℝ).comap (ιL (n := n)),
    ((Wu (TC A)).restrictScalars ℝ).comap (ιL (n := n)), real_isCompl hA, ?_, ?_,
    max C₁ C₂, min l₁ l₂, le_max_of_le_left hC₁, lt_min hl₁ hl₂, ?_, ?_⟩
  · intro v hv
    show ι (A *ᵥ v) ∈ Ws (TC A)
    rw [← TC_ι]
    exact mapsTo_Ws _ hv
  · intro v hv
    show ι (A *ᵥ v) ∈ Wu (TC A)
    rw [← TC_ι]
    exact mapsTo_Wu _ hv
  · intro v hv t ht
    have hv' : ι v ∈ Ws (TC A) := hv
    rw [← ι_norm, ι_exp]
    refine (h₁ _ hv' t ht).trans ?_
    rw [ι_norm]
    have e1 : Real.exp (-l₁ * t) ≤ Real.exp (-(min l₁ l₂) * t) := by
      apply Real.exp_le_exp.2; nlinarith [min_le_left l₁ l₂]
    gcongr
    exact le_max_left _ _
  · intro v hv t ht
    have hv' : ι v ∈ Wu (TC A) := hv
    rw [← ι_norm, ι_exp]
    have : (((-t : ℝ)) : ℂ) • TC A = (t : ℂ) • (-TC A) := by
      rw [Complex.ofReal_neg, smul_neg]; exact neg_smul (t : ℂ) (TC A)
    rw [this]
    refine (h₂ _ hv' t ht).trans ?_
    rw [ι_norm]
    have e1 : Real.exp (-l₂ * t) ≤ Real.exp (-(min l₁ l₂) * t) := by
      apply Real.exp_le_exp.2; nlinarith [min_le_right l₁ l₂]
    gcongr
    exact le_max_right _ _

end Final2


section Adapted

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The adapted seminorm `p v = ∑_{k<N} ‖S^k v‖`. -/
noncomputable def adaptedSeminorm (S : V →L[ℝ] V) (N : ℕ) : Seminorm ℝ V :=
  ∑ k ∈ Finset.range N, (normSeminorm ℝ V).comp ((S ^ k : V →L[ℝ] V) : V →ₗ[ℝ] V)

theorem adaptedSeminorm_apply (S : V →L[ℝ] V) (N : ℕ) (v : V) :
    adaptedSeminorm S N v = ∑ k ∈ Finset.range N, ‖(S ^ k) v‖ := by
  induction N with
  | zero => simp [adaptedSeminorm]
  | succ N ih =>
    have : adaptedSeminorm S (N + 1) = adaptedSeminorm S N +
        (normSeminorm ℝ V).comp ((S ^ N : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
      simp [adaptedSeminorm, Finset.sum_range_succ]
    rw [this, Finset.sum_range_succ, ← ih]
    simp only [add_apply, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe]

/-- If `S^N` halves norms on a set `U`, there is a norm-equivalent seminorm in which `S` is a strict
contraction on `U`. -/
theorem exists_adapted (S : V →L[ℝ] V) (U : Set V) {N : ℕ} (hN : 0 < N)
    (h : ∀ v ∈ U, ‖(S ^ N) v‖ ≤ 1 / 2 * ‖v‖) :
    ∃ (p : Seminorm ℝ V) (K a : ℝ), 1 ≤ K ∧ 0 ≤ a ∧ a < 1 ∧ (∀ v, p v ≤ K * ‖v‖) ∧ (∀ v, ‖v‖ ≤ p v) ∧
      ∀ v ∈ U, p (S v) ≤ a * p v := by
  set K : ℝ := ∑ k ∈ Finset.range N, ‖S‖ ^ k with hK
  have hK1 : 1 ≤ K := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [hK, Finset.sum_range_succ']
    have : 0 ≤ ∑ k ∈ Finset.range m, ‖S‖ ^ (k + 1) := Finset.sum_nonneg fun k _ => by positivity
    simp only [pow_zero]
    linarith
  have hpK : ∀ v, adaptedSeminorm S N v ≤ K * ‖v‖ := by
    intro v
    rw [adaptedSeminorm_apply, hK, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    refine ((S ^ k).le_opNorm v).trans ?_
    gcongr
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' S hk0
  have hpv : ∀ v, ‖v‖ ≤ adaptedSeminorm S N v := by
    intro v
    rw [adaptedSeminorm_apply]
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : 0 ≤ ∑ k ∈ Finset.range m, ‖(S ^ (k + 1)) v‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
    simp only [pow_zero, one_apply_eq_self]
    linarith
  refine ⟨adaptedSeminorm S N, K, 1 - 1 / (2 * K), hK1, ?_, ?_, hpK, hpv, ?_⟩
  · rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · have : 0 < 1 / (2 * K) := by positivity
    linarith
  · intro v hv
    have e : adaptedSeminorm S N (S v) = adaptedSeminorm S N v - ‖v‖ + ‖(S ^ N) v‖ := by
      rw [adaptedSeminorm_apply, adaptedSeminorm_apply]
      have h1 : ∀ k, (S ^ k) (S v) = (S ^ (k + 1)) v := fun k => by
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      simp_rw [h1]
      have h2 := Finset.sum_range_succ (fun k => ‖(S ^ k) v‖) N
      have h3 := Finset.sum_range_succ' (fun k => ‖(S ^ k) v‖) N
      simp only [pow_zero, one_apply_eq_self] at h3
      linarith
    rw [e]
    have hpv' := hpv v
    have hpK' := hpK v
    have h2 := h v hv
    have hKpos : 0 < K := by linarith
    have : ‖v‖ ≥ adaptedSeminorm S N v / K := by
      rw [ge_iff_le, div_le_iff₀ hKpos]; linarith
    have h5 : adaptedSeminorm S N v / (2 * K) ≤ 1 / 2 * ‖v‖ := by
      calc adaptedSeminorm S N v / (2 * K) = (adaptedSeminorm S N v / K) / 2 := by field_simp
        _ ≤ ‖v‖ / 2 := by gcongr
        _ = _ := by ring
    calc adaptedSeminorm S N v - ‖v‖ + ‖(S ^ N) v‖ ≤ adaptedSeminorm S N v - ‖v‖ + 1 / 2 * ‖v‖ := by linarith
      _ ≤ adaptedSeminorm S N v - adaptedSeminorm S N v / (2 * K) := by linarith
      _ = _ := by field_simp

end Adapted

section FinalAdapted

variable {n : ℕ}

/-- A real matrix as a continuous linear map of `ℝⁿ`. -/
noncomputable def mvL (M : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

theorem mvL_apply (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : mvL M v = M *ᵥ v := by
  simp [mvL]

theorem mvL_pow (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (v : Fin n → ℝ) : (mvL M ^ k) v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, mvL_apply, ih, pow_succ,
      Matrix.mulVec_mulVec]

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem exp_smul_pow (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (k : ℕ) :
    (NormedSpace.exp (s • A)) ^ k = NormedSpace.exp (((k : ℝ) * s) • A) := by
  rw [← Matrix.exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]

end

/-- For `C e^{-l N} ≤ 1/2` exists. -/
theorem exists_N {C l : ℝ} (hl : 0 < l) : ∃ N : ℕ, 0 < N ∧ C * Real.exp (-l * N) ≤ 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / l)
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  have h1 : 2 * C < l * ((N + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hl).1 hN
    push_cast; nlinarith
  have h2 := Real.add_one_le_exp (l * ((N + 1 : ℕ) : ℝ))
  have h3 : Real.exp (-l * ((N + 1 : ℕ) : ℝ)) = (Real.exp (l * ((N + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h3]
  have hpos : 0 < Real.exp (l * ((N + 1 : ℕ) : ℝ)) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  nlinarith

/-- **Hyperbolic splitting with an adapted norm.** -/
theorem exists_adapted_splitting (A : Matrix (Fin n) (Fin n) ℝ) (hA : TuriMath.HartmanGrobman.A.IsHyperbolic A) :
    ∃ P Q : Submodule ℝ (Fin n → ℝ), IsCompl P Q ∧ (∀ v ∈ P, A *ᵥ v ∈ P) ∧ (∀ v ∈ Q, A *ᵥ v ∈ Q) ∧
      (∃ C l : ℝ, 0 ≤ C ∧ 0 < l ∧
        (∀ v ∈ P, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A) *ᵥ v‖ ≤ C * Real.exp (-l * t) * ‖v‖) ∧
        (∀ v ∈ Q, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((-t) • A) *ᵥ v‖ ≤ C * Real.exp (-l * t) * ‖v‖)) ∧
      ∃ (ps pu : Seminorm ℝ (Fin n → ℝ)) (K a : ℝ), 1 ≤ K ∧ 0 ≤ a ∧ a < 1 ∧
        (∀ v, ps v ≤ K * ‖v‖) ∧ (∀ v, ‖v‖ ≤ ps v) ∧ (∀ v, pu v ≤ K * ‖v‖) ∧ (∀ v, ‖v‖ ≤ pu v) ∧
        (∀ v ∈ P, ps (NormedSpace.exp A *ᵥ v) ≤ a * ps v) ∧
        (∀ v ∈ Q, pu (NormedSpace.exp (-A) *ᵥ v) ≤ a * pu v) := by
  obtain ⟨P, Q, hPQ, hP, hQ, C, l, hC, hl, hbP, hbQ⟩ := exists_splitting A hA
  refine ⟨P, Q, hPQ, hP, hQ, ⟨C, l, hC, hl, hbP, hbQ⟩, ?_⟩
  obtain ⟨N, hN, hCN⟩ := exists_N hl
  have hhalf : ∀ v : Fin n → ℝ, C * Real.exp (-l * N) * ‖v‖ ≤ 1 / 2 * ‖v‖ := fun v =>
    mul_le_mul_of_nonneg_right hCN (norm_nonneg v)
  obtain ⟨ps, K₁, a₁, hK₁, ha₁, ha₁', hps1, hps2, hps3⟩ := exists_adapted (mvL (NormedSpace.exp A)) (P : Set (Fin n → ℝ))
    hN (fun v hv => by
      rw [mvL_pow]
      have := exp_smul_pow A 1 N
      rw [one_smul] at this
      rw [this, mul_one]
      exact (hbP v hv N (Nat.cast_nonneg _)).trans (hhalf v))
  obtain ⟨pu, K₂, a₂, hK₂, ha₂, ha₂', hpu1, hpu2, hpu3⟩ := exists_adapted (mvL (NormedSpace.exp (-A))) (Q : Set (Fin n → ℝ))
    hN (fun v hv => by
      rw [mvL_pow]
      have := exp_smul_pow A (-1) N
      rw [neg_one_smul] at this
      rw [this]
      have e : ((N : ℝ) * -1) = -(N : ℝ) := by ring
      rw [e]
      exact (hbQ v hv N (Nat.cast_nonneg _)).trans (hhalf v))
  refine ⟨ps, pu, max K₁ K₂, max a₁ a₂, le_max_of_le_left hK₁, le_max_of_le_left ha₁, max_lt ha₁' ha₂',
    fun v => (hps1 v).trans (by gcongr; exact le_max_left _ _), hps2,
    fun v => (hpu1 v).trans (by gcongr; exact le_max_right _ _), hpu2, ?_, ?_⟩
  · intro v hv
    have := hps3 v hv
    rw [mvL_apply] at this
    refine this.trans ?_
    have : 0 ≤ ps v := (norm_nonneg v).trans (hps2 v)
    gcongr
    exact le_max_left _ _
  · intro v hv
    have := hpu3 v hv
    rw [mvL_apply] at this
    refine this.trans ?_
    have : 0 ≤ pu v := (norm_nonneg v).trans (hpu2 v)
    gcongr
    exact le_max_right _ _

end FinalAdapted

end TuriMath.HartmanGrobman.Splitting
