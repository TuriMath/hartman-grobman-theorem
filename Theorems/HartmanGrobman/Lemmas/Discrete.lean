import Mathlib

/-!
# Lemma 3: discrete Hartman–Grobman (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#6`.  The setting is a product `E₁ × E₂` (sup norm)
carrying a hyperbolic linear map `L = A × B` (`A` a contraction on the stable factor `E₁`, `B` expanding on
the unstable factor `E₂`, i.e. `‖B⁻¹‖ ≤ a < 1`) and a perturbation `F = L + ψ` with `ψ` bounded and `ε`-Lipschitz,
`ε` small.  We show there is a unique conjugacy `H = id + (bounded)` with `H ∘ F = L ∘ H`, and `H` is a homeomorphism.
-/

open scoped NNReal

set_option linter.unusedSectionVars false

namespace TuriMath.HartmanGrobman.Discrete

section IdAdd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `id + φ` with `φ` a `K`-Lipschitz map, `K < 1`, is a homeomorphism of a Banach space. -/
theorem exists_homeo_id_add (φ : E → E) {K : ℝ≥0} (hK : K < 1) (hφ : LipschitzWith K φ) :
    ∃ G : E ≃ₜ E, ∀ x, G x = x + φ x := by
  have key : ∀ x x', (1 - (K : ℝ)) * dist x x' ≤ dist (x + φ x) (x' + φ x') := by
    intro x x'
    have h1 : dist x x' ≤ dist (x + φ x) (x' + φ x') + dist (φ x) (φ x') := by
      calc dist x x' = dist (x + φ x - φ x) (x' + φ x' - φ x') := by simp
        _ ≤ _ := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
          have : x + φ x - φ x - (x' + φ x' - φ x') = (x + φ x - (x' + φ x')) - (φ x - φ x') := by abel
          rw [this]; exact norm_sub_le _ _
    have h2 := hφ.dist_le_mul x x'
    nlinarith
  have hK' : (0 : ℝ) < 1 - K := by
    have : (K : ℝ) < 1 := by exact_mod_cast hK
    linarith
  have surj : Function.Surjective (fun x => x + φ x) := by
    intro y
    have hc : ContractingWith K (fun x => y - φ x) := by
      refine ⟨hK, ?_⟩
      refine LipschitzWith.of_dist_le_mul fun x x' => ?_
      simp only [dist_eq_norm]
      have : y - φ x - (y - φ x') = -(φ x - φ x') := by abel
      rw [this, norm_neg, ← dist_eq_norm, ← dist_eq_norm]
      exact hφ.dist_le_mul x x'
    refine ⟨ContractingWith.fixedPoint _ hc, ?_⟩
    have := ContractingWith.fixedPoint_isFixedPt (hf := hc)
    simp only [Function.IsFixedPt] at this
    set x := ContractingWith.fixedPoint _ hc
    show x + φ x = y
    have h := this
    nth_rewrite 1 [← h]; abel
  have inj : Function.Injective (fun x => x + φ x) := by
    intro x x' h
    have := key x x'
    simp only at h
    rw [h, dist_self] at this
    have : dist x x' ≤ 0 := by nlinarith [dist_nonneg (x := x) (y := x')]
    exact dist_le_zero.mp this
  let e := Equiv.ofBijective _ ⟨inj, surj⟩
  have hcont : Continuous (fun x : E => x + φ x) := continuous_id.add hφ.continuous
  have hsymm : Continuous e.symm := by
    have : LipschitzWith (1 - K)⁻¹ e.symm := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      obtain ⟨x', rfl⟩ := e.surjective y'
      simp only [Equiv.symm_apply_apply]
      have := key x x'
      have e1 : (e x) = x + φ x := rfl
      have e2 : (e x') = x' + φ x' := rfl
      rw [e1, e2]
      have hK1 : ((1 - K)⁻¹ : ℝ≥0) = ((1 - (K : ℝ))⁻¹ : ℝ) := by
        rw [NNReal.coe_inv, NNReal.coe_sub hK.le]; simp
      rw [hK1, inv_mul_eq_div, le_div_iff₀ hK']
      linarith
    exact this.continuous
  exact ⟨⟨e, hcont, hsymm⟩, fun x => rfl⟩

end IdAdd


section Product

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The a-priori estimate behind every uniqueness statement: if `k ∘ Φ = (A × B) ∘ k + Δ` with `k` bounded by `M`
and `Δ` bounded by `d`, then `k` is bounded by `a M + d`. -/
theorem bound_step (A : E₁ →L[ℝ] E₁) (B Bi : E₂ →L[ℝ] E₂) {a : ℝ≥0} (ha : a < 1)
    (hA : ‖A‖ ≤ a) (hBi : ‖Bi‖ ≤ a) (hBB : ∀ v, Bi (B v) = v)
    (Φ : E₁ × E₂ → E₁ × E₂) (hΦ : Function.Surjective Φ) (k Δ : E₁ × E₂ → E₁ × E₂) {M d : ℝ}
    (hk : ∀ z, k (Φ z) = ((A (k z).1, B (k z).2) + Δ z))
    (hM : ∀ z, ‖k z‖ ≤ M) (hΔ : ∀ z, ‖Δ z‖ ≤ d) : ∀ z, ‖k z‖ ≤ a * M + d := by
  intro z
  have hd : 0 ≤ d := (norm_nonneg _).trans (hΔ z)
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.le
  have ha0 : (0 : ℝ) ≤ a := a.2
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · obtain ⟨y, rfl⟩ := hΦ z
    have h := congrArg Prod.fst (hk y)
    simp only [Prod.fst_add] at h
    rw [h]
    calc ‖A (k y).1 + (Δ y).1‖ ≤ ‖A (k y).1‖ + ‖(Δ y).1‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖(k y).1‖ + ‖Δ y‖ := add_le_add (A.le_opNorm _) (norm_fst_le _)
      _ ≤ a * M + d := by
        gcongr
        exact (norm_fst_le _).trans (hM y)
        exact hΔ y
  · have h := congrArg Prod.snd (hk z)
    simp only [Prod.snd_add] at h
    have : (k z).2 = Bi ((k (Φ z)).2 - (Δ z).2) := by
      rw [h]; simp [hBB]
    rw [this]
    calc ‖Bi ((k (Φ z)).2 - (Δ z).2)‖ ≤ ‖Bi‖ * ‖(k (Φ z)).2 - (Δ z).2‖ := Bi.le_opNorm _
      _ ≤ a * (M + d) := by
        have h3 : ‖(k (Φ z)).2 - (Δ z).2‖ ≤ M + d := by
          calc ‖(k (Φ z)).2 - (Δ z).2‖ ≤ ‖(k (Φ z)).2‖ + ‖(Δ z).2‖ := norm_sub_le _ _
            _ ≤ M + d := add_le_add ((norm_snd_le _).trans (hM _)) ((norm_snd_le _).trans (hΔ z))
        exact (mul_le_mul hBi h3 (norm_nonneg _) ha0)
      _ ≤ a * M + d := by nlinarith

/-- A bounded `k` with `‖k‖ ≤ q M` whenever `‖k‖ ≤ M` (`q < 1`) vanishes. -/
theorem eq_zero_of_contract {V : Type*} [NormedAddCommGroup V] (k : V → V) {q : ℝ} (hq : q < 1)
    (hq0 : 0 ≤ q)
    (hbd : ∃ M, ∀ z, ‖k z‖ ≤ M)
    (hstep : ∀ M, (∀ z, ‖k z‖ ≤ M) → ∀ z, ‖k z‖ ≤ q * M) : ∀ z, k z = 0 := by
  obtain ⟨M, hM⟩ := hbd
  have hit : ∀ n : ℕ, ∀ z, ‖k z‖ ≤ q ^ n * M := by
    intro n
    induction n with
    | zero => simpa using hM
    | succ n ih =>
      intro z
      have := hstep _ ih z
      calc ‖k z‖ ≤ q * (q ^ n * M) := this
        _ = q ^ (n + 1) * M := by ring
  intro z
  by_contra hz
  have hpos : 0 < ‖k z‖ := norm_pos_iff.mpr hz
  have hlim : Filter.Tendsto (fun n : ℕ => q ^ n * M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const M
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  exact absurd (hit n z) (not_le.mpr hn)


variable [CompleteSpace E₁] [CompleteSpace E₂]

open BoundedContinuousFunction in
/-- Generic contraction on bounded continuous maps `E₁ × E₂ → E₁ × E₂` (sup norm).  The operator
`k ↦ (A ∘ k₁ ∘ g₁ + N(k)₁, Bi ∘ k₂ ∘ g₂ + N(k)₂)` with `‖A‖, ‖Bi‖ ≤ a` and `N` `ε`-Lipschitz, `a + ε < 1`,
has a fixed point. -/
theorem exists_fixed_pair (A : E₁ →L[ℝ] E₁) (Bi : E₂ →L[ℝ] E₂) {a ε : ℝ≥0} (hq : a + ε < 1)
    (hA : ‖A‖ ≤ a) (hBi : ‖Bi‖ ≤ a)
    (g₁ g₂ : E₁ × E₂ → E₁ × E₂) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (N : (E₁ × E₂ →ᵇ E₁ × E₂) → (E₁ × E₂ →ᵇ E₁ × E₂))
    (hN : ∀ k k' z, ‖N k z - N k' z‖ ≤ ε * ‖k - k'‖) :
    ∃ k : E₁ × E₂ →ᵇ E₁ × E₂, ∀ z,
      k z = (A (k (g₁ z)).1 + (N k z).1, Bi (k (g₂ z)).2 + (N k z).2) := by
  let f : (E₁ × E₂ →ᵇ E₁ × E₂) → E₁ × E₂ → E₁ × E₂ := fun k z =>
    (A (k (g₁ z)).1 + (N k z).1, Bi (k (g₂ z)).2 + (N k z).2)
  have hf : ∀ k, Continuous (f k) := by
    intro k
    refine Continuous.prodMk ?_ ?_
    · exact (A.continuous.comp (continuous_fst.comp (k.continuous.comp hg₁))).add
        (continuous_fst.comp (N k).continuous)
    · exact (Bi.continuous.comp (continuous_snd.comp (k.continuous.comp hg₂))).add
        (continuous_snd.comp (N k).continuous)
  have hfb : ∀ k z, ‖f k z‖ ≤ (‖A‖ * ‖k‖ + ‖N k‖) + (‖Bi‖ * ‖k‖ + ‖N k‖) := by
    intro k z
    rw [Prod.norm_def]
    have h1 : ‖(f k z).1‖ ≤ ‖A‖ * ‖k‖ + ‖N k‖ := by
      calc ‖(f k z).1‖ ≤ ‖A (k (g₁ z)).1‖ + ‖(N k z).1‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((norm_fst_le _).trans (k.norm_coe_le_norm _)) (norm_nonneg _)))
            ((norm_fst_le _).trans ((N k).norm_coe_le_norm _))
    have h2 : ‖(f k z).2‖ ≤ ‖Bi‖ * ‖k‖ + ‖N k‖ := by
      calc ‖(f k z).2‖ ≤ ‖Bi (k (g₂ z)).2‖ + ‖(N k z).2‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ((Bi.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((norm_snd_le _).trans (k.norm_coe_le_norm _)) (norm_nonneg _)))
            ((norm_snd_le _).trans ((N k).norm_coe_le_norm _))
    have n1 : 0 ≤ ‖A‖ * ‖k‖ + ‖N k‖ := by positivity
    have n2 : 0 ≤ ‖Bi‖ * ‖k‖ + ‖N k‖ := by positivity
    exact max_le (by linarith) (by linarith)
  let T : (E₁ × E₂ →ᵇ E₁ × E₂) → (E₁ × E₂ →ᵇ E₁ × E₂) := fun k =>
    BoundedContinuousFunction.ofNormedAddCommGroup (f k) (hf k) _ (hfb k)
  have hT : ∀ k z, T k z = f k z := fun k z => rfl
  have hc : ContractingWith (a + ε) T := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun k k' => ?_⟩
    have hq0 : (0 : ℝ) ≤ ((a + ε : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro z
    rw [hT, hT, dist_eq_norm, dist_eq_norm, Prod.norm_def]
    have hkk : ∀ w, ‖k w - k' w‖ ≤ ‖k - k'‖ := fun w => by
      have := (k - k').norm_coe_le_norm w
      simpa using this
    have hNN := hN k k' z
    have hε : ‖(N k z - N k' z).1‖ ≤ ε * ‖k - k'‖ := (norm_fst_le _).trans hNN
    have hε2 : ‖(N k z - N k' z).2‖ ≤ ε * ‖k - k'‖ := (norm_snd_le _).trans hNN
    refine max_le ?_ ?_
    · have : (f k z - f k' z).1 = A ((k (g₁ z)).1 - (k' (g₁ z)).1) + (N k z - N k' z).1 := by
        simp only [f, Prod.fst_sub, map_sub, Prod.fst_sub]; abel
      rw [this]
      calc _ ≤ ‖A ((k (g₁ z)).1 - (k' (g₁ z)).1)‖ + ‖(N k z - N k' z).1‖ := norm_add_le _ _
        _ ≤ a * ‖k - k'‖ + ε * ‖k - k'‖ := by
          refine add_le_add ?_ hε
          calc _ ≤ ‖A‖ * ‖(k (g₁ z)).1 - (k' (g₁ z)).1‖ := A.le_opNorm _
            _ ≤ a * ‖k - k'‖ := by
              refine mul_le_mul hA ?_ (norm_nonneg _) a.2
              have := norm_fst_le (k (g₁ z) - k' (g₁ z))
              simp only [Prod.fst_sub] at this
              exact this.trans (hkk _)
        _ = _ := by push_cast; ring
    · have : (f k z - f k' z).2 = Bi ((k (g₂ z)).2 - (k' (g₂ z)).2) + (N k z - N k' z).2 := by
        simp only [f, Prod.snd_sub, map_sub]; abel
      rw [this]
      calc _ ≤ ‖Bi ((k (g₂ z)).2 - (k' (g₂ z)).2)‖ + ‖(N k z - N k' z).2‖ := norm_add_le _ _
        _ ≤ a * ‖k - k'‖ + ε * ‖k - k'‖ := by
          refine add_le_add ?_ hε2
          calc _ ≤ ‖Bi‖ * ‖(k (g₂ z)).2 - (k' (g₂ z)).2‖ := Bi.le_opNorm _
            _ ≤ a * ‖k - k'‖ := by
              refine mul_le_mul hBi ?_ (norm_nonneg _) a.2
              have := norm_snd_le (k (g₂ z) - k' (g₂ z))
              simp only [Prod.snd_sub] at this
              exact this.trans (hkk _)
        _ = _ := by push_cast; ring
  refine ⟨ContractingWith.fixedPoint _ hc, fun z => ?_⟩
  have h := ContractingWith.fixedPoint_isFixedPt (hf := hc)
  have := congrArg (fun k : E₁ × E₂ →ᵇ E₁ × E₂ => k z) h.symm
  simpa [hT, f] using this

end Product


section Main

/-- Hyperbolic splitting data on `E₁ × E₂`: `A` contracts `E₁` (`‖A‖ ≤ a < 1`), `B` is invertible on `E₂` with
`‖B⁻¹‖ ≤ a`, and `‖A⁻¹‖, ‖B‖ ≤ c` give a bound for `L⁻¹`. -/
structure Data (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] where
  A : E₁ →L[ℝ] E₁
  Ai : E₁ →L[ℝ] E₁
  B : E₂ →L[ℝ] E₂
  Bi : E₂ →L[ℝ] E₂
  a : ℝ≥0
  c : ℝ≥0
  a_lt : a < 1
  a_le_c : a ≤ c
  hA : ‖A‖ ≤ a
  hBi : ‖Bi‖ ≤ a
  hAi : ‖Ai‖ ≤ c
  hB : ‖B‖ ≤ c
  A_Ai : ∀ v, A (Ai v) = v
  Ai_A : ∀ v, Ai (A v) = v
  B_Bi : ∀ v, B (Bi v) = v
  Bi_B : ∀ v, Bi (B v) = v

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [CompleteSpace E₁] [CompleteSpace E₂]

namespace Data

variable (D : Data E₁ E₂)

/-- The hyperbolic linear map `L = A × B`. -/
def L (z : E₁ × E₂) : E₁ × E₂ := (D.A z.1, D.B z.2)

/-- Its inverse `L⁻¹ = A⁻¹ × B⁻¹`. -/
def Linv (z : E₁ × E₂) : E₁ × E₂ := (D.Ai z.1, D.Bi z.2)

theorem L_add (x y : E₁ × E₂) : D.L (x + y) = D.L x + D.L y := by
  simp [L]

theorem L_Linv (z : E₁ × E₂) : D.L (D.Linv z) = z := by
  simp [L, Linv, D.A_Ai, D.B_Bi]

theorem Linv_L (z : E₁ × E₂) : D.Linv (D.L z) = z := by
  simp [L, Linv, D.Ai_A, D.Bi_B]

theorem continuous_L : Continuous D.L :=
  (D.A.continuous.comp continuous_fst).prodMk (D.B.continuous.comp continuous_snd)

theorem continuous_Linv : Continuous D.Linv :=
  (D.Ai.continuous.comp continuous_fst).prodMk (D.Bi.continuous.comp continuous_snd)

theorem Linv_sub (x y : E₁ × E₂) : D.Linv (x - y) = D.Linv x - D.Linv y := by
  simp [Linv]

theorem norm_Linv_le (z : E₁ × E₂) : ‖D.Linv z‖ ≤ D.c * ‖z‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  have h1 : ‖D.Ai z.1‖ ≤ D.c * max ‖z.1‖ ‖z.2‖ :=
    (D.Ai.le_opNorm _).trans (mul_le_mul D.hAi (le_max_left _ _) (norm_nonneg _) D.c.2)
  have h2 : ‖D.Bi z.2‖ ≤ D.c * max ‖z.1‖ ‖z.2‖ :=
    (D.Bi.le_opNorm _).trans (mul_le_mul (D.hBi.trans (by exact_mod_cast D.a_le_c))
      (le_max_right _ _) (norm_nonneg _) D.c.2)
  exact max_le h1 h2

/-- `F = L + ψ` is a homeomorphism when `ψ` is `ε`-Lipschitz with `c ε < 1`. -/
theorem exists_F_homeo (ψ : E₁ × E₂ → E₁ × E₂) {ε : ℝ≥0} (hεc : D.c * ε < 1)
    (hψ : LipschitzWith ε ψ) :
    ∃ Fh : E₁ × E₂ ≃ₜ E₁ × E₂, ∀ z, Fh z = D.L z + ψ z := by
  have hφ : LipschitzWith (D.c * ε) (fun x => D.Linv (ψ x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    show dist (D.Linv (ψ x)) (D.Linv (ψ y)) ≤ _
    rw [dist_eq_norm, ← D.Linv_sub]
    calc ‖D.Linv (ψ x - ψ y)‖ ≤ D.c * ‖ψ x - ψ y‖ := D.norm_Linv_le _
      _ ≤ D.c * (ε * dist x y) := by
          gcongr
          rw [← dist_eq_norm]; exact hψ.dist_le_mul x y
      _ = _ := by push_cast; ring
  obtain ⟨G, hG⟩ := exists_homeo_id_add _ hεc hφ
  let Lh : E₁ × E₂ ≃ₜ E₁ × E₂ :=
    ⟨⟨D.L, D.Linv, D.Linv_L, D.L_Linv⟩, D.continuous_L, D.continuous_Linv⟩
  refine ⟨G.trans Lh, fun z => ?_⟩
  show D.L (G z) = _
  rw [hG, D.L_add, D.L_Linv]

open BoundedContinuousFunction in
/-- Existence of the bounded correction `h` with `h ∘ F + ψ = L ∘ h`, i.e. `H = id + h` satisfies `H ∘ F = L ∘ H`. -/
theorem exists_h (ψ : E₁ × E₂ → E₁ × E₂) (hψc : Continuous ψ) {M : ℝ} (hM : ∀ z, ‖ψ z‖ ≤ M)
    (Fh : E₁ × E₂ ≃ₜ E₁ × E₂) :
    ∃ h : E₁ × E₂ →ᵇ E₁ × E₂, ∀ z, h (Fh z) + ψ z = D.L (h z) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let n : E₁ × E₂ → E₁ × E₂ := fun z => (-(ψ (Fh.symm z)).1, D.Bi (ψ z).2)
  have hnc : Continuous n :=
    (continuous_fst.comp (hψc.comp Fh.symm.continuous)).neg.prodMk
      (D.Bi.continuous.comp (continuous_snd.comp hψc))
  have hnb : ∀ z, ‖n z‖ ≤ M + D.a * M := by
    intro z
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [n, norm_neg]
      exact ((norm_fst_le _).trans (hM _)).trans (by nlinarith [D.a.2])
    · simp only [n]
      refine (D.Bi.le_opNorm _).trans ?_
      have := mul_le_mul D.hBi ((norm_snd_le _).trans (hM z)) (norm_nonneg _) D.a.2
      linarith
  obtain ⟨k, hk⟩ := exists_fixed_pair (ε := 0) D.A D.Bi (by simpa using D.a_lt) D.hA D.hBi
    Fh.symm Fh Fh.symm.continuous Fh.continuous
    (fun _ => BoundedContinuousFunction.ofNormedAddCommGroup n hnc _ hnb)
    (fun k k' z => by simp)
  refine ⟨k, fun z => ?_⟩
  have h1 := hk (Fh z)
  have h2 := hk z
  have hnz : ∀ w, (BoundedContinuousFunction.ofNormedAddCommGroup n hnc _ hnb) w = n w :=
    fun _ => rfl
  simp only [hnz, Homeomorph.symm_apply_apply, n] at h1 h2
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst h1
    simp only at this
    simp only [Prod.fst_add]
    change (k (Fh z)).1 + (ψ z).1 = D.A (k z).1
    rw [this]; abel
  · have := congrArg Prod.snd h2
    simp only at this
    simp only [Prod.snd_add]
    change (k (Fh z)).2 + (ψ z).2 = D.B (k z).2
    rw [this, map_add, D.B_Bi, D.B_Bi]

open BoundedContinuousFunction in
/-- Existence of the bounded correction `k` with `k ∘ L = L ∘ k + ψ ∘ (id + k)`, i.e. `K = id + k` satisfies
`K ∘ L = F ∘ K`. -/
theorem exists_k (ψ : E₁ × E₂ → E₁ × E₂) {ε : ℝ≥0} (hψ : LipschitzWith ε ψ) {M : ℝ}
    (hM : ∀ z, ‖ψ z‖ ≤ M) (hε : ε + D.a < 1) :
    ∃ k : E₁ × E₂ →ᵇ E₁ × E₂, ∀ z, k (D.L z) = D.L (k z) + ψ (z + k z) := by
  have hψc : Continuous ψ := hψ.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have ha1 : (D.a : ℝ) ≤ 1 := by exact_mod_cast D.a_lt.le
  let n : (E₁ × E₂ →ᵇ E₁ × E₂) → E₁ × E₂ → E₁ × E₂ := fun k z =>
    ((ψ (D.Linv z + k (D.Linv z))).1, -(D.Bi (ψ (z + k z)).2))
  have hnc : ∀ k, Continuous (n k) := by
    intro k
    refine Continuous.prodMk ?_ ?_
    · exact continuous_fst.comp (hψc.comp (D.continuous_Linv.add (k.continuous.comp D.continuous_Linv)))
    · exact (D.Bi.continuous.comp (continuous_snd.comp (hψc.comp
        (continuous_id.add k.continuous)))).neg
  have hnb : ∀ k z, ‖n k z‖ ≤ M + D.a * M := by
    intro k z
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact ((norm_fst_le _).trans (hM _)).trans (by nlinarith [D.a.2])
    · show ‖-(D.Bi (ψ (z + k z)).2)‖ ≤ _
      rw [norm_neg]
      refine (D.Bi.le_opNorm _).trans ?_
      have := mul_le_mul D.hBi ((norm_snd_le (ψ (z + k z))).trans (hM _)) (norm_nonneg _) D.a.2
      linarith
  let N : (E₁ × E₂ →ᵇ E₁ × E₂) → (E₁ × E₂ →ᵇ E₁ × E₂) := fun k =>
    BoundedContinuousFunction.ofNormedAddCommGroup (n k) (hnc k) _ (hnb k)
  have hNz : ∀ k z, N k z = n k z := fun _ _ => rfl
  obtain ⟨k, hk⟩ := exists_fixed_pair (ε := ε) D.A D.Bi (by rw [add_comm]; exact hε) D.hA D.hBi
    D.Linv D.L D.continuous_Linv D.continuous_L N (by
      intro k k' z
      rw [hNz, hNz, Prod.norm_def]
      have hkk : ∀ w, ‖k w - k' w‖ ≤ ‖k - k'‖ := fun w => by
        have := (k - k').norm_coe_le_norm w
        simpa using this
      have hl : ∀ w, ‖ψ (w + k w) - ψ (w + k' w)‖ ≤ ε * ‖k - k'‖ := by
        intro w
        rw [← dist_eq_norm]
        calc dist (ψ (w + k w)) (ψ (w + k' w)) ≤ ε * dist (w + k w) (w + k' w) := hψ.dist_le_mul _ _
          _ = ε * ‖k w - k' w‖ := by rw [dist_eq_norm]; congr 1; congr 1; abel
          _ ≤ ε * ‖k - k'‖ := by gcongr; exact hkk w
      refine max_le ?_ ?_
      · have := norm_fst_le (ψ (D.Linv z + k (D.Linv z)) - ψ (D.Linv z + k' (D.Linv z)))
        rw [Prod.fst_sub] at this
        exact this.trans (hl _)
      · have := norm_snd_le (ψ (z + k z) - ψ (z + k' z))
        rw [Prod.snd_sub] at this
        have e : -(D.Bi (ψ (z + k z)).2) - -(D.Bi (ψ (z + k' z)).2)
            = -(D.Bi ((ψ (z + k z)).2 - (ψ (z + k' z)).2)) := by rw [map_sub]; abel
        show ‖-(D.Bi (ψ (z + k z)).2) - -(D.Bi (ψ (z + k' z)).2)‖ ≤ _
        rw [e, norm_neg]
        refine (D.Bi.le_opNorm _).trans ?_
        calc _ ≤ D.a * (ε * ‖k - k'‖) :=
              mul_le_mul D.hBi (this.trans (hl z)) (norm_nonneg _) D.a.2
          _ ≤ 1 * (ε * ‖k - k'‖) := by gcongr
          _ = _ := one_mul _)
  refine ⟨k, fun z => ?_⟩
  have h1 := hk (D.L z)
  have h2 := hk z
  simp only [hNz, D.Linv_L, n] at h1 h2
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst h1
    simp only at this
    change (k (D.L z)).1 = D.A (k z).1 + (ψ (z + k z)).1
    exact this
  · have := congrArg Prod.snd h2
    simp only at this
    change (k (D.L z)).2 = D.B (k z).2 + (ψ (z + k z)).2
    have h3 : D.B (k z).2 = (k (D.L z)).2 - (ψ (z + k z)).2 := by
      rw [this, map_add, map_neg, D.B_Bi, D.B_Bi]; abel
    rw [h3]; abel

theorem L_sub (x y : E₁ × E₂) : D.L (x - y) = D.L x - D.L y := by
  simp [L]

/-- Bounded `m` with `m ∘ Φ = L ∘ m` (`Φ` onto) vanishes. -/
theorem zero_of_conj (Φ : E₁ × E₂ → E₁ × E₂) (hΦ : Function.Surjective Φ) (m : E₁ × E₂ → E₁ × E₂)
    (hbd : ∃ M, ∀ z, ‖m z‖ ≤ M) (hm : ∀ z, m (Φ z) = D.L (m z)) : ∀ z, m z = 0 := by
  refine eq_zero_of_contract m (q := D.a) (by exact_mod_cast D.a_lt) D.a.2 hbd ?_
  intro M hM
  have := bound_step D.A D.B D.Bi D.a_lt D.hA D.hBi D.Bi_B Φ hΦ m (fun _ => 0) (M := M) (d := 0)
    (fun z => by rw [hm z]; exact (add_zero _).symm) hM (fun z => by simp)
  simpa using this

/-- Bounded `m` with `m ∘ Φ = L ∘ m + ψ ∘ (id + m) - ψ` (`Φ` onto, `ψ` `ε`-Lipschitz, `ε + a < 1`) vanishes. -/
theorem zero_of_commute (ψ : E₁ × E₂ → E₁ × E₂) {ε : ℝ≥0} (hψ : LipschitzWith ε ψ) (hε : ε + D.a < 1)
    (Φ : E₁ × E₂ → E₁ × E₂) (hΦ : Function.Surjective Φ) (m : E₁ × E₂ → E₁ × E₂)
    (hbd : ∃ M, ∀ z, ‖m z‖ ≤ M)
    (hm : ∀ z, m (Φ z) = D.L (m z) + (ψ (z + m z) - ψ z)) : ∀ z, m z = 0 := by
  refine eq_zero_of_contract m (q := ε + D.a) (by exact_mod_cast hε) (by positivity) hbd ?_
  intro M hM z
  have hΔ : ∀ w, ‖ψ (w + m w) - ψ w‖ ≤ ε * M := by
    intro w
    rw [← dist_eq_norm]
    calc dist (ψ (w + m w)) (ψ w) ≤ ε * dist (w + m w) w := hψ.dist_le_mul _ _
      _ = ε * ‖m w‖ := by rw [dist_eq_norm]; congr 2; abel
      _ ≤ ε * M := by gcongr; exact hM w
  have := bound_step D.A D.B D.Bi D.a_lt D.hA D.hBi D.Bi_B Φ hΦ m (fun w => ψ (w + m w) - ψ w)
    (M := M) (d := ε * M) (fun z => hm z) hM hΔ z
  calc ‖m z‖ ≤ D.a * M + ε * M := this
    _ = _ := by ring

/-- **Discrete Hartman–Grobman.** `F = L + ψ` with `ψ` bounded and `ε`-Lipschitz (`ε + a < 1`, `c ε < 1`) is
conjugate to `L` by a homeomorphism `H` of `E₁ × E₂` at bounded distance from the identity, and `H` is the only
map at bounded distance from the identity conjugating `F` to `L`. -/
theorem discrete_hartman_grobman (ψ : E₁ × E₂ → E₁ × E₂) {ε : ℝ≥0} (hψ : LipschitzWith ε ψ)
    (hb : ∃ M, ∀ z, ‖ψ z‖ ≤ M) (hε : ε + D.a < 1) (hεc : D.c * ε < 1) :
    ∃ H : E₁ × E₂ ≃ₜ E₁ × E₂, (∃ M, ∀ z, ‖H z - z‖ ≤ M) ∧
      (∀ z, H (D.L z + ψ z) = D.L (H z)) ∧
      ∀ G : E₁ × E₂ → E₁ × E₂, (∃ M, ∀ z, ‖G z - z‖ ≤ M) →
        (∀ z, G (D.L z + ψ z) = D.L (G z)) → ∀ z, G z = H z := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨Fh, hF⟩ := D.exists_F_homeo ψ hεc hψ
  obtain ⟨h, hh⟩ := D.exists_h ψ hψ.continuous hM Fh
  obtain ⟨k, hk⟩ := D.exists_k ψ hψ hM hε
  obtain ⟨Hf, hHf⟩ : ∃ Hf : E₁ × E₂ → E₁ × E₂, ∀ z, Hf z = z + h z := ⟨_, fun _ => rfl⟩
  obtain ⟨Kf, hKf⟩ : ∃ Kf : E₁ × E₂ → E₁ × E₂, ∀ z, Kf z = z + k z := ⟨_, fun _ => rfl⟩
  have hHFe : ∀ z, Hf (D.L z + ψ z) = D.L (Hf z) := by
    intro z
    have := hh z
    rw [hF] at this
    rw [hHf, hHf, D.L_add, ← this]; abel
  have hKLe : ∀ z, Kf (D.L z) = D.L (Kf z) + ψ (Kf z) := by
    intro z
    rw [hKf, hKf, hk, D.L_add]; abel
  have hbH : ∀ z, ‖Hf z - z‖ ≤ ‖h‖ := fun z => by
    rw [hHf]; simpa using h.norm_coe_le_norm z
  have hbK : ∀ z, ‖Kf z - z‖ ≤ ‖k‖ := fun z => by
    rw [hKf]; simpa using k.norm_coe_le_norm z
  -- `K ∘ H = id`
  have hKH : ∀ z, Kf (Hf z) = z := by
    have := D.zero_of_commute ψ hψ hε Fh Fh.surjective (fun z => Kf (Hf z) - z)
      ⟨‖h‖ + ‖k‖, fun z => by
        have e : Kf (Hf z) - z = (Kf (Hf z) - Hf z) + (Hf z - z) := by abel
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add (hbK _) (hbH z)) |>.trans (by linarith)⟩
      (fun z => by
        have e1 : Kf (Hf (Fh z)) = D.L (Kf (Hf z)) + ψ (Kf (Hf z)) := by
          rw [hF, hHFe, hKLe]
        have e3 : z + (Kf (Hf z) - z) = Kf (Hf z) := by abel
        rw [e1, hF, D.L_sub, e3]
        abel)
    intro z
    have := this z
    simpa [sub_eq_zero] using this
  -- `H ∘ K = id`
  have hHK : ∀ z, Hf (Kf z) = z := by
    have := D.zero_of_conj D.L (fun z => ⟨D.Linv z, D.L_Linv z⟩) (fun z => Hf (Kf z) - z)
      ⟨‖h‖ + ‖k‖, fun z => by
        have e : Hf (Kf z) - z = (Hf (Kf z) - Kf z) + (Kf z - z) := by abel
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add (hbH _) (hbK z)) |>.trans (by linarith)⟩
      (fun z => by
        rw [D.L_sub, hKLe, hHFe])
    intro z
    have := this z
    simpa [sub_eq_zero] using this
  refine ⟨⟨⟨Hf, Kf, hKH, hHK⟩, ?_, ?_⟩, ⟨‖h‖, hbH⟩, hHFe, ?_⟩
  · have : Hf = fun z => z + h z := funext hHf
    show Continuous Hf
    rw [this]; exact continuous_id.add h.continuous
  · have : Kf = fun z => z + k z := funext hKf
    show Continuous Kf
    rw [this]; exact continuous_id.add k.continuous
  · intro G ⟨MG, hMG⟩ hG
    have := D.zero_of_conj Fh Fh.surjective (fun z => G z - Hf z)
      ⟨MG + ‖h‖, fun z => by
        have e : G z - Hf z = (G z - z) - (Hf z - z) := by abel
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add (hMG z) (hbH z))⟩
      (fun z => by
        rw [hF, hG, hHFe, D.L_sub])
    intro z
    have := this z
    simpa [sub_eq_zero] using this

end Data

end Main

end TuriMath.HartmanGrobman.Discrete
