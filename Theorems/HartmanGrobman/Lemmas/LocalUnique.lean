import Mathlib

/-!
# Lemma 4a: uniqueness of local solutions on a closed interval between `0` and `t` (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#7`.
-/

open scoped NNReal
open Set

namespace TuriMath.HartmanGrobman.LocalUnique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two solutions on `uIcc 0 t` of a Lipschitz autonomous ODE with the same value at `0` agree at `t`. -/
theorem eq_at {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V) {f g : ℝ → E} (t : ℝ)
    (hf : ∀ s ∈ uIcc 0 t, HasDerivWithinAt f (V (f s)) (uIcc 0 t) s)
    (hg : ∀ s ∈ uIcc 0 t, HasDerivWithinAt g (V (g s)) (uIcc 0 t) s) (h0 : f 0 = g 0) : f t = g t := by
  have hfc : ContinuousOn f (uIcc 0 t) := fun s hs => (hf s hs).continuousWithinAt
  have hgc : ContinuousOn g (uIcc 0 t) := fun s hs => (hg s hs).continuousWithinAt
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hf hg hfc hgc
    have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => univ) (K := K)
      (a := 0) (b := t) (f := f) (g := g) (fun _ _ => hV.lipschitzOnWith) hfc
      (fun s hs => (hf s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
      (fun _ _ => trivial) hgc
      (fun s hs => (hg s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
      (fun _ _ => trivial) h0
    exact this ⟨ht, le_rfl⟩
  · rw [uIcc_of_ge ht] at hf hg hfc hgc
    have := ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => univ) (K := K)
      (a := t) (b := 0) (f := f) (g := g) (fun _ _ => hV.lipschitzOnWith) hfc
      (fun s hs => (hf s ⟨hs.1.le, hs.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsLE hs.1) (Icc_subset_Icc_right hs.2)))
      (fun _ _ => trivial) hgc
      (fun s hs => (hg s ⟨hs.1.le, hs.2⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsLE hs.1) (Icc_subset_Icc_right hs.2)))
      (fun _ _ => trivial) h0
    exact this ⟨le_rfl, ht⟩

end TuriMath.HartmanGrobman.LocalUnique
