import Theorems.HartmanGrobman.A
import Theorems.HartmanGrobman.Lemmas.Transfer

/-!
# Hartman–Grobman theorem: proof (Euler)

Assembles the lemmas (`TuriMath/hartman-grobman-theorem#4`–`#7`):

1. `Lemmas/Splitting.lean`: a real hyperbolic matrix splits `ℝⁿ = P ⊕ Q` into invariant subspaces, with seminorms
   adapted to `exp A` (contracting on `P`) and `exp (-A)` (contracting on `Q`).
2. `Lemmas/Wrap.lean`, `Lemmas/Transfer.lean`: transport to the product Banach space `P × Q` with those norms.
3. `Lemmas/Cutoff.lean`: cut off the nonlinear part to a bounded, globally small-Lipschitz map.
4. `Lemmas/Flow.lean`: its flow is global, and the time-one map is a small bounded Lipschitz perturbation of `exp A`.
5. `Lemmas/Discrete.lean`: the discrete Hartman–Grobman conjugacy `H`, unique among bounded perturbations of `id`.
6. `Lemmas/Abstract.lean`: uniqueness makes `H` conjugate the whole flow; restrict to the ball where the cut-off
   is inactive; `Lemmas/LocalUnique.lean` identifies the local solutions of statement A with flow orbits.
-/

open scoped ContDiff Matrix

namespace TuriMath.HartmanGrobman

theorem main : A.Statement := by
  intro n f u₀ hf hf0 hyp
  have hJ : fderiv ℝ f u₀ = Splitting.mvL (A.jacobian f u₀) :=
    Transfer.eq_mvL (fderiv ℝ f u₀)
  obtain ⟨P, Q, hPQ, hP, hQ, -, ps, pu, K, a, hK, ha0, ha1, -, hps2, -, hpu2, hps3, hpu3⟩ :=
    Splitting.exists_adapted_splitting (A.jacobian f u₀) hyp
  exact Transfer.main_aux (A.jacobian f u₀) f u₀ hf hf0 hJ P Q hPQ hP hQ ps pu hps2 hpu2 a ha0 ha1 hps3 hpu3

end TuriMath.HartmanGrobman
