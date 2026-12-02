import Mathlib

/-!
# Lemma 4c: a subspace with a prescribed norm (Euler)

Internal lemma for `TuriMath/hartman-grobman-theorem#7`.  Given a subspace `P` of a finite-dimensional normed
space `V` and a seminorm `p` on `V` with `‖v‖ ≤ p v`, `Wrap p hp P` is `P` carrying the norm `p`.
-/

set_option linter.unusedSectionVars false

namespace TuriMath.HartmanGrobman.Norms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The subspace `P` with the norm `p`. -/
def Wrap (p : Seminorm ℝ V) (_hp : ∀ v, ‖v‖ ≤ p v) (P : Submodule ℝ V) : Type _ := P

variable (p : Seminorm ℝ V) (hp : ∀ v, ‖v‖ ≤ p v) (P : Submodule ℝ V)

instance : AddCommGroup (Wrap p hp P) := inferInstanceAs (AddCommGroup P)
instance : Module ℝ (Wrap p hp P) := inferInstanceAs (Module ℝ P)

/-- Constructor. -/
def Wrap.mk (x : P) : Wrap p hp P := x

variable {p hp P}

/-- The underlying vector. -/
def Wrap.val (x : Wrap p hp P) : V := (x : P).1

@[simp] theorem Wrap.val_add (x y : Wrap p hp P) : (x + y).val = x.val + y.val := rfl
@[simp] theorem Wrap.val_smul (r : ℝ) (x : Wrap p hp P) : (r • x).val = r • x.val := rfl
@[simp] theorem Wrap.val_zero : (0 : Wrap p hp P).val = 0 := rfl
@[simp] theorem Wrap.val_neg (x : Wrap p hp P) : (-x).val = -x.val := rfl
@[simp] theorem Wrap.val_sub (x y : Wrap p hp P) : (x - y).val = x.val - y.val := rfl
theorem Wrap.val_mem (x : Wrap p hp P) : x.val ∈ P := (x : P).2
theorem Wrap.val_injective : Function.Injective (Wrap.val : Wrap p hp P → V) :=
  fun x y h => (Subtype.ext h : (x : P) = (y : P))

noncomputable instance : NormedAddCommGroup (Wrap p hp P) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x => p x.val
      map_zero' := by simp
      add_le' := fun x y => by simpa using map_add_le_add p x.val y.val
      neg' := fun x => by simp
      eq_zero_of_map_eq_zero' := fun x hx => by
        have : ‖x.val‖ ≤ 0 := hx ▸ hp x.val
        exact Wrap.val_injective (by simpa using this) }

theorem Wrap.norm_def (x : Wrap p hp P) : ‖x‖ = p x.val := rfl

noncomputable instance : NormedSpace ℝ (Wrap p hp P) where
  norm_smul_le r x := by
    rw [Wrap.norm_def, Wrap.norm_def, Wrap.val_smul, map_smul_eq_mul, Real.norm_eq_abs]

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (Wrap p hp P) :=
  inferInstanceAs (FiniteDimensional ℝ P)

instance [FiniteDimensional ℝ V] : CompleteSpace (Wrap p hp P) :=
  inferInstance

end TuriMath.HartmanGrobman.Norms
