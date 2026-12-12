module

public import SpecialNumbers.Coefficients
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Preserving an order bound when passing to integral coefficients

The lattice of all integer solutions of a fixed real law embeds in ℤ^d
and is stable under the shift. Cayley–Hamilton supplies one common monic
integer law of order at most d on the entire lattice.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Lattice
open Polynomial Finset

def liftSeq : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℝ) where
  toFun u n := u n
  map_add' u v := by ext; simp
  map_smul' c v := by ext; simp

def integral (E : LinearRecurrence ℝ) : Submodule ℤ (ℕ → ℤ) :=
  (E.solSpace.restrictScalars ℤ).comap liftSeq

variable (E : LinearRecurrence ℝ)

def read : integral E →ₗ[ℤ] (Fin E.order → ℤ) where
  toFun u n := u.val n.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_injective : Function.Injective (read E) := by
  intro u v e
  have h : liftSeq u.val = liftSeq v.val := by
    apply (E.eq_iff_eqOn_range_order _ _ u.property v.property).mpr
    intro i hi
    exact congrArg (Int.cast (R := ℝ)) (congrFun e ⟨i, mem_range.mp hi⟩)
  exact Subtype.ext (funext fun i => Int.cast_injective (α := ℝ) (congrFun h i))

instance integral_finite : Module.Finite ℤ (integral E) :=
  Module.Finite.of_injective (read E) (read_injective E)

def next : Module.End ℤ (integral E) where
  toFun u := ⟨fun i => u.val (i+1), by
    have hu : E.IsSolution (liftSeq u.val) := u.property
    intro i
    change (u.val (i+E.order+1):ℝ) = ∑ j, E.coeffs j * (u.val (i+j.val+1):ℝ)
    simp_rw [add_right_comm i _ 1]
    exact hu (i+1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem next_pow (u : integral E) (n i : ℕ) : ((next E ^ n) u).val i = u.val (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((next E ^ n) u).val (i+1) = _
    rw [ih, show i+1+n = i+(n+1) by omega]

def evalAt (n : ℕ) : integral E →ₗ[ℤ] ℤ where
  toFun u := u.val n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalAt_pow (u : integral E) (k i : ℕ) :
    evalAt E i ((next E ^ k) u) = u.val (i+k) := next_pow E u k i

theorem char_law (p : ℤ[X]) (mon : p.Monic) (ann : aeval (next E) p = 0)
    (u : integral E) (n : ℕ) :
    u.val (n+p.natDegree) =
      ∑ i : Fin p.natDegree, -p.coeff i.val * u.val (n+i.val) := by
  have eq := congrArg (fun f : Module.End ℤ (integral E) => evalAt E n (f u)) ann
  rw [mon.as_sum] at eq
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C,
    LinearMap.add_apply, LinearMap.sum_apply, mul_apply_eq_comp,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    smul_eq_mul, evalAt_pow, LinearMap.zero_apply, map_zero] at eq
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * u.val (n+i))]
  exact eq_neg_of_add_eq_zero_left eq

/-- A single integral recurrence for all integer solutions of the real one. -/
theorem preserve_order :
    ∃ A : LinearRecurrence ℤ, A.order ≤ E.order ∧
      ∀ u : ℕ → ℤ, E.IsSolution (fun n => (u n : ℝ)) → A.IsSolution u := by
  let p := (next E).charpoly
  refine ⟨⟨p.natDegree, fun i => -p.coeff i.val⟩, ?_, fun u hu n => ?_⟩
  · change (next E).charpoly.natDegree ≤ E.order
    rw [LinearMap.charpoly_natDegree]
    simpa using LinearMap.finrank_le_finrank_of_injective (read_injective E)
  · exact char_law E p (next E).charpoly_monic (next E).aeval_self_charpoly ⟨u, hu⟩ n

end SpecialNumbers.Lattice
end
