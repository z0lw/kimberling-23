module

public import SpecialNumbers.Minimal

/-!
# Computing the monic relation by integer determinants

A single nonzero determinant serves as a common denominator. All
conditions on a continuation can be checked without a rational type.
-/

@[expose] public section

namespace SpecialNumbers.Fast
open Matrix Finset

def block (q : ℕ → ℕ) (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => q (i.val+j.val)

def rhs (q : ℕ → ℕ) (d : ℕ) : Fin d → ℤ := fun i => q (i.val+d)

def den (q : ℕ → ℕ) (d : ℕ) : ℤ := (block q d).det

def nums (q : ℕ → ℕ) (d : ℕ) (j : Fin d) : ℤ :=
  ((block q d).updateCol j (rhs q d)).det

def Exact {d : ℕ} (n : ℕ) (D : ℤ) (a : Fin d → ℤ) (q : ℕ → ℕ) : Prop :=
  ∀ i : Fin n, (q (i.val+d) : ℤ) * D =
    ∑ j : Fin d, a j * (q (i.val+j.val) : ℤ)

instance {d : ℕ} (n : ℕ) (D : ℤ) (a : Fin d → ℤ) (q : ℕ → ℕ) :
    Decidable (Exact n D a q) := by unfold Exact; infer_instance

theorem same_system {x y : ℕ → ℕ} {d : ℕ} (e : ∀ i < 2*d, x i = y i) :
    den x d = den y d ∧ nums x d = nums y d := by
  have A : block x d = block y d := by
    ext i j
    simp only [block, Matrix.of_apply, e _ (show i.val + j.val < 2*d by omega)]
  have B : rhs x d = rhs y d := by
    funext i
    simp only [rhs, e _ (show i.val+d < 2*d by omega)]
  simp only [den, A, true_and]
  funext j
  rw [nums, nums, A, B]

noncomputable section

def realOf (q : ℕ → ℕ) := fun i => (q i : ℝ)

theorem block_cast (q : ℕ → ℕ) (d : ℕ) :
    (Int.castRingHom ℝ).mapMatrix (block q d) = initial (realOf q) d := by
  ext i j
  simp [block, initial, realOf]

theorem den_cast (q : ℕ → ℕ) (d : ℕ) :
    (den q d : ℝ) = (initial (realOf q) d).det := by
  change (Int.castRingHom ℝ) (block q d).det = _
  rw [RingHom.map_det, block_cast]

theorem nums_cast {q : ℕ → ℕ} {d n : ℕ} {c : Fin d → ℝ}
    (hn : d ≤ n) (h : Law (realOf q) n d c) (j : Fin d) :
    (nums q d j : ℝ) = (den q d : ℝ) * c j := by
  let ι := Int.castRingHom ℝ
  let A := initial (realOf q) d
  have e : ι ∘ rhs q d = A *ᵥ c := by
    funext i
    change (ι (q (i.val+d) : ℤ)) = ∑ j : Fin d, realOf q (i.val+j.val) * c j
    simp only [ι, Int.coe_castRingHom, Int.cast_natCast]
    exact (h i.val (i.isLt.trans_le hn)).trans (sum_congr rfl fun j _ => mul_comm _ _)
  have cast : (block q d).map ι = A := block_cast q d
  change ι ((block q d).updateCol j (rhs q d)).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_updateCol, cast, e,
    ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, den_cast]
  rfl

theorem exact_of_law {q : ℕ → ℕ} {d n : ℕ} {c : Fin d → ℝ}
    (hn : d ≤ n) (h : Law (realOf q) n d c) :
    Exact n (den q d) (nums q d) q := by
  intro i
  apply (Int.cast_injective (α := ℝ))
  push_cast
  simp_rw [nums_cast hn h, mul_assoc]
  rw [← Finset.mul_sum, mul_comm]
  exact congrArg ((den q d : ℝ) * ·) (h i.val i.isLt)

theorem Exact.law {q : ℕ → ℕ} {d n : ℕ} {D : ℤ} {a : Fin d → ℤ}
    (he : Exact n D a q) (hne : D ≠ 0) :
    Law (realOf q) n d (fun j => (a j:ℝ)/(D:ℝ)) := by
  intro i hi
  simp_rw [div_mul_eq_mul_div]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, eq_div_iff (by exact_mod_cast hne : (D:ℝ) ≠ 0)]
  unfold realOf
  exact_mod_cast he ⟨i, hi⟩

theorem Exact.singular {q : ℕ → ℕ} {d n : ℕ} {D : ℤ} {a : Fin d → ℤ}
    (he : Exact n D a q) (hne : D ≠ 0) : Singular (realOf q) d n :=
  (he.law hne).singular

end
end SpecialNumbers.Fast
