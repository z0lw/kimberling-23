module

public import SpecialNumbers.Beatty

/-!
# A test involving only bounded finite inputs and integer operations

No real numbers appear in `test`. Its first two arguments supply the sign bit
and the array of truncated magnitudes from the integer part through bit n.
-/

@[expose] public section

namespace SpecialNumbers
open Matrix Finset

def hitZ (c z : ℤ) (q m k : ℕ) : Prop :=
  z ≤ 2^k ∨
    ((q : ℤ) * 2^k ≤ m * (z+1) + c * 2^k ∧
     (m : ℤ) * z + c * 2^k ≤ ((q : ℤ)+1) * 2^k)

def maskZ {n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) (q : ℕ) : Prop :=
  ∃ m ∈ Icc 1 q, ∀ k : Fin (n+1), hitZ c (z k) q m k.val

/-- A finite dependent product. -/
abbrev Block (B d n : ℕ) := (i : Fin (n+d)) → Fin (B^(i.val+1)+1)

/-- The integer Hankel matrix attached to a finite block. -/
def matrixZ {B d n : ℕ} (w : Block B d n) : Matrix (Fin n) (Fin (d+1)) ℤ :=
  Matrix.of fun i j => (w ⟨i.val + j.val, by omega⟩).val

def goodZ {B d n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) (w : Block B d n) : Prop :=
  (∀ i, 0 < (w i).val ∧ maskZ c z (w i).val) ∧
  (∀ i j, j.val = i.val+1 →
     (w i).val < (w j).val ∧ (w j).val ≤ B * (w i).val) ∧
  ((matrixZ w)ᵀ * matrixZ w).det = 0

def test {n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) (B d : ℕ) : Prop :=
  ∃ w : Block B d n, goodZ c z w

noncomputable section

def signBit (r : ℝ) : ℤ := if r < 0 then 1 else 0

def digits (r : ℝ) (n : ℕ) (i : Fin (n+1)) : ℤ := ⌊|r| * 2^i.val⌋

theorem hitZ_iff (r : ℝ) (q m k : ℕ) :
    hitZ (signBit r) ⌊|r| * 2^k⌋ q m k ↔ Hits r q m k := by
  have p : (0 : ℝ) < 2^k := by positivity
  have hs : shift r = (signBit r : ℝ) := by
    simp only [shift, signBit]
    split <;> norm_num
  unfold Hits lower upper hitZ
  rw [hs, div_le_iff₀ p, mul_div_assoc', mul_div_assoc', div_add' _ _ _ p.ne',
    div_add' _ _ _ p.ne', le_div_iff₀ p, div_le_iff₀ p, one_mul]
  norm_cast

theorem maskZ_iff (r : ℝ) (n q : ℕ) :
    maskZ (signBit r) (digits r n) q ↔ DigitMask r n q := by
  constructor
  · rintro ⟨m, hm, hk⟩
    exact ⟨m, hm, fun k h => (hitZ_iff r q m k).mp (hk ⟨k, by omega⟩)⟩
  · rintro ⟨m, hm, hk⟩
    exact ⟨m, hm, fun k => (hitZ_iff r q m k.val).mpr (hk k.val (by omega))⟩

private theorem gramZ_iff {B d n : ℕ} (w : Block B d n) (q : ℕ → ℕ)
    (agree : ∀ i : Fin (n+d), (w i).val = q i.val) :
    ((matrixZ w)ᵀ * matrixZ w).det = 0 ↔ Singular (fun i => (q i : ℝ)) d n := by
  let ι := Int.castRingHom ℝ
  have cast : (matrixZ w).map ι = strip (fun i => (q i : ℝ)) d n := by
    ext i j
    simp only [matrixZ, strip, Matrix.map_apply, Matrix.of_apply, agree, ι, Int.coe_castRingHom,
      Int.cast_natCast]
  have castT : (matrixZ w)ᵀ.map ι = (strip (fun i => (q i : ℝ)) d n)ᵀ := by
    rw [← cast]
    rfl
  have inj : Function.Injective ι := Int.cast_injective
  rw [← inj.eq_iff, ι.map_zero, ι.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, castT, cast]
  rfl

theorem test_iff (r : ℝ) (B d n : ℕ) :
    test (signBit r) (digits r n) B d ↔ Accepts (DigitMask r) B d n := by
  constructor
  · rintro ⟨w, alphabet, step, singular⟩
    let q : ℕ → ℕ := fun i => if h : i < n+d then (w ⟨i, h⟩).val else 0
    have eq : ∀ i : Fin (n+d), (w i).val = q i.val := by
      intro i
      simp [q, i.isLt]
    refine ⟨q, ⟨?_, ?_, (gramZ_iff w q eq).mp singular⟩⟩
    · intro i hi
      let t : Fin (n+d) := ⟨i, hi⟩
      change 0 < q t.val ∧ q t.val ≤ B^(t.val+1) ∧ DigitMask r n (q t.val)
      rw [← eq t]
      exact ⟨(alphabet t).1, Nat.le_of_lt_succ (w t).isLt,
        (maskZ_iff r n _).mp (alphabet t).2⟩
    · intro i hi
      let x : Fin (n+d) := ⟨i, by omega⟩
      let y : Fin (n+d) := ⟨i+1, hi⟩
      have e := step x y rfl
      rw [eq x, eq y] at e
      exact e
  · rintro ⟨q, hq⟩
    let w : Block B d n :=
      fun i => ⟨q i.val, Nat.lt_succ_of_le (hq.alphabet i.val i.isLt).2.1⟩
    refine ⟨w, ?_, ?_, (gramZ_iff w q (fun _ => rfl)).mpr hq.gram⟩
    · intro i
      have a := hq.alphabet i.val i.isLt
      exact ⟨a.1, (maskZ_iff r n _).mpr a.2.2⟩
    · intro i j he
      change q i.val < q j.val ∧ q j.val ≤ B * q i.val
      rw [he]
      exact hq.step i.val (by omega)

theorem digit_characterization (r : ℝ) :
    Special r ↔ ∃ B d : ℕ, ∀ n : ℕ, test (signBit r) (digits r n) B d := by
  simp only [test_iff, characterization]

end
end SpecialNumbers
