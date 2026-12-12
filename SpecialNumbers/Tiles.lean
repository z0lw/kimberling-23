module

public import SpecialNumbers.Band

/-!
# A grid in the signed reciprocal coordinate x = −1/r

A tile is the closed interval on which the specified integer part is
fixed and the fractional part runs over the whole allowed inner arc.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Band
open Set
variable (p : Band) {q v x l h : ℝ} {m z : ℤ}

def left (q : ℝ) (m : ℤ) := ((m:ℝ)+p.a)/q
def right (q : ℝ) (m : ℤ) := ((m:ℝ)+p.a+p.w)/q
def tile (q : ℝ) (m : ℤ) := Icc (p.left q m) (p.right q m)

theorem left_eq (hq : 0 < q) (m : ℤ) : q * p.left q m = m+p.a :=
  mul_div_cancel₀ _ hq.ne'

theorem right_eq (hq : 0 < q) (m : ℤ) : q * p.right q m = m+p.a+p.w :=
  mul_div_cancel₀ _ hq.ne'

theorem width_eq (hq : 0 < q) (m : ℤ) :
    q * (p.right q m - p.left q m) = p.w := by
  rw [mul_sub, p.left_eq hq, p.right_eq hq]
  ring

theorem ordered (hq : 0 < q) (m : ℤ) : p.left q m < p.right q m :=
  (div_lt_div_iff_of_pos_right hq).mpr (lt_add_of_pos_right _ p.wp)

theorem at_left (hq : 0 < q) (m : ℤ) : p.left q m ∈ p.tile q m :=
  left_mem_Icc.mpr (p.ordered hq m).le

theorem at_right (hq : 0 < q) (m : ℤ) : p.right q m ∈ p.tile q m :=
  right_mem_Icc.mpr (p.ordered hq m).le

theorem scaled (hq : 0 < q) (hx : x ∈ p.tile q m) :
    (m:ℝ)+p.a ≤ q*x ∧ q*x ≤ (m:ℝ)+p.a+p.w := by
  have lo := mul_le_mul_of_nonneg_left hx.1 hq.le
  have hi := mul_le_mul_of_nonneg_left hx.2 hq.le
  rw [p.left_eq hq] at lo
  rw [p.right_eq hq] at hi
  exact ⟨lo, hi⟩

theorem arc (hq : 0 < q) (hx : x ∈ p.tile q m) :
    p.a ≤ Int.fract (q*x) ∧ Int.fract (q*x) ≤ p.a+p.w := by
  obtain ⟨lo, hi⟩ := p.scaled hq hx
  have gap : p.a+p.w < 1 := by unfold w; linarith [p.ap, p.t1]
  have e : ⌊q*x⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [p.ap], by linarith⟩
  rw [Int.fract, e]
  constructor <;> linarith

theorem separated (hq : 0 < q) {y : ℝ} (hx : x ∈ p.tile q m) (hy : y ∈ p.tile q z)
    (ne : m ≠ z) : 1-p.w ≤ q*|x-y| := by
  obtain ⟨lx, hx'⟩ := p.scaled hq hx
  obtain ⟨ly, hy'⟩ := p.scaled hq hy
  rw [← abs_of_pos hq, ← abs_mul, mul_sub]
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h : (m:ℝ)+1 ≤ z := by exact_mod_cast (show m+1 ≤ z by omega)
    linarith [neg_le_abs (q*x-q*y)]
  · have h : (z:ℝ)+1 ≤ m := by exact_mod_cast (show z+1 ≤ m by omega)
    linarith [le_abs_self (q*x-q*y)]

theorem unique (hq : 0 < q) (sub : p.tile q m ⊆ p.tile q z) : m = z := by
  by_contra bad
  have h := p.separated hq (p.at_left hq m) (sub (p.at_left hq m)) bad
  simp only [sub_self, abs_zero, mul_zero] at h
  linarith [p.w1]

theorem inside (hq : 0 < q) (lo : q*l ≤ (m:ℝ)+p.a)
    (hi : (m:ℝ)+p.a+p.w ≤ q*h) : p.tile q m ⊆ Icc l h := by
  apply Icc_subset_Icc
  · exact (le_div_iff₀' hq).mpr lo
  · exact (div_le_iff₀' hq).mpr hi

theorem count {M : ℕ} (hq : 0 < q) (room : (M:ℝ)+2 ≤ q*(h-l)) :
    ∃ f : Fin M → ℤ, Function.Injective f ∧ ∀ j, p.tile q (f j) ⊆ Icc l h := by
  let z := ⌈q*l-p.a⌉
  refine ⟨fun j => z+j.val, fun i j e => Fin.ext (Int.ofNat_injective (add_left_cancel e)), fun j => ?_⟩
  have hi : (j.val:ℝ) < M := by exact_mod_cast j.isLt
  have lower : q*l-p.a ≤ (z:ℝ) := Int.le_ceil _
  have upper : (z:ℝ) < q*l-p.a+1 := Int.ceil_lt_add_one _
  apply p.inside hq <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) j.val, p.w1]

/-- At an edge choose the tile pointing into the interval. -/
theorem close (hq : 0 < q) (room : 4 ≤ q*(h-l)) (hx : x ∈ Icc l h) :
    ∃ z : ℤ, p.tile q z ⊆ Icc l h ∧ ∀ y ∈ p.tile q z, |q*y-q*x| ≤ 2 := by
  have lo := mul_le_mul_of_nonneg_left hx.1 hq.le
  have hi := mul_le_mul_of_nonneg_left hx.2 hq.le
  by_cases right : q*x+2 ≤ q*h
  · let z := ⌈q*x-p.a⌉
    have lower : q*x-p.a ≤ (z:ℝ) := Int.le_ceil _
    have upper : (z:ℝ) < q*x-p.a+1 := Int.ceil_lt_add_one _
    refine ⟨z, p.inside hq (by linarith) (by linarith [p.w1]), fun y hy => ?_⟩
    obtain ⟨u,v⟩ := p.scaled hq hy
    rw [abs_le]
    constructor <;> linarith [p.w1]
  · let z := ⌊q*x-p.a-p.w⌋
    have lower : q*x-p.a-p.w < (z:ℝ)+1 := Int.lt_floor_add_one _
    have upper : (z:ℝ) ≤ q*x-p.a-p.w := Int.floor_le _
    refine ⟨z, p.inside hq (by linarith [p.w1]) (by linarith), fun y hy => ?_⟩
    obtain ⟨u,v⟩ := p.scaled hq hy
    rw [abs_le]
    constructor <;> linarith [p.w1]

end SpecialNumbers.Layers.Band
end
