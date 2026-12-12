module

public import SpecialNumbers.Prefix

/-!
# The constant-operation integer interval test

Check only the finest cell. Solve both inequalities for the unknown integer
multiplier by Euclidean division, so that no search up to q is needed.
-/

@[expose] public section

namespace SpecialNumbers.Fast
open Finset

def low (c : ℤ) (n : ℕ) (z : ℤ) (q : ℕ) :=
  max 1 ((((q:ℤ) - c) * 2^n + z) / (z+1))

def high (c : ℤ) (n : ℕ) (z : ℤ) (q : ℕ) :=
  min (q:ℤ) ((((q:ℤ) + 1 - c) * 2^n) / z)

def allowed (c : ℤ) (n : ℕ) (z : ℤ) (q : ℕ) : Prop :=
  0 < q ∧ (z ≤ 2^n ∨ low c n z q ≤ high c n z q)

instance (c : ℤ) (n : ℕ) (z : ℤ) (q : ℕ) : Decidable (allowed c n z q) := by
  unfold allowed
  infer_instance

theorem hit_interval (c : ℤ) (n : ℕ) (z : ℤ) (q m : ℕ) (hz : 2^n < z) :
    ((m ∈ Icc 1 q) ∧ hitZ c z q m n) ↔
      low c n z q ≤ (m:ℤ) ∧ (m:ℤ) ≤ high c n z q := by
  have p : 0 < z := lt_trans (by positivity) hz
  rw [hitZ, or_iff_right (not_le.mpr hz), mem_Icc, low, high, max_le_iff, le_min_iff,
    Int.ediv_le_iff_le_mul (by omega : 0 < z+1), Int.le_ediv_iff_mul_le p]
  simp only [sub_mul, add_mul, one_mul]
  omega

theorem allowed_iff (c : ℤ) (n : ℕ) (z : ℤ) (q : ℕ) :
    allowed c n z q ↔ ∃ m ∈ Icc 1 q, hitZ c z q m n := by
  by_cases hz : z ≤ 2^n
  · simp [allowed, hitZ, hz, Nat.succ_le_iff]
    exact ⟨fun h => ⟨q, h, le_rfl⟩, fun ⟨_, h, l⟩ => h.trans_le l⟩
  have e := hit_interval c n z q
  constructor
  · rintro ⟨_, h⟩
    have le := h.resolve_left hz
    have ml : 1 ≤ low c n z q := le_max_left _ _
    have eq := Int.toNat_of_nonneg (show 0 ≤ low c n z q by omega)
    exact ⟨(low c n z q).toNat, (e _ (lt_of_not_ge hz)).mpr (by rw [eq]; exact ⟨le_rfl, le⟩)⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨l, u⟩ := mem_Icc.mp hm
    obtain ⟨a, b⟩ := (e m (lt_of_not_ge hz)).mp ⟨hm, h⟩
    exact ⟨by omega, Or.inr (a.trans b)⟩

noncomputable section

theorem nested_cells (s : ℝ) {k n : ℕ} (le : k ≤ n) :
    lower s k ≤ lower s n ∧ upper s n ≤ upper s k := by
  have div (x : ℝ) : x / 2^k = x * 2^(n-k) / 2^n := by
    rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, pow_sub_mul_pow 2 le]
  have en : s * 2^k * 2^(n-k) = s * 2^n := by
    rw [mul_assoc, mul_comm ((2:ℝ)^k), pow_sub_mul_pow 2 le]
  have l : ⌊s * 2^k⌋ * (2:ℤ)^(n-k) ≤ ⌊s * 2^n⌋ := by
    rw [Int.le_floor]
    push_cast
    exact (mul_le_mul_of_nonneg_right (Int.floor_le _) (by positivity)).trans_eq en
  have u : ⌊s * 2^n⌋ + 1 ≤ (⌊s * 2^k⌋+1) * (2:ℤ)^(n-k) := by
    rw [Int.add_one_le_iff, Int.floor_lt]
    push_cast
    exact en.symm.trans_lt (mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) (by positivity))
  unfold lower upper
  rw [div (⌊s * 2^k⌋:ℝ), div ((⌊s * 2^k⌋:ℝ) + 1)]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast l) (by positivity),
    div_le_div_of_nonneg_right (by exact_mod_cast u) (by positivity)⟩

theorem mask_iff (r : ℝ) (n q : ℕ) :
    allowed (signBit r) n ⌊|r| * 2^n⌋ q ↔ DigitMask r n q := by
  rw [allowed_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, fun k hk => ?_⟩
    obtain ⟨l, u⟩ := nested_cells |r| hk
    rcases (hitZ_iff r q m n).mp h with h | ⟨a, b⟩
    · exact Or.inl (l.trans h)
    · exact Or.inr ⟨a.trans (add_le_add (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)) le_rfl),
        (add_le_add (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)) le_rfl).trans b⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, (hitZ_iff r q m n).mpr (h n le_rfl)⟩

end
end SpecialNumbers.Fast
