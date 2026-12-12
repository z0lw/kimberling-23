module

public import SpecialNumbers.Geometric
public import SpecialNumbers.RatioWindows

/-!
# An exact, half-open circular test for one value

Unlike a closed window this test never accepts a spurious endpoint.
It works uniformly for the positive and negative sides and for rational
as well as irrational slopes.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers

theorem signed_value (r : ℝ) (m : ℕ) :
    beatty r m = direction r * (magnitude r m : ℝ) := by
  rw [magnitude_eq]
  unfold direction
  split <;> ring

theorem indices_increase {r : ℝ} (hr : 1 < |r|) {f q : ℕ → ℕ}
    (h : ∀ i, beatty r (f i) = direction r * q i) (mono : StrictMono q) :
    StrictMono f := by
  have mag (n) : magnitude r (f n) = q n := by
    apply Nat.cast_injective (R := ℝ)
    rw [magnitude_eq, h]
    unfold direction
    split <;> ring
  intro i j lt
  apply (mag_strict hr).lt_iff_lt.mp
  rw [mag, mag]
  exact mono lt

theorem occurs_iff_arc {r : ℝ} (hr : 1 < |r|) {q : ℕ} (hq : 0 < q) :
    (∃ m : ℕ, 0 < m ∧ beatty r m = direction r * q) ↔
      Int.fract (-(q:ℝ) * r⁻¹) < |r⁻¹| := by
  have pos : 0 < |r| := by linarith
  have ne := abs_pos.mp pos
  constructor
  · rintro ⟨m, _, eq⟩
    let z : ℤ := if r < 0 then -(m:ℤ) else (m:ℤ)
    let y := (m:ℝ)*r - beatty r m
    have nonneg : 0 ≤ y := sub_nonneg.mpr (Int.floor_le _)
    have short : y < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    have e : -(q:ℝ)*r⁻¹ + z = y / |r| := by
      rw [eq_div_iff pos.ne']
      unfold y
      rw [eq]
      by_cases neg : r < 0
      · simp only [direction, z, neg, ↓reduceIte, Int.cast_neg, Int.cast_natCast, abs_of_neg neg]
        field_simp
        ring
      · simp only [direction, z, neg, ↓reduceIte, Int.cast_natCast, abs_of_nonneg (le_of_not_gt neg)]
        field_simp
        ring
    have small : y / |r| < |r|⁻¹ := by
      rw [← one_div]
      exact div_lt_div_of_pos_right short pos
    rw [← Int.fract_add_intCast _ z, e, Int.fract_eq_self.mpr
      ⟨div_nonneg nonneg pos.le, (div_lt_one pos).mpr (short.trans hr)⟩, abs_inv]
    exact small
  · intro h
    have val := Coding.signed_floor (t := r⁻¹) (z := -⌊-(q:ℝ)*r⁻¹⌋) hq
      (Int.fract_nonneg _) h (by rw [Int.cast_neg, Int.fract]; ring)
    simpa using val

theorem ratio_iff_arcs {b : ℕ} (hb : 1 < b) {r : ℝ} (hr : 1 < |r|) :
    Ratio b r ↔ ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ,
      Int.fract (-((d*b^n:ℕ):ℝ) * r⁻¹) < |r⁻¹| := by
  constructor
  · rintro ⟨f, pos, _, eq⟩
    have hd := (pos 0).trans_le ((mag_strict hr).id_le (f 0))
    refine ⟨magnitude r (f 0), hd, fun n =>
      (occurs_iff_arc hr (Nat.mul_pos hd (pow_pos (by omega) n))).mp ⟨f n, pos n, ?_⟩⟩
    have term : magnitude r (f n) = magnitude r (f 0) * b^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have next : magnitude r (f (n+1)) = b * magnitude r (f n) := by
          simp only [magnitude, eq, Int.natAbs_mul, Int.natAbs_natCast]
        rw [next, ih, pow_succ]
        ring
    rw [← term, ← signed_value]
  · rintro ⟨d, hd, h⟩
    choose f pos val using fun n =>
      (occurs_iff_arc hr (Nat.mul_pos hd (pow_pos (by omega) n))).mpr (h n)
    refine ⟨f, pos, indices_increase hr val (fun i j lt =>
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb lt) hd), fun n => ?_⟩
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_natCast]
    change beatty r (f (n+1)) = (b:ℝ) * beatty r (f n)
    rw [val, val]
    push_cast
    rw [pow_succ]
    ring

end SpecialNumbers
end
