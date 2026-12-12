module

public import SpecialNumbers.Closed
public import SpecialNumbers.Threshold

/-!
# Closed windows for a prescribed geometric ratio

A rational endpoint can always use a genuine geometric progression
at the prescribed ratio. For an irrational slope the window is exact.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set

theorem ratio_iff_windows {b : ℕ} (hb : 1 < b) {r : ℝ} (hr : 1 < |r|) :
    Ratio b r ↔ ∃ d : ℕ, 0 < d ∧ ∀ n, Window r (d*b^n) := by
  constructor
  · rintro ⟨f, pos, _, eq⟩
    have ge (n) := (mag_strict hr).id_le (f n)
    have term (n : ℕ) : magnitude r (f n) = magnitude r (f 0) * b^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have next : magnitude r (f (n+1)) = b * magnitude r (f n) := by
          simp only [magnitude, eq, Int.natAbs_mul, Int.natAbs_natCast]
        rw [next, ih, pow_succ]
        ring
    refine ⟨_, (pos 0).trans_le (ge 0), fun n => ?_⟩
    rw [← term n]
    exact ⟨_, Finset.mem_Icc.mpr ⟨pos n, ge n⟩, mag_bounds r (f n)⟩
  · rintro ⟨d, hd, h⟩
    by_contra no
    choose f pos val using fun n => realize_window (h n)
      (fun _ hm _ he => no (ratio_of_multiple hb hm he))
    apply no
    refine ⟨f, pos, ?_, fun n => ?_⟩
    · have mag (n) : magnitude r (f n) = d*b^n := by
        apply Nat.cast_injective (R := ℝ)
        rw [magnitude_eq, val]
        unfold direction
        split <;> ring
      intro i j lt
      apply (mag_strict hr).lt_iff_lt.mp
      rw [mag, mag]
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb lt) hd
    · apply Int.cast_injective (α := ℝ)
      rw [Int.cast_mul, Int.cast_natCast]
      change beatty r (f (n+1)) = (b:ℝ) * beatty r (f n)
      rw [val, val]
      push_cast
      rw [pow_succ]
      ring

theorem ratio_closed_union {b : ℕ} (hb : 1 < b) :
    ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧
      ∀ r, 1 < |r| → (Ratio b r ↔ r ∈ ⋃ n, F n) := by
  refine ⟨fun d => piece (fun i => (d+1)*b^i), fun _ => piece_closed _, ?_⟩
  intro r hr
  rw [ratio_iff_windows hb hr, mem_iUnion]
  constructor
  · rintro ⟨d, pos, mem⟩
    refine ⟨d-1, member_piece.mpr (fun i => Or.inr ?_)⟩
    simpa [Nat.sub_add_cancel pos] using mem i
  · rintro ⟨d, h⟩
    exact ⟨d+1, Nat.succ_pos _, fun i => (member_piece.mp h i).resolve_left hr.not_ge⟩

end SpecialNumbers
end
