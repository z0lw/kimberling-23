module

public import SpecialNumbers.Reflection

/-!
# Kimberling, Problem 23

The left side uses arbitrary constant real coefficients, positive
order, infinitely many strictly increasing positive indices, and the
actual floor values. The right side uses only digits of the magnitude.
For the signed version with integer coefficients see Codes.answer.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Codes

theorem real_recurrence (r : ℝ) :
    (∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∃ (d : ℕ) (_ : 0 < d) (c : Fin d → ℝ), ∀ i : ℕ,
        (⌊(f (i+d) : ℝ) * r⌋ : ℝ) =
          ∑ j : Fin d, c j * (⌊(f (i+j.val) : ℝ) * r⌋ : ℝ)) ↔ Special r := by
  constructor
  · rintro ⟨f,p,m,d,_,c,h⟩
    exact ⟨f,p,m,⟨d,c⟩,h⟩
  · rintro ⟨f,p,m,⟨d,c⟩,h⟩
    change ∀ i, beatty r (f (i+d)) = ∑ j : Fin d, c j * beatty r (f (i+j.val)) at h
    change ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∃ (d : ℕ) (_ : 0 < d) (c : Fin d → ℝ), ∀ i : ℕ,
        beatty r (f (i+d)) = ∑ j : Fin d, c j * beatty r (f (i+j.val))
    cases d with
    | zero =>
      have z : ∀ i, beatty r (f i) = 0 := by simpa using h
      exact ⟨f,p,m,1,by decide,fun _ => 1,fun i => by simp [z]⟩
    | succ d => exact ⟨f,p,m,d+1,Nat.succ_pos _,c,h⟩

theorem special_abs (r : ℝ) : Special |r| ↔ Special r := by
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, special_neg]

/-- A criterion that reads no sign bit. The code limit for the magnitude
can differ from the one learned from the signed slope. -/
theorem kimberling23 (r : ℝ) :
    (∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∃ (d : ℕ) (_ : 0 < d) (c : Fin d → ℝ), ∀ i : ℕ,
        (⌊(f (i+d) : ℝ) * r⌋ : ℝ) =
          ∑ j : Fin d, c j * (⌊(f (i+j.val) : ℝ) * r⌋ : ℝ)) ↔
    ∃ m, ∀ n ≥ m, firstCode 0 n ⌊|r| * 2^n⌋ = firstCode 0 m ⌊|r| * 2^m⌋ := by
  rw [real_recurrence, ← special_abs r, bounded_iff,
    monotone_stabilizes_iff (selected_monotone |r|)]
  simp only [selected, signBit, not_lt.mpr (abs_nonneg r), ite_false, abs_abs]

end SpecialNumbers
end
