module

public import SpecialNumbers.Algebraic
public import SpecialNumbers.Rigidity

/-!
# Exact classification when both indices and values must be recurrent
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers

theorem Synchronized.algebraic {r : ℝ} (h : Synchronized r) : IsAlgebraic ℚ r := by
  obtain ⟨f, _, mono, hm, hu⟩ := h
  let m := fun n => (f n : ℤ)
  let u := fun n => ⌊(f n : ℝ) * r⌋
  refine Difference.algebraic_of_bounded_error m u ?_ hu ?_ ?_
  · simpa only [m, Int.cast_natCast] using hm
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨n, hn.trans_le ?_⟩
    simp only [m, Int.cast_natCast]
    exact_mod_cast mono.id_le n
  · refine ⟨1, fun n => ?_⟩
    simp only [m, u, Int.cast_natCast]
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one ((f n : ℝ) * r)]

theorem synchronized_iff (r : ℝ) : Synchronized r ↔ IsAlgebraic ℚ r :=
  ⟨Synchronized.algebraic, algebraic_synchronized⟩

theorem recurrent_indices_and_values_iff (r : ℝ) :
    (∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      (∃ E : LinearRecurrence ℤ, E.IsSolution (fun n => (f n : ℤ))) ∧
      (∃ F : LinearRecurrence ℤ, F.IsSolution (fun n => ⌊(f n : ℝ) * r⌋))) ↔
      IsAlgebraic ℚ r := by
  simp only [integer_recurrence_iff, Int.cast_natCast, ← synchronized_iff]
  rfl

end SpecialNumbers
end
