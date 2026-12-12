module

public import SpecialNumbers.IntegerTest

/-!
# A single nondecreasing integer statistic

At length n we pay max(B,d), with n itself always available as a fallback.
The executable definition uses no test on a real number. Only the link from
the mathematical real r to its input digits is noncomputable.
-/

@[expose] public section

namespace SpecialNumbers
open Finset Filter

instance testDec {n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) (B d : ℕ) :
    Decidable (test c z B d) := by
  unfold test goodZ maskZ hitZ
  infer_instance

def fits {n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) (k : ℕ) : Prop :=
  ∃ B ∈ range (k+1), ∃ d ∈ range (k+1), test c z B d

instance fitsDec {n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) (k : ℕ) :
    Decidable (fits c z k) := by
  unfold fits
  infer_instance

/-- An explicit finite computation on integer data. -/
def cost {n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) : ℕ :=
  (insert n ((range n).filter (fits c z))).min' (insert_nonempty _ _)

theorem cost_le_iff {n : ℕ} (c : ℤ) (z : Fin (n+1) → ℤ) (k : ℕ) :
    cost c z ≤ k ↔ n ≤ k ∨ fits c z k := by
  let S := insert n ((range n).filter (fits c z))
  have mem : cost c z ∈ S := min'_mem _ _
  constructor
  · intro h
    rcases mem_insert.mp mem with e | e
    · exact Or.inl (e ▸ h)
    · obtain ⟨B, hb, d, hd, t⟩ := (mem_filter.mp e).2
      exact Or.inr ⟨B, mem_range.mpr ((mem_range.mp hb).trans_le (by omega)),
        d, mem_range.mpr ((mem_range.mp hd).trans_le (by omega)), t⟩
  · intro a
    by_cases hn : n ≤ k
    · exact (min'_le S n (mem_insert_self _ _)).trans hn
    · exact min'_le S k (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_range.mpr (by omega), a.resolve_left hn⟩))

noncomputable section

def score (r : ℝ) (n : ℕ) : ℕ := cost (signBit r) (digits r n)

theorem score_le_iff (r : ℝ) (n k : ℕ) :
    score r n ≤ k ↔ n ≤ k ∨
      ∃ B ∈ range (k+1), ∃ d ∈ range (k+1), Accepts (DigitMask r) B d n := by
  simp only [score, cost_le_iff, fits, test_iff]

theorem score_monotone (r : ℝ) : Monotone (score r) := by
  intro n m h
  apply (score_le_iff _ _ _).mpr
  rcases (score_le_iff r m (score r m)).mp le_rfl with le | ⟨B, hb, d, hd, hx⟩
  · exact Or.inl (h.trans le)
  · exact Or.inr ⟨B, hb, d, hd, hx.mono (mask_nested r) h⟩

/-- The requested class consists exactly of the reals with bounded scores. -/
theorem bounded_score_iff (r : ℝ) :
    Special r ↔ ∃ k : ℕ, ∀ n : ℕ, score r n ≤ k := by
  rw [characterization]
  constructor
  · rintro ⟨B, d, h⟩
    refine ⟨max B d, fun n => (score_le_iff _ _ _).mpr (Or.inr ?_)⟩
    exact ⟨B, mem_range.mpr (by omega), d, mem_range.mpr (by omega), h n⟩
  · rintro ⟨k, h⟩
    have freq : ∃ᶠ n in (atTop : Filter ℕ),
        ∃ B ∈ range (k+1), ∃ d ∈ range (k+1), Accepts (DigitMask r) B d n := by
      apply Eventually.frequently
      refine eventually_atTop.mpr ⟨k+1, fun n hn => ?_⟩
      exact ((score_le_iff _ _ _).mp (h n)).resolve_left (by omega)
    obtain ⟨B, _, hb⟩ := (frequently_exists_finset _).mp freq
    obtain ⟨d, _, hd⟩ := (frequently_exists_finset _).mp hb
    refine ⟨B, d, fun n => ?_⟩
    obtain ⟨m, le, hm⟩ := frequently_atTop.mp hd n
    exact hm.mono (mask_nested r) le

end
end SpecialNumbers
