module

public import SpecialNumbers.Codes

/-!
# Stabilization and recovery of a least permanent seed

Earlier precision can only weaken a test on a fixed code. Consequently
the least passing code (default n+1) never decreases. Its eventual value
recovers the least permanent code, including when lower codes pass for
a long finite time.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Codes
open Fast Finset

def atLevel (r : ℝ) (n : ℕ) := Trial (signBit r) n ⌊|r| * 2^n⌋

def selected (r : ℝ) (n : ℕ) := firstCode (signBit r) n ⌊|r| * 2^n⌋

theorem earlier {r : ℝ} {m n j : ℕ} (le : m ≤ n) (h : atLevel r n j) : atLevel r m j := by
  obtain ⟨p, l, d, e, a, s⟩ := h
  refine ⟨p, l, d, ?_, ?_, ?_⟩
  · intro i
    exact e ⟨i.val, by omega⟩
  · intro i
    have en := a ⟨i.val, by omega⟩
    exact (mask_iff r m _).mpr (mask_nested r le _ ((mask_iff r n _).mp en))
  · intro i hi
    exact s ⟨i.val, by omega⟩ (by dsimp; omega)

theorem baseline (r : ℝ) (n : ℕ) : selected r n ≤ n+1 :=
  min'_le _ _ (mem_insert_self _ _)

theorem selected_le {r : ℝ} {n j : ℕ} (hit : atLevel r n j) : selected r n ≤ j := by
  by_cases small : j < n+1
  · unfold atLevel at hit
    exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr small, hit⟩))
  · exact (baseline r n).trans (not_lt.mp small)

theorem passes_if_small {r : ℝ} {n : ℕ} (le : selected r n ≤ n) :
    atLevel r n (selected r n) := by
  have mem : selected r n ∈
      insert (n+1) ((range (n+1)).filter (Trial (signBit r) n ⌊|r| * 2^n⌋)) := min'_mem _ (insert_nonempty _ _)
  exact (mem_filter.mp ((mem_insert.mp mem).resolve_left (by omega))).2

theorem selected_monotone (r : ℝ) : Monotone (selected r) := by
  intro m n le
  by_cases small : selected r n ≤ n
  · exact selected_le (earlier le (passes_if_small small))
  · exact (baseline r m).trans (by omega)

theorem stable_works {r : ℝ} {m : ℕ} (h : ∀ n ≥ m, selected r n = selected r m) :
    Works r (selected r m) := by
  intro n
  let t := m+n+selected r m
  have big : m ≤ t := by unfold t; omega
  have small : selected r t ≤ t := by rw [h t big]; unfold t; omega
  have e := passes_if_small small
  rw [h t big] at e
  exact earlier (show n ≤ t by unfold t; omega) e

theorem bounded_iff (r : ℝ) : Special r ↔ ∃ j, ∀ n, selected r n ≤ j := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := permanent h
    exact ⟨j, fun n => selected_le (hj n)⟩
  · intro b
    obtain ⟨m, h⟩ := (monotone_stabilizes_iff (selected_monotone r)).mp b
    exact (code_iff r).mpr ⟨_, stable_works h⟩

/-- A single code is learned in the limit. It is the least permanent
code and the recovered sequence is independent of the precision. -/
theorem recover_least {r : ℝ} (h : Special r) :
    ∃ j, Works r j ∧ (∀ k, Works r k → j ≤ k) ∧
      ∃ m, ∀ n ≥ m, selected r n = j := by
  obtain ⟨m, hm⟩ := (monotone_stabilizes_iff (selected_monotone r)).mp ((bounded_iff r).mp h)
  exact ⟨selected r m, stable_works hm, fun _ hk => selected_le (hk m), m, hm⟩

/-- A direct statement of Kimberling's condition and the digit criterion.
No further parameters or tests on a real are inputs to firstCode. -/
theorem answer (r : ℝ) :
    (∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∃ (d : ℕ) (_ : 0 < d) (c : Fin d → ℤ), ∀ i : ℕ,
        ⌊(f (i+d) : ℝ) * r⌋ = ∑ j : Fin d, c j * ⌊(f (i+j.val) : ℝ) * r⌋) ↔
    ∃ m, ∀ n ≥ m, firstCode (if r < 0 then 1 else 0) n ⌊|r| * 2^n⌋ =
      firstCode (if r < 0 then 1 else 0) m ⌊|r| * 2^m⌋ := by
  rw [positive_order_stabilization]
  change (∃ m, ∀ n ≥ m, cappedScore r n = cappedScore r m) ↔
    ∃ m, ∀ n ≥ m, selected r n = selected r m
  rw [← monotone_stabilizes_iff (cappedScore_monotone r), ← bounded_cappedScore_iff,
      ← monotone_stabilizes_iff (selected_monotone r), ← bounded_iff]

end SpecialNumbers.Codes
end
