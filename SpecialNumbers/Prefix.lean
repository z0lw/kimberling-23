module

public import SpecialNumbers.Coefficients

/-!
# One prefix, eventual constancy, and a slowly growing search range

The input is a sign bit and just one integer at precision n. Both the original
score and its capped version characterize the class by eventual constancy.
The polynomial-time implementation of the capped score is justified separately
in PROOF.md. The executable Lean definition is deliberately literal.
-/

@[expose] public section

namespace SpecialNumbers

def unpack (n : ℕ) (z : ℤ) (i : Fin (n+1)) : ℤ := z / (↑(2^(n-i.val) : ℕ) : ℤ)

def prefixCost (c : ℤ) (n : ℕ) (z : ℤ) : ℕ := cost c (unpack n z)

/-- For positive k the inequality bounds the number of seeds at any one order. -/
def cutoff (n : ℕ) : ℕ := Nat.findGreatest (fun k => k^(k*(2*k+1)) ≤ (n+1)^2) n

def cappedCost (c : ℤ) (n : ℕ) (z : ℤ) : ℕ := min (cutoff n + 1) (prefixCost c n z)

theorem cutoff_mono : Monotone cutoff := by
  intro m n h
  exact Nat.findGreatest_mono (fun _ hk => Nat.le_trans hk (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)) h

theorem cutoff_unbounded (k : ℕ) : ∃ n, k ≤ cutoff n := by
  let n := max k (k^(k*(2*k+1)))
  have le : k^(k*(2*k+1)) ≤ n := le_max_right _ _
  have lg : n ≤ (n+1)^2 := by nlinarith
  exact ⟨n, Nat.le_findGreatest (le_max_left _ _) (le.trans lg)⟩

noncomputable section

theorem unpack_digits (r : ℝ) (n : ℕ) : unpack n ⌊|r| * 2^n⌋ = digits r n := by
  funext i
  unfold unpack digits
  rw [← Int.floor_div_natCast, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  apply (div_eq_iff (by positivity : (2:ℝ)^(n-i.val) ≠ 0)).mpr
  rw [mul_assoc, mul_comm ((2:ℝ)^i.val), pow_sub_mul_pow 2 (Nat.le_of_lt_succ i.isLt)]

theorem prefixCost_eq (r : ℝ) (n : ℕ) :
    prefixCost (signBit r) n ⌊|r| * 2^n⌋ = score r n := by
  rw [prefixCost, unpack_digits]
  rfl

theorem monotone_stabilizes_iff {f : ℕ → ℕ} (h : Monotone f) :
    (∃ k, ∀ n, f n ≤ k) ↔ ∃ m, ∀ n ≥ m, f n = f m := by
  constructor
  · rintro ⟨k, hk⟩
    have bdd : BddAbove (Set.range f) := ⟨k, by rintro _ ⟨n, rfl⟩; exact hk n⟩
    obtain ⟨m, hm⟩ := Nat.sSup_mem (Set.range_nonempty f) bdd
    exact ⟨m, fun n hn => le_antisymm (hm.symm ▸ le_csSup bdd (Set.mem_range_self n)) (h hn)⟩
  · rintro ⟨m, hm⟩
    exact ⟨f m, fun n => (le_total n m).elim (fun e => h e) (fun e => (hm n e).le)⟩

theorem score_stabilizes_iff (r : ℝ) :
    Special r ↔ ∃ m, ∀ n ≥ m, score r n = score r m := by
  rw [bounded_score_iff, monotone_stabilizes_iff (score_monotone r)]

def cappedScore (r : ℝ) (n : ℕ) : ℕ := cappedCost (signBit r) n ⌊|r| * 2^n⌋

theorem cappedScore_eq (r : ℝ) (n : ℕ) :
    cappedScore r n = min (cutoff n + 1) (score r n) := by
  rw [cappedScore, cappedCost, prefixCost_eq]

theorem cappedScore_monotone (r : ℝ) : Monotone (cappedScore r) := by
  intro m n h
  rw [cappedScore_eq, cappedScore_eq]
  exact min_le_min (Nat.succ_le_succ (cutoff_mono h)) (score_monotone r h)

theorem bounded_cappedScore_iff (r : ℝ) :
    Special r ↔ ∃ k, ∀ n, cappedScore r n ≤ k := by
  rw [bounded_score_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, fun n => by rw [cappedScore_eq]; exact (min_le_right _ _).trans (hk n)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm⟩ := cutoff_unbounded (k+1)
    refine ⟨k, fun n => ?_⟩
    have bound := hk (max m n)
    rw [cappedScore_eq, min_le_iff] at bound
    have big := hm.trans (cutoff_mono (le_max_left m n))
    exact (score_monotone r (le_max_right m n)).trans (bound.resolve_left (by omega))

/-- Both sides are expanded to disambiguate the statement. The order is positive,
the index function is strictly increasing, and at step n the statistic takes just
the sign and the precision-n magnitude as data. -/
theorem positive_order_stabilization (r : ℝ) :
    (∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∃ (d : ℕ) (_ : 0 < d) (c : Fin d → ℤ), ∀ i : ℕ,
        ⌊(f (i+d) : ℝ) * r⌋ = ∑ j : Fin d, c j * ⌊(f (i+j.val) : ℝ) * r⌋) ↔
    ∃ m, ∀ n ≥ m, cappedCost (if r < 0 then 1 else 0) n ⌊|r| * 2^n⌋ =
      cappedCost (if r < 0 then 1 else 0) m ⌊|r| * 2^m⌋ := by
  change _ ↔ ∃ m, ∀ n ≥ m, cappedScore r n = cappedScore r m
  rw [← monotone_stabilizes_iff (cappedScore_monotone r), ← bounded_cappedScore_iff,
    bounded_score_iff, ← integer_bounded_score_iff]
  constructor
  · rintro ⟨f, pos, mono, d, _, c, rec⟩
    exact ⟨f, pos, mono, d, c, rec⟩
  · rintro ⟨f, pos, mono, d, c, rec⟩
    by_cases h : 0 < d
    · exact ⟨f, pos, mono, d, h, c, rec⟩
    have hd : d = 0 := by omega
    subst d
    have zero : ∀ i, ⌊(f i : ℝ) * r⌋ = 0 := by
      intro i
      simpa using rec i
    exact ⟨f, pos, mono, 1, by decide, fun _ => 1, fun i => by simp [zero]⟩

end
end SpecialNumbers
