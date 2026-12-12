module

public import SpecialNumbers.Cramer

/-!
# Executable search over seeds

The dependencies of a new entry are stored in the existing table. The
quotient operation is total even for invalid candidates. A separate
integer equality check rejects nonintegral or negative continuations.
-/

@[expose] public section

namespace SpecialNumbers.Fast
open Finset

variable {k n d : ℕ}

abbrev Seed (k d : ℕ) := (i : Fin (2*d)) → Fin (k^(i.val+1))

def readSeed (x : Seed k d) (i : ℕ) : ℕ :=
  if hi : i < 2*d then (x ⟨i, hi⟩).val + 1 else 0

def readTable (v : Array ℕ) (i : ℕ) := v[i]?.getD 0

/-- An array forces the preceding terms to be computed just once. -/
def grow (w : ℕ → ℕ) (D : ℤ) (a : Fin d → ℤ) : ℕ → Array ℕ
  | 0 => Array.ofFn (fun i : Fin d => w i.val)
  | i+1 =>
    let v := grow w D a i
    let total := ∑ j : Fin d, a j * (readTable v (i+j.val) : ℤ)
    v.push (total / D).toNat

theorem grow_size (w : ℕ → ℕ) (D : ℤ) (a : Fin d → ℤ) (i : ℕ) :
    (grow w D a i).size = i + d := by
  induction i with
  | zero => simp [grow]
  | succ i ih => rw [grow, Array.size_push, ih]; omega

def Good (c : ℤ) (n : ℕ) (z : ℤ) (k d : ℕ) (q : ℕ → ℕ) : Prop :=
  (∀ i : Fin (n+d), q i.val ≤ k^(i.val+1) ∧ allowed c n z (q i.val)) ∧
  (∀ i : Fin (n+d), i.val+1 < n+d →
    q i.val < q (i.val+1) ∧ q (i.val+1) ≤ k * q i.val)

instance (c : ℤ) (n : ℕ) (z : ℤ) (k d : ℕ) (q : ℕ → ℕ) :
    Decidable (Good c n z k d q) := by unfold Good; infer_instance

def Check (c : ℤ) (n : ℕ) (z : ℤ) (x : Seed k d) : Prop :=
  let w := readSeed x
  let D := den w d
  let a := nums w d
  let q := readTable (grow w D a n)
  D ≠ 0 ∧ Good c n z k d q ∧ Exact n D a q

instance (c : ℤ) (n : ℕ) (z : ℤ) (x : Seed k d) :
    Decidable (Check c n z x) := by unfold Check; infer_instance

def seedFits (c : ℤ) (n : ℕ) (z : ℤ) (k : ℕ) : Prop :=
  ∃ d ∈ Icc 1 k, ∃ x : Seed k d, Check c n z x

instance (c : ℤ) (n : ℕ) (z : ℤ) (k : ℕ) :
    Decidable (seedFits c n z k) := by unfold seedFits; infer_instance

def fastCost (c : ℤ) (n : ℕ) (z : ℤ) : ℕ :=
  let m := min n (cutoff n + 1)
  (insert m ((range m).filter (seedFits c n z))).min' (insert_nonempty _ _)

theorem grow_matches {w q : ℕ → ℕ} {D : ℤ} {a : Fin d → ℤ}
    (hinit : ∀ i < d, w i = q i) (hne : D ≠ 0) (h : Exact n D a q) :
    ∀ m ≤ n, ∀ i < m+d, readTable (grow w D a m) i = q i := by
  intro m
  induction m with
  | zero =>
    intro _ i hi
    rw [zero_add] at hi
    simp [grow, readTable, hi, hinit _ hi]
  | succ m ih =>
    intro hn i hi
    have prev := ih (by omega)
    rw [grow, readTable, Array.getElem?_push, grow_size]
    split
    · rename_i e
      subst i
      have step : (∑ j : Fin d, a j * (readTable (grow w D a m) (m+j.val) : ℤ)) =
          (q (m+d):ℤ) * D := by
        refine Eq.trans (sum_congr rfl fun j _ => ?_) (h ⟨m, hn⟩).symm
        rw [prev _ (by omega)]
      simp only [step, Int.mul_ediv_cancel _ hne, Int.toNat_natCast, Option.getD_some]
    · exact prev i (by omega)

theorem exact_congr {x y : ℕ → ℕ} {D : ℤ} {a : Fin d → ℤ}
    (e : ∀ i < n+d, x i = y i) (h : Exact n D a y) : Exact n D a x := by
  intro i
  rw [e _ (by omega), h i]
  refine sum_congr rfl fun j _ => ?_
  rw [e _ (by omega)]

theorem Good.congr {c z : ℤ} {x y : ℕ → ℕ}
    (h : Good c n z k d y) (e : ∀ i < n+d, x i = y i) : Good c n z k d x := by
  constructor
  · intro i
    rw [e _ i.isLt]
    exact h.1 i
  · intro i hi
    rw [e _ i.isLt, e _ hi]
    exact h.2 i hi

theorem seed_of_good {c z : ℤ} {q : ℕ → ℕ} (hn : d ≤ n)
    (hg : Good c n z k d q) (hne : den q d ≠ 0) (h : Exact n (den q d) (nums q d) q) :
    ∃ x : Seed k d, Check c n z x := by
  have bd (i : Fin (2*d)) : 0 < q i.val ∧ q i.val ≤ k^(i.val+1) := by
    have good := hg.1 ⟨i.val, by omega⟩
    exact ⟨good.2.1, good.1⟩
  let x : Seed k d := fun i => ⟨q i.val - 1, by have := bd i; omega⟩
  have e : ∀ i < 2*d, readSeed x i = q i := by
    intro i hi
    have pos : 0 < q i := (bd ⟨i, hi⟩).1
    simp only [readSeed, dite_eq_left hi, x, Nat.sub_add_cancel pos]
  obtain ⟨D, a⟩ := same_system e
  have eq := grow_matches (fun i hi => e i (by omega)) hne h n le_rfl
  refine ⟨x, ?_⟩
  unfold Check
  dsimp only
  rw [D, a]
  exact ⟨hne, hg.congr eq, exact_congr eq h⟩


noncomputable section

theorem check_accepts (r : ℝ) {x : Seed k d}
    (h : Check (signBit r) n ⌊|r| * 2^n⌋ x) :
    Accepts (DigitMask r) k d n := by
  let w := readSeed x
  let q := readTable (grow w (den w d) (nums w d) n)
  obtain ⟨ne, hg, he⟩ := h
  refine ⟨q, ⟨?_, ?_, he.singular ne⟩⟩
  · intro i hi
    obtain ⟨bd, a⟩ := hg.1 ⟨i, hi⟩
    exact ⟨a.1, bd, (mask_iff _ _ _).mp a⟩
  · intro i hi
    exact hg.2 ⟨i, by omega⟩ hi

/-- The finite score threshold can be tested by initial square systems alone. -/
theorem seedFits_iff (r : ℝ) (hn : k < n) :
    seedFits (signBit r) n ⌊|r| * 2^n⌋ k ↔ score r n ≤ k := by
  rw [score_le_iff, or_iff_right (not_le.mpr hn)]
  constructor
  · rintro ⟨t, ht, x, hx⟩
    exact ⟨k, mem_range_succ_iff.mpr le_rfl, t, mem_range_succ_iff.mpr (mem_Icc.mp ht).2,
      check_accepts r hx⟩
  · rintro ⟨B, hB, d, hd, q, hq⟩
    have Bk := mem_range_succ_iff.mp hB
    have dk := mem_range_succ_iff.mp hd
    have q0 : 0 < realOf q 0 := Nat.cast_pos.mpr (hq.alphabet 0 (by omega)).1
    obtain ⟨t, td, tp, det, a, law⟩ := short_seed hq.gram q0 (by omega)
    have tn : t ≤ n := by omega
    refine ⟨t, mem_Icc.mpr ⟨tp, td.trans dk⟩, seed_of_good (q := q) tn ?_ ?_
      (exact_of_law tn law)⟩
    · constructor
      · intro i
        have h := hq.alphabet i.val (by omega)
        exact ⟨h.2.1.trans (Nat.pow_le_pow_left Bk _), (mask_iff _ _ _).mpr h.2.2⟩
      · intro i hi
        obtain ⟨lo, high⟩ := hq.step i.val (by omega)
        exact ⟨lo, high.trans (Nat.mul_le_mul_right _ Bk)⟩
    · intro bad
      exact det ((den_cast q t).symm.trans (by rw [bad, Int.cast_zero]))

theorem fastCost_eq (r : ℝ) (n : ℕ) :
    fastCost (signBit r) n ⌊|r| * 2^n⌋ = cappedScore r n := by
  let m := min n (cutoff n+1)
  let F := seedFits (signBit r) n ⌊|r| * 2^n⌋
  let S := insert m ((range m).filter F)
  have mem : fastCost (signBit r) n ⌊|r| * 2^n⌋ ∈ S := min'_mem _ _
  have le : score r n ≤ n := (score_le_iff _ _ _).mpr (Or.inl le_rfl)
  have cap : cappedScore r n ≤ m := by
    rw [cappedScore_eq]
    unfold m
    omega
  have m_le : m ≤ n := min_le_left _ _
  apply le_antisymm
  · apply min'_le S
    rcases cap.eq_or_lt with eq | lt
    · rw [eq]
      exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr lt, ?_⟩)
      apply (seedFits_iff r (lt.trans_le m_le)).mpr
      rw [cappedScore_eq]
      rw [cappedScore_eq] at lt
      unfold m at lt
      omega
  · rcases mem_insert.mp mem with eq | hit
    · exact cap.trans_eq eq.symm
    · obtain ⟨a, b⟩ := mem_filter.mp hit
      rw [cappedScore_eq]
      exact (min_le_right _ _).trans ((seedFits_iff r ((mem_range.mp a).trans_le m_le)).mp b)

/-- One integer-only implementation with short seeds and a final threshold. -/
theorem fast_stabilizes_iff (r : ℝ) :
    Special r ↔ ∃ m, ∀ n ≥ m, fastCost (signBit r) n ⌊|r| * 2^n⌋ =
      fastCost (signBit r) m ⌊|r| * 2^m⌋ := by
  simp only [fastCost_eq, ← monotone_stabilizes_iff (cappedScore_monotone r),
    ← bounded_cappedScore_iff]

end
end SpecialNumbers.Fast
