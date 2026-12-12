module

public import SpecialNumbers.Seeds
public import SpecialNumbers.Jumps
public import Mathlib.Data.Nat.BitIndices

/-!
# Encoding an increasing initial word by a single integer

Read the bit positions of j, numbering the units bit by one. If there
are 2d positions, they give all entries of the leading square system.
The same fixed integer then supplies candidates at every precision.
-/

@[expose] public section

namespace SpecialNumbers.Codes
open Fast Finset

def width (j : ℕ) := j.bitIndices.length / 2

def entry (j i : ℕ) := j.bitIndices[i]?.getD 0 + 1

def word (j i : ℕ) : ℕ :=
  let w := entry j
  let d := width j
  readTable (grow w (den w d) (nums w d) (i+1)) i

/-- Decoding reads only the first 2d entries of entry j. All tests on the
word use a finite range, and no condition involves the actual real number. -/
def Trial (c : ℤ) (n : ℕ) (z : ℤ) (j : ℕ) : Prop :=
  let d := width j
  let w := entry j
  0 < d ∧ j.bitIndices.length = 2*d ∧ den w d ≠ 0 ∧
    Exact (n+d) (den w d) (nums w d) (word j) ∧
    (∀ i : Fin (n+2*d), allowed c n z (word j i.val)) ∧
    (∀ i : Fin (n+2*d), i.val+1 < n+2*d → word j i.val < word j (i.val+1))

instance (c : ℤ) (n : ℕ) (z : ℤ) (j : ℕ) : Decidable (Trial c n z j) := by
  unfold Trial
  infer_instance

/-- Try the integers through n. A one-bit rise in precision adds exactly
one possible code to the search. The fallback is n+1. -/
def firstCode (c : ℤ) (n : ℕ) (z : ℤ) : ℕ :=
  (insert (n+1) ((range (n+1)).filter (Trial c n z))).min' (insert_nonempty _ _)

def pack (q : ℕ → ℕ) (d : ℕ) : ℕ :=
  (((List.range (2*d)).map (fun i => q i - 1)).map (fun i => 2^i)).sum

theorem represent (q : ℕ → ℕ) (hp : ∀ i, 0 < q i) (hm : StrictMono q) (d : ℕ) :
    let j := pack q d
    width j = d ∧ j.bitIndices.length = 2*d ∧ ∀ i < 2*d, entry j i = q i := by
  let w := (List.range (2*d)).map (fun i => q i - 1)
  have hs : w.SortedLT := by
    apply List.sortedLT_iff_pairwise.mpr
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j _ _ lt
    simp only [List.getElem_range]
    have := hm lt
    have := hp i
    omega
  let j := (w.map (fun i => 2^i)).sum
  have eq : j.bitIndices = w := Nat.bitIndices_sum_map_two_pow hs
  have len : j.bitIndices.length = 2*d := by simp [eq, w]
  change width j = d ∧ j.bitIndices.length = 2*d ∧ ∀ i < 2*d, entry j i = q i
  refine ⟨?_, len, ?_⟩
  · unfold width
    omega
  · intro i hi
    simp [entry, eq, w, List.getElem?_range hi, Nat.sub_add_cancel (hp i)]

noncomputable section

/-- A candidate provided by an actual recurrence reconstructs that entire
sequence, including all terms past the initially encoded ones. -/
theorem reconstruct {q : ℕ → ℕ} {j d : ℕ} {a : Fin d → ℝ} (hw : width j = d)
    (pref : ∀ i < 2*d, entry j i = q i) (det : den q d ≠ 0)
    (law : FullLaw (realOf q) d a) : word j = q := by
  obtain ⟨D, A⟩ := same_system pref
  funext i
  unfold word
  dsimp only
  rw [hw, D, A]
  have he : Exact (i+1+d) (den q d) (nums q d) q :=
    exact_of_law (by omega) (c := a) (fun n _ => law n)
  exact grow_matches (fun k hk => pref k (by omega)) det he (i+1) (by omega) i (by omega)

def Works (r : ℝ) (j : ℕ) := ∀ n, Trial (signBit r) n ⌊|r| * 2^n⌋ j

theorem encode {r : ℝ} {q : ℕ → ℕ} (pos : ∀ i, 0 < q i) (mono : StrictMono q)
    (hq : ∀ i, |r| ≤ 1 ∨ Window r (q i)) {d : ℕ} (hd : 0 < d)
    (inv : (initial (realOf q) d).det ≠ 0) {a : Fin d → ℝ} (law : FullLaw (realOf q) d a) :
    width (pack q d) = d ∧ word (pack q d) = q ∧ Works r (pack q d) := by
  have det : den q d ≠ 0 := fun e => inv ((den_cast q d).symm.trans (by rw [e, Int.cast_zero]))
  obtain ⟨hw, len, pref⟩ := represent q pos mono d
  have eq := reconstruct hw pref det law
  obtain ⟨D, A⟩ := same_system pref
  refine ⟨hw, eq, fun n => ?_⟩
  unfold Trial
  dsimp only
  rw [hw, D, A, eq]
  refine ⟨hd, len, det, exact_of_law (by omega) (c := a) (fun i _ => law i), ?_, ?_⟩
  · intro i
    exact (mask_iff r n _).mpr ((mask_limit (pos _)).mpr (hq _) n)
  · exact fun i _ => mono (Nat.lt_succ_self _)

theorem permanent {r : ℝ} (h : Special r) : ∃ j, Works r j := by
  obtain ⟨q, pos, mono, hq, rec⟩ := (survives_iff r).mp h.survives
  obtain ⟨d, hd, inv, a, law⟩ := invertible_start rec (Nat.cast_pos.mpr (pos 0))
  exact ⟨_, (encode pos mono hq hd inv law).2.2⟩

theorem Works.law {r : ℝ} {j : ℕ} (h : Works r j) :
    0 < width j ∧ ∃ a, FullLaw (realOf (word j)) (width j) a := by
  refine ⟨(h 0).1, fun k => (nums (entry j) (width j) k : ℝ) /
    (den (entry j) (width j) : ℝ), fun i => ?_⟩
  exact ((h (i+1)).2.2.2.1.law (h 0).2.2.1) i (by omega)

theorem decoded {r : ℝ} {j : ℕ} (h : Works r j) :
    (∀ i, 0 < word j i) ∧ StrictMono (word j) ∧
      (∀ i, |r| ≤ 1 ∨ Window r (word j i)) ∧ Recurrent (realOf (word j)) := by
  have all (i n : ℕ) : DigitMask r n (word j i) := by
    let N := n+i+1
    have a := (h N).2.2.2.2.1 ⟨i, by unfold N; omega⟩
    exact mask_nested r (show n ≤ N by unfold N; omega) _ ((mask_iff _ _ _).mp a)
  have pos (i) : 0 < word j i := ((mask_iff _ _ _).mpr (all i 0)).1
  refine ⟨pos, strictMono_nat_of_lt_succ (fun i => ?_),
    fun i => (mask_limit (pos i)).mp (all i), ?_⟩
  · exact (h (i+2)).2.2.2.2.2 ⟨i, by omega⟩ (by dsimp; omega)
  · obtain ⟨_, a, law⟩ := h.law
    exact ⟨⟨width j, a⟩, law⟩

theorem code_iff (r : ℝ) : Special r ↔ ∃ j, Works r j := by
  refine ⟨permanent, ?_⟩
  rintro ⟨j, h⟩
  exact Survives.special ((survives_iff r).mpr ⟨word j, decoded h⟩)

end
end SpecialNumbers.Codes
