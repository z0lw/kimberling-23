module

public import SpecialNumbers.Order
public import SpecialNumbers.Completeness

/-!
# The digit test and descriptive complexity at every order bound

One extra filter on the number of set bits suffices. A single continuous
reduction works simultaneously at all the positive order bounds.
-/

@[expose] public section

namespace SpecialNumbers
open Set Streams
namespace Codes
open Finset

def byOrder (k : ℕ) (c : ℤ) (n : ℕ) (z : ℤ) : ℕ :=
  (insert (n+1) ((range (n+1)).filter (fun j => width j ≤ k ∧ Trial c n z j))).min'
    (insert_nonempty _ _)

noncomputable section
def chosen (k : ℕ) (r : ℝ) (n : ℕ) := byOrder k (signBit r) n ⌊|r| * 2^n⌋

variable {k : ℕ} {r : ℝ}

theorem chosen_le (k : ℕ) (r : ℝ) (n : ℕ) : chosen k r n ≤ n+1 :=
  min'_le _ _ (mem_insert_self _ _)

theorem chosen_le_code {n j : ℕ} (fit : width j ≤ k) (hit : atLevel r n j) :
    chosen k r n ≤ j := by
  by_cases small : j < n+1
  · exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr small, fit, hit⟩))
  · exact (chosen_le k r n).trans (not_lt.mp small)

theorem chosen_passes {n : ℕ} (le : chosen k r n ≤ n) :
    width (chosen k r n) ≤ k ∧ atLevel r n (chosen k r n) := by
  have mem : chosen k r n ∈ insert (n+1) ((range (n+1)).filter
      (fun j => width j ≤ k ∧ Trial (signBit r) n ⌊|r| * 2^n⌋ j)) :=
    min'_mem _ (insert_nonempty _ _)
  exact (mem_filter.mp ((mem_insert.mp mem).resolve_left (by omega))).2

theorem chosen_monotone (k : ℕ) (r : ℝ) : Monotone (chosen k r) := by
  intro m n le
  by_cases small : chosen k r n ≤ n
  · obtain ⟨fit, hit⟩ := chosen_passes small
    exact chosen_le_code fit (earlier le hit)
  · exact (chosen_le k r m).trans (by omega)

theorem bounded_answer (k : ℕ) (hr : 1 < |r|) :
    AtMost k r ↔ ∃ m, ∀ n ≥ m, byOrder k (signBit r) n ⌊|r| * 2^n⌋ =
      byOrder k (signBit r) m ⌊|r| * 2^m⌋ := by
  change AtMost k r ↔ ∃ m, ∀ n ≥ m, chosen k r n = chosen k r m
  rw [atMost_iff_code hr]
  constructor
  · rintro ⟨j, fit, hit⟩
    exact (monotone_stabilizes_iff (chosen_monotone k r)).mp
      ⟨j, fun n => chosen_le_code fit (hit n)⟩
  · rintro ⟨m, e⟩
    have passes (n : ℕ) : width (chosen k r m) ≤ k ∧ atLevel r n (chosen k r m) := by
      let t := m+n+chosen k r m
      have big : m ≤ t := by unfold t; omega
      have small : chosen k r t ≤ t := by rw [e t big]; unfold t; omega
      have h := chosen_passes small
      rw [e t big] at h
      exact ⟨h.1, earlier (show n ≤ t by unfold t; omega) h.2⟩
    exact ⟨chosen k r m, (passes 0).1, fun n => (passes n).2⟩

end
end Codes

noncomputable section

theorem bounded_closed_union (k : ℕ) :
    ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧
      ∀ r, 1 < |r| → (AtMost k r ↔ r ∈ ⋃ n, F n) := by
  have sub : boundedWords k ⊆ words := by
    rintro q ⟨pos, mono, d, _, _, a, law⟩
    exact ⟨pos, mono, ⟨d, a⟩, law⟩
  let : Countable (boundedWords k) := (words_countable.mono sub).to_subtype
  let A : Set ℝ := ⋃ q : boundedWords k, piece q.val
  have g : IsGδ Aᶜ := by
    rw [show A = _ from rfl, compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun q => (piece_closed q.val).isOpen_compl
  obtain ⟨U, hu, he⟩ := g.eq_iInter_nat
  refine ⟨fun n => (U n)ᶜ, fun n => (hu n).isClosed_compl, fun r hr => ?_⟩
  rw [← compl_iInter, ← he, compl_compl, atMost_iff_words hr]
  exact ⟨fun ⟨q,hq,h⟩ => mem_iUnion.mpr ⟨⟨q,hq⟩, h⟩,
    fun h => by obtain ⟨q,hq⟩ := mem_iUnion.mp h; exact ⟨q.val, q.property, hq⟩⟩

theorem bounded_complete {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) (F : ℕ → Set Bits) (hc : ∀ j, IsClosed (F j)) :
    ∃ f : Bits → ℝ, Continuous f ∧ (∀ x, f x ∈ U) ∧ (∀ x, Liouville (f x)) ∧
      ∀ k : ℕ, 0 < k → ∀ x, AtMost k (f x) ↔ x ∈ ⋃ j, F j := by
  obtain ⟨r, hr⟩ := hn
  obtain ⟨b, hb⟩ := exists_nat_gt |r|
  have big : 1 < b := by exact_mod_cast (hu _ hr).trans hb
  let V := U ∩ {t : ℝ | |t| < (b:ℝ)}
  have o : IsOpen V := ho.inter (isOpen_lt continuous_abs continuous_const)
  obtain ⟨f, cf, vf, lf, ef⟩ := fixed_ratio_complete big o ⟨r, hr, hb⟩
    (fun t ht => hu t ht.1) (fun _ ht => ht.2) F hc
  refine ⟨f, cf, fun x => (vf x).1, lf, fun k hk x => ?_⟩
  exact ⟨fun h => (ef x).2.mp h.special, fun h => ((ef x).1.mpr h).atMost hk⟩

end
end SpecialNumbers
