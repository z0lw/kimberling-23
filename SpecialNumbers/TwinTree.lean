module

public import SpecialNumbers.Translated

/-!
# Equal least orders at the two signs, above order one

The three translated tests exclude lower-order candidates at both
slopes. The schedule and dimension bound are the same as for one sign.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Layers

namespace Layers.Scene
variable {k : ℕ} {U : Set ℝ} (g : Scene k U 2)

theorem lower_both {x : ℝ} (hx : x ∈ g.cell 0 g.root)
    (kill : ∀ v : boundedWords k, ∀ j : Fin 3, ∃ i,
      g.T < Int.fract (((v.val i:ℝ)+(1-j.val))*x)) :
    ¬ AtMost k (slope x) ∧ ¬ AtMost k (-slope x) := by
  constructor
  · intro h
    obtain ⟨v,hv,hit⟩ := from_order (g.outer hx) h
    obtain ⟨i,hi⟩ := kill ⟨v,hv⟩ 1
    norm_num at hi
    exact hi.not_ge ((hit i).trans (g.abs_lt hx)).le
  · intro h
    have neg : slope (-x) = -slope x := by simp [slope]
    rw [← neg] at h
    obtain ⟨v,hv,hit⟩ := from_order
      (show 1 < |slope (-x)| by rw [neg,abs_neg]; exact g.outer hx) h
    obtain ⟨j,eq⟩ : ∃ j : Fin 3, (1-(j.val:ℝ))*x = |x| := by
      rcases le_total 0 x with pos | nonpos
      · exact ⟨0,by simp [abs_of_nonneg pos]⟩
      · exact ⟨2,by norm_num [abs_of_nonpos nonpos]⟩
    obtain ⟨i,hi⟩ := kill ⟨v,hv⟩ j
    rw [add_mul,eq] at hi
    have good := hit i
    rw [abs_neg] at good
    exact hi.not_ge ((reflected_arc ((g.abs_lt hx).trans g.t1) good).trans (g.abs_lt hx).le)

theorem twin_tree {M : ℕ} (br : g.Branches M) (H : ℕ) :
    ∃ T : g.toGrid.Tree H M, ∀ y : ℕ → Fin M, ∀ t : ℝ,
      (∀ i, t ∈ g.cell i (T.follow g.root y i)) →
        ExactOrder (k+1) (slope t) ∧ ExactOrder (k+1) (-slope t) := by
  obtain ⟨list,_⟩ := low_list (k := k+1) (by have := g.hk; omega)
  let : Nonempty (boundedWords k) := ⟨list 0⟩
  let : Countable (boundedWords k) := (words_countable.mono sub_words).to_subtype
  obtain ⟨f,surj⟩ := exists_surjective_nat (↥(boundedWords k) × Fin 3)
  choose pick after kills using fun i N => g.translated_plan (f i).1 (f i).2 N
  let P := Grid.run H pick
  have sep (i) : (P i).late + (H+2) ≤ (P (i+1)).early := by
    unfold P
    rw [Grid.run]
    exact after _ _
  let S : g.toGrid.Schedule H := ⟨P,sep⟩
  obtain ⟨T, ok⟩ := S.tree br
  refine ⟨T,fun y t path => ?_⟩
  obtain ⟨a,b⟩ := g.twins_upper (path 0) (fun i => ⟨_,path i⟩)
  have killed (i) : ∃ j, g.Blocks (P i) (((f i).1.val j:ℝ)+(1-(f i).2.val)) := by
    unfold P
    cases i <;> rw [Grid.run] <;> exact kills _ _
  have lower := g.lower_both (path 0) (fun v j => by
    obtain ⟨i,eq⟩ := surj (v,j)
    have remove := killed i
    rw [eq] at remove
    obtain ⟨l,h⟩ := remove
    exact ⟨l,h T (ok i) y t path⟩)
  exact ⟨⟨a,lower.1⟩,⟨b,lower.2⟩⟩

end Layers.Scene

theorem same_successor_dimension (k : ℕ) (hk : 0 < k)
    {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    dimH {r ∈ U | ExactOrder (k+1) r ∧ ExactOrder (k+1) (-r)} = 1 :=
  offset_dimension k hk (o := 2) le_rfl ho hn hu
    (P := fun r => ExactOrder (k+1) r ∧ ExactOrder (k+1) (-r))
    (fun g _ H br => g.twin_tree br.branches H)

end SpecialNumbers
end
