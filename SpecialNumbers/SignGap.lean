module

public import SpecialNumbers.Opposite

/-!
# A full-dimensional asymmetry of the least order

The admissible slopes are invariant under negation. The possible
increase of one in the order is attained in every open set of outer
slopes and at every positive order.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set Layers

theorem exact_of_reflection {r : ℝ} {k : ℕ} (hk : 0 < k)
    (h : AtMost k r) (no : ¬ AtMost k (-r)) : ExactOrder k r ∧ ExactOrder (k+1) (-r) := by
  exact ⟨⟨h,fun lower => no (lower.neg.mono (by omega))⟩,
    h.neg,by simpa using no⟩

theorem Layers.Scene.opposite_tree {k M : ℕ} {U : Set ℝ}
    (g : Scene k U) (br : g.Branches M) (H : ℕ) :
    ∃ T : g.toGrid.Tree H M, ∀ y : ℕ → Fin M, ∀ t : ℝ,
      (∀ i, t ∈ g.cell i (T.follow g.root y i)) →
        ExactOrder k (slope t) ∧ ExactOrder (k+1) (-slope t) := by
  obtain ⟨f,surj⟩ := low_list (k := k+1) (by have := g.hk; omega)
  choose pick after kills using fun i N => g.oppose_word (f i) N
  let P := Grid.run H pick
  have sep (i) : (P i).late + (H+2) ≤ (P (i+1)).early := by
    unfold P
    rw [Grid.run]
    exact after _ _
  let S : g.toGrid.Schedule H := ⟨P,sep⟩
  obtain ⟨T, ok⟩ := S.tree br
  refine ⟨T,fun y t path => exact_of_reflection g.hk
    (g.upper (path 0) (l := 0) (fun n _ => ⟨_,path n⟩)) ?_⟩
  intro h
  have neg : slope (-t) = -slope t := by simp [slope]
  rw [← neg] at h
  obtain ⟨v,hv,hit⟩ := from_order
    (show 1 < |slope (-t)| by rw [neg,abs_neg]; exact g.outer (path 0)) h
  obtain ⟨i, eq⟩ := surj ⟨v,hv⟩
  have killed : ∃ j, g.Opposes (P i) (v j) := by
    have et : v = (f i).val := (congrArg Subtype.val eq).symm
    rw [et]
    unfold P
    cases i <;> rw [Grid.run] <;> exact kills _ _
  obtain ⟨j,u,bad,switch⟩ := killed
  have miss := switch t (path 0) (T.excluded (ok i) bad path)
  have good := hit j
  rw [abs_neg] at good
  exact good.not_ge miss

theorem opposite_order_dimension (k : ℕ) (hk : 0 < k)
    {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    dimH {r ∈ U | ExactOrder k r ∧ ExactOrder (k+1) (-r)} = 1 :=
  tree_dimension k hk ho hn hu (P := fun r => ExactOrder k r ∧ ExactOrder (k+1) (-r))
    (fun g _ H br => g.opposite_tree br H)

theorem opposite_order_in_every_open (k : ℕ) (hk : 0 < k)
    {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    ∃ r ∈ U, ExactOrder k r ∧ ExactOrder (k+1) (-r) := by
  by_contra! bad
  have eq : {r ∈ U | ExactOrder k r ∧ ExactOrder (k+1) (-r)} = ∅ :=
    eq_empty_of_forall_notMem fun r h => bad r h.1 h.2.1 h.2.2
  have h := opposite_order_dimension k hk ho hn hu
  simp [eq] at h

end SpecialNumbers
end
