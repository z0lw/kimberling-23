module

public import SpecialNumbers.ExactTree
public import SpecialNumbers.Size

/-!
# Every least order is necessary on a set of full dimension

For each k>0 and either sign, the set with least order exactly k has
Hausdorff dimension one in every nonempty open set of outer slopes. It
is nonetheless meagre and null there. No assumption on the orders of
the indices is made.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set
open scoped NNReal ENNReal

private theorem geometric_order (r : ℝ) (h : Geometric r) : ExactOrder 1 r := by
  obtain ⟨d,b,_,_,f,pos,mono,law⟩ := h
  constructor
  · refine ⟨f,pos,mono,1,by decide,le_rfl,fun _ => (b:ℝ), fun i => ?_⟩
    simp [law, pow_succ]
    ring
  · rintro ⟨_,_,_,t,ht,le,_⟩
    omega

theorem Layers.offset_dimension (k : ℕ) (hk : 0 < k) {o : ℕ} (sm : o ≤ 2) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|)
    {P : ℝ → Prop}
    (build : ∀ (g : Layers.Scene k U o) (M H : ℕ), g.Rich M →
      ∃ T : g.toGrid.Tree H M, ∀ y : ℕ → Fin M, ∀ t : ℝ,
        (∀ i, t ∈ g.cell i (T.follow g.root y i)) → P (Layers.slope t)) :
    dimH {r ∈ U | P r} = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  apply ENNReal.le_of_forall_nnreal_lt
  intro α ha
  rcases eq_or_lt_of_le (show 0 ≤ α from bot_le) with e|pos
  · simp [← e]
  have lt : (α:ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp ha)
  obtain ⟨β, ab, b1⟩ := exists_between lt
  obtain ⟨g,M,hm,he,br⟩ := Layers.Scene.abundant sm β b1 hk ho hn hu
  obtain ⟨H,hH⟩ := exists_nat_gt (2*(α:ℝ)/(β-α))
  have gap := (div_lt_iff₀ (sub_pos.mpr ab)).mp hH
  have hp : 0 < H := by
    exact Nat.cast_pos (α := ℝ) |>.mp
      ((div_nonneg (by positivity) (sub_nonneg.mpr ab.le)).trans_lt hH)
  have bound : ((g.B:ℝ)^(H+2))^(α:ℝ) ≤ ((M^H:ℕ):ℝ) := by
    rw [← Real.rpow_natCast_mul g.bp.le, Nat.cast_pow]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le g.big.le
      (show ((↑(H+2:ℕ)):ℝ)*(α:ℝ) ≤ β*(H:ℝ) by push_cast; linarith)) ?_
    rw [Real.rpow_mul_natCast g.bp.le]
    exact pow_le_pow_left₀ (Real.rpow_nonneg g.bp.le _) he H
  obtain ⟨T,good⟩ := build g M H br
  obtain ⟨f,C,cp,hit,sep⟩ := g.separated_of_tree (P := P) (zero_lt_one.trans hm) T good
  exact (Coding.separated_dimension (f := f) (D := C)
    (fun {x y n} _ h => sep x y n h) cp (pow_pos g.bp _)
    (one_lt_pow₀ hm hp.ne') pos bound).trans (dimH_mono (range_subset_iff.mpr hit))

theorem Layers.tree_dimension (k : ℕ) (hk : 0 < k) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|)
    {P : ℝ → Prop}
    (build : ∀ (g : Layers.Scene k U) (M H : ℕ), g.Branches M →
      ∃ T : g.toGrid.Tree H M, ∀ y : ℕ → Fin M, ∀ t : ℝ,
        (∀ i, t ∈ g.cell i (T.follow g.root y i)) → P (Layers.slope t)) :
    dimH {r ∈ U | P r} = 1 :=
  offset_dimension k hk (o := 0) (by decide) ho hn hu (P := P)
    (fun g M H h => build g M H h.branches)

theorem exact_order_dimension (k : ℕ) (hk : 0 < k) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    dimH {r ∈ U | ExactOrder k r} = 1 := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ k from hk) with e|gt
  · subst k
    refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
    rw [← geometric_dimension ho hn hu]
    exact dimH_mono (fun r h => ⟨h.1, geometric_order r h.2⟩)
  exact Layers.tree_dimension k hk ho hn hu (P := ExactOrder k)
    (fun g _ H br => g.exact_tree gt br H)

theorem exact_order_in_every_open (k : ℕ) (hk : 0 < k) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    ∃ r ∈ U, ExactOrder k r := by
  by_contra! bad
  have e : {r ∈ U | ExactOrder k r} = ∅ := eq_empty_of_forall_notMem fun r h => bad r h.1 h.2
  have h := exact_order_dimension k hk ho hn hu
  simp [e] at h

end SpecialNumbers
end
