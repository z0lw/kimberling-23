module

public import SpecialNumbers.TwinTree
public import SpecialNumbers.DoubleRatio
public import SpecialNumbers.SignGap

/-!
# All pairs of least orders at r and −r

The orders must differ by at most one. Every permissible pair occurs
on a set of dimension one in every nonempty open set of outer slopes.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set
variable {k l : ℕ} {U : Set ℝ}

theorem same_order_dimension (k : ℕ) (hk : 0 < k)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    dimH {r ∈ U | ExactOrder k r ∧ ExactOrder k (-r)} = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    rcases Nat.eq_zero_or_pos k with e|gt
    · subst k
      refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
      rw [← both_signs_ratio_dimension ho hn hu]
      apply dimH_mono
      rintro r ⟨hr,b,_,p,m⟩
      have one {s : ℝ} (h : Ratio b s) : ExactOrder 1 s := by
        refine ⟨h.atMost (by decide),?_⟩
        rintro ⟨_,_,_,d,hd,le,_⟩
        omega
      exact ⟨hr,one p,one m⟩
    · exact same_successor_dimension k gt ho hn hu

theorem reverse_order_dimension (k : ℕ) (hk : 0 < k)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    dimH {r ∈ U | ExactOrder (k+1) r ∧ ExactOrder k (-r)} = 1 := by
  let V := Neg.neg ⁻¹' U
  have vo : IsOpen V := ho.preimage continuous_neg
  have vn : V.Nonempty := by
    obtain ⟨r,hr⟩ := hn
    exact ⟨-r,by simpa [V]⟩
  have vu : ∀ r ∈ V, 1 < |r| := fun r hr => by simpa using hu (-r) hr
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  rw [← opposite_order_dimension k hk vo vn vu, ← isometry_neg.dimH_image]
  apply dimH_mono
  rintro _ ⟨r,⟨hr,left,right⟩,rfl⟩
  exact ⟨hr,right,by simpa using left⟩

theorem pair_constraints {r : ℝ} (a : ExactOrder k r) (b : ExactOrder l (-r)) :
    k ≤ l+1 ∧ l ≤ k+1 := by
  constructor
  · by_contra! lt
    have h : AtMost (l+1) r := by simpa using b.1.neg
    exact a.2 (h.mono (by omega))
  · by_contra! lt
    exact b.2 (a.1.neg.mono (by omega))

theorem sign_pair_dimension (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    dimH {r ∈ U | ExactOrder k r ∧ ExactOrder l (-r)} =
      if k ≤ l+1 ∧ l ≤ k+1 then 1 else 0 := by
  split
  · rcases (show k = l ∨ l = k+1 ∨ k = l+1 by omega) with eq|eq|eq
    · subst l
      exact same_order_dimension k hk ho hn hu
    · subst l
      exact opposite_order_dimension k hk ho hn hu
    · subst k
      exact reverse_order_dimension l hl ho hn hu
  · rename_i bad
    have emp : {r ∈ U | ExactOrder k r ∧ ExactOrder l (-r)} = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => bad (pair_constraints h.2.1 h.2.2))
    simp [emp]

theorem sign_pair_iff (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    (∃ r ∈ U, ExactOrder k r ∧ ExactOrder l (-r)) ↔ k ≤ l+1 ∧ l ≤ k+1 := by
  constructor
  · rintro ⟨_,_,a,b⟩
    exact pair_constraints a b
  intro h
  by_contra! bad
  have emp : {r ∈ U | ExactOrder k r ∧ ExactOrder l (-r)} = ∅ :=
    eq_empty_of_forall_notMem fun r hr => bad r hr.1 hr.2.1 hr.2.2
  have z := sign_pair_dimension k l hk hl ho hn hu
  simp [emp,h] at z

end SpecialNumbers
end
