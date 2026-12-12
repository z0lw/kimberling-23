module

public import SpecialNumbers.Prefix
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A countable union of closed sets

Integer recurrences and their finite initial data supply a countable family
of possible increasing words. Retaining both endpoints of each individual
window gives closed sets without changing their union.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Set

def words : Set (ℕ → ℕ) :=
  {q | (∀ i, 0 < q i) ∧ StrictMono q ∧ Recurrent (fun i => (q i : ℝ))}

private abbrev Codes := Σ d : ℕ, (Fin d → ℤ) × (Fin d → ℤ)

private def decode (c : Codes) (i : ℕ) : ℕ :=
  let E : LinearRecurrence ℤ := ⟨c.1, c.2.1⟩
  (E.mkSol c.2.2 i).toNat

theorem words_countable : words.Countable := by
  refine (countable_range decode).mono ?_
  rintro q ⟨_, _, hr⟩
  let u := fun n => (q n : ℤ)
  obtain ⟨E, hE⟩ := (integer_recurrence_iff u).mpr (by simpa [u] using hr)
  let v := fun i : Fin E.order => u i
  have e := E.eq_mk_of_is_sol_of_eq_init (init := v) hE (fun _ => rfl)
  refine ⟨⟨E.order, E.coeffs, v⟩, ?_⟩
  funext n
  change (E.mkSol v n).toNat = q n
  rw [← e]
  exact Int.toNat_natCast _

def letter (q : ℕ) : Set ℝ := {r | |r| ≤ 1 ∨ Window r q}

private def closedRange (q m : ℕ) (c : ℝ) : Set ℝ :=
  {r | (q : ℝ) ≤ m * |r| + c ∧ (m : ℝ) * |r| + c ≤ (q : ℝ) + 1}

private theorem closedRange_closed (q m : ℕ) (c : ℝ) : IsClosed (closedRange q m c) := by
  have cont : Continuous (fun r : ℝ => (m : ℝ)*|r|+c) :=
    (continuous_const.mul continuous_abs).add continuous_const
  exact (isClosed_le continuous_const cont).inter (isClosed_le cont continuous_const)

theorem letter_closed (q : ℕ) : IsClosed (letter q) := by
  let L := fun m : ℕ =>
    (Ici (0:ℝ) ∩ closedRange q m 0) ∪ (Iic (0:ℝ) ∩ closedRange q m 1)
  have e : letter q =
      {r : ℝ | |r| ≤ 1} ∪ ⋃ m ∈ Finset.Icc 1 q, L m := by
    ext r
    simp only [letter, Window, shift, mem_ofPred, mem_union, mem_iUnion, L,
      mem_inter_iff, mem_Ici, mem_Iic, closedRange]
    rcases lt_trichotomy r 0 with h | h | h
    · simp [h, h.le, not_le.mpr h, and_left_comm, and_comm, and_assoc]
    · simp [h]
    · simp [not_lt.mpr h.le, h.le, not_le.mpr h, and_left_comm, and_comm, and_assoc]
  rw [e]
  refine (isClosed_le continuous_abs continuous_const).union
    (isClosed_biUnion_finset (fun m _ => ?_))
  exact (isClosed_Ici.inter (closedRange_closed _ _ _)).union
    (isClosed_Iic.inter (closedRange_closed _ _ _))

def piece (q : ℕ → ℕ) : Set ℝ := ⋂ i, letter (q i)

theorem piece_closed (q : ℕ → ℕ) : IsClosed (piece q) :=
  isClosed_iInter fun _ => letter_closed _

theorem member_piece {q : ℕ → ℕ} {r : ℝ} :
    r ∈ piece q ↔ ∀ i, |r| ≤ 1 ∨ Window r (q i) := mem_iInter

theorem special_union : {r : ℝ | Special r} = ⋃ q : words, piece q.val := by
  ext r
  rw [mem_ofPred, mem_iUnion]
  constructor
  · intro h
    obtain ⟨q, hp, hm, hw, hr⟩ := (survives_iff r).mp h.survives
    exact ⟨⟨q, hp, hm, hr⟩, member_piece.mpr hw⟩
  · rintro ⟨⟨q, hp, hm, hr⟩, hw⟩
    exact Survives.special ((survives_iff r).mpr ⟨q, hp, hm, member_piece.mp hw, hr⟩)

/-- An explicit F-sigma statement using a natural-number index. -/
theorem special_closed_union :
    ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ {r : ℝ | Special r} = ⋃ n, F n := by
  let : Countable words := words_countable.to_subtype
  have g : IsGδ {r : ℝ | Special r}ᶜ := by
    rw [special_union, compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun q => (piece_closed q.val).isOpen_compl
  obtain ⟨U, hu, he⟩ := g.eq_iInter_nat
  refine ⟨fun n => (U n)ᶜ, fun n => (hu n).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← he, compl_compl]

end SpecialNumbers
end
