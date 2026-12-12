module

public import SpecialNumbers.Phase

/-!
# Separating pairs of selected transitions

A spacing of H+2 between consecutive pairs guarantees at least H free
transitions in every block of length H+2, irrespective of how far apart
the two selections within a pair have to be.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set

private theorem slots (H n a b : ℕ) :
    ∃ f : Fin H ↪ Fin (H+2), ∀ i, n+(f i).val ≠ a ∧ n+(f i).val ≠ b := by
  let bad (i : Fin (H+2)) := n+i.val = a ∨ n+i.val = b
  let x := Finset.univ.filter bad
  have le : x.card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (t := {a,b})
      (fun i : Fin (H+2) => n+i.val) ?_ ?_) Finset.card_le_two
    · intro i hi
      have e := (Finset.mem_filter.mp hi).2
      simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using e
    · intro i _ j _ e
      exact Fin.ext (Nat.add_left_cancel e)
  let y := Finset.univ.filter (fun i => ¬ bad i)
  have ge : Fintype.card (Fin H) ≤ Fintype.card y := by
    have card : x.card + y.card = H+2 :=
      (Finset.card_filter_add_card_filter_not bad).trans (by simp)
    rw [Fintype.card_coe,Fintype.card_fin]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le ge
  refine ⟨g.trans (Function.Embedding.subtype (· ∈ y)), fun i => ?_⟩
  exact not_or.mp (Finset.mem_filter.mp (g i).property).2

namespace Grid

structure Schedule (g : Grid) (H : ℕ) where
  P : ℕ → g.Restriction
  sep : ∀ i, (P i).late + (H+2) ≤ (P (i+1)).early

variable {g : Grid} {H M : ℕ}

def run (H : ℕ) (choose : ℕ → ℕ → g.Restriction) : ℕ → g.Restriction
  | 0 => choose 0 0
  | i+1 => choose (i+1) ((run H choose i).late+(H+2))

namespace Schedule
variable (S : g.Schedule H)

theorem inc : StrictMono (fun i => (S.P i).late) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact lt_trans (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega)) (S.sep i)) (S.P (i+1)).lt

theorem gap {i j : ℕ} (lt : i < j) :
    (S.P i).late + (H+2) ≤ (S.P j).early := by
  cases j with
  | zero => omega
  | succ j =>
    have h : (S.P i).late ≤ (S.P j).late := S.inc.monotone (by omega)
    exact (Nat.add_le_add_right h _).trans (S.sep j)

theorem exists_stage (n : ℕ) : ∃ i, n ≤ (S.P i).late := ⟨n, S.inc.id_le n⟩

def stage (n : ℕ) : ℕ := Nat.find (S.exists_stage n)

theorem stage_le {n i : ℕ} (le : n ≤ (S.P i).late) : S.stage n ≤ i :=
  Nat.find_min' (S.exists_stage n) le

theorem le_late (n : ℕ) : n ≤ (S.P (S.stage n)).late := Nat.find_spec (S.exists_stage n)

theorem stage_mono : Monotone S.stage :=
  fun _ n h => S.stage_le (h.trans (S.le_late n))

theorem at_stage {n i : ℕ} (lo : (S.P i).early ≤ n) (hi : n ≤ (S.P i).late) :
    S.stage n = i := by
  refine le_antisymm (S.stage_le hi) (le_of_not_gt fun lt => ?_)
  have := S.gap lt
  have := S.le_late n
  omega

def Free (n : ℕ) : Prop :=
  n ≠ (S.P (S.stage n)).early ∧ n ≠ (S.P (S.stage n)).late

theorem free_slots (n : ℕ) :
    ∃ f : Fin H ↪ Fin (H+2), ∀ i, S.Free (n+(f i).val) := by
  obtain ⟨f,hf⟩ := slots H n (S.P (S.stage n)).early (S.P (S.stage n)).late
  refine ⟨f, fun i => ?_⟩
  unfold Free
  rcases (S.stage_mono (Nat.le_add_right n (f i).val)).eq_or_lt with eq|lt
  · rw [← eq]
    exact hf i
  · have := S.gap lt
    have := S.le_late n
    have := (S.P (S.stage (n+(f i).val))).lt
    omega

end Schedule

/-- A system of always legal choices with H free transitions per block. -/
structure Tree (g : Grid) (H M : ℕ) where
  step : ℕ → ℤ → Fin M → ℤ
  legal : ∀ n m d, g.link n m (step n m d)
  free : ∀ n, ∃ f : Fin H ↪ Fin (H+2), ∀ i m, Function.Injective (step (n+(f i).val) m)

def Complies (T : g.Tree H M) (P : g.Restriction) : Prop :=
  (∀ z d, T.step P.early z d = P.first z) ∧ (∀ z d, T.step P.late z d = P.last z)

theorem Schedule.tree (S : g.Schedule H) (br : g.Branches M) :
    ∃ T : g.Tree H M, ∀ i, Complies T (S.P i) := by
  choose f inj valid using br
  let rule (n : ℕ) (z : ℤ) (d : Fin M) :=
    let P := S.P (S.stage n)
    if n = P.early then P.first z else if n = P.late then P.last z else f n z d
  have legal (n z d) : g.link n z (rule n z d) := by
    unfold rule
    dsimp only
    split
    · rename_i e
      nth_rw 1 [e]
      exact (S.P (S.stage n)).first_ok z
    · split
      · rename_i e
        nth_rw 1 [e]
        exact (S.P (S.stage n)).last_ok z
      · exact valid n z d
  have free (n) : ∃ h : Fin H ↪ Fin (H+2), ∀ i m, Function.Injective (rule (n+(h i).val) m) := by
    obtain ⟨h, hh⟩ := S.free_slots n
    refine ⟨h, fun i m => ?_⟩
    simpa only [rule, ite_eq_right (hh i).1, ite_eq_right (hh i).2] using inj (n+(h i).val) m
  refine ⟨⟨rule,legal,free⟩, fun i => ?_⟩
  have left := S.at_stage (i := i) le_rfl (S.P i).lt.le
  have right := S.at_stage (i := i) (S.P i).lt.le le_rfl
  change (∀ z d, rule (S.P i).early z d = _) ∧ (∀ z d, rule (S.P i).late z d = _)
  simp [rule, left, right, (S.P i).lt.ne']

end Grid
end SpecialNumbers.Layers
end
