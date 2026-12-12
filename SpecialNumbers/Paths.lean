module

public import SpecialNumbers.Schedule

/-!
# Encoding and separating paths

Each symbol in an alphabet of size M^H is expanded into H base-M
digits and placed into the free positions of a block of length H+2.
A difference is visible by the end of its own block.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Grid
open Set

namespace Tree
variable {g : Grid} {H M : ℕ} (T : g.Tree H M)

def follow (m : ℤ) (x : ℕ → Fin M) : ℕ → ℤ
  | 0 => m
  | n+1 => T.step n (follow m x n) (x n)

theorem nested (m : ℤ) (x : ℕ → Fin M) :
    Antitone (fun n => g.cell n (T.follow m x n)) := by
  apply antitone_nat_of_succ_le
  intro i
  exact T.legal i (T.follow m x i) (x i)

theorem limit (m : ℤ) (x : ℕ → Fin M) : ∃ t, ∀ i, t ∈ g.cell i (T.follow m x i) := by
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => g.cell n (T.follow m x n)) (fun i => T.nested m x (Nat.le_succ i))
    (fun n => ⟨_, g.at_left (g.sp n) _⟩) isCompact_Icc (fun _ => isClosed_Icc)
  exact ⟨t, mem_iInter.mp ht⟩

theorem excluded {P : g.Restriction} (legal : Complies T P) {v : ℝ} (hP : g.Rejects P v)
    {m : ℤ} {x : ℕ → Fin M} {t : ℝ} (ht : ∀ i, t ∈ g.cell i (T.follow m x i)) :
    g.T < Int.fract (v*t) := by
  have sub := T.nested m x P.lt
  change g.cell P.late (T.follow m x P.late) ⊆ g.cell (P.early+1) (T.follow m x (P.early+1)) at sub
  rw [follow, legal.1] at sub
  apply hP _ _ sub
  have h := ht (P.late+1)
  rwa [follow, legal.2] at h

theorem encode (mp : 0 < M) (m : ℤ) :
    ∃ f : (ℕ → Fin (M^H)) → ℕ → Fin M,
      ∀ (x y : ℕ → Fin (M^H)) (n : ℕ), x n ≠ y n →
        ∃ j ≤ (n+1)*(H+2), T.follow m (f x) j ≠ T.follow m (f y) j := by
  choose slot valid using fun n => T.free (n*(H+2))
  let E : Fin (M^H) ≃ (Fin H → Fin M) := Fintype.equivOfCardEq (by simp)
  let row (x : ℕ → Fin (M^H)) (n : ℕ) :=
    Function.extend (slot n) (E (x n)) (fun _ => (⟨0,mp⟩ : Fin M))
  let f (x : ℕ → Fin (M^H)) (i : ℕ) :=
    row x (i/(H+2)) ⟨i%(H+2), Nat.mod_lt i (by omega)⟩
  have digit (x : ℕ → Fin (M^H)) (n : ℕ) (j : Fin H) :
      f x (n*(H+2)+(slot n j).val) = E (x n) j := by
    let v := slot n j
    have lt : v.val < H+2 := v.isLt
    have eq : (n*(H+2)+v.val) / (H+2) = n := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, zero_add]
    have md : (n*(H+2)+v.val) % (H+2) = v.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
    change f x (n*(H+2)+v.val) = _
    unfold f
    rw [eq]
    have e : (⟨(n*(H+2)+v.val)%(H+2), Nat.mod_lt _ (by omega)⟩ : Fin (H+2)) = slot n j :=
      Fin.ext md
    rw [e]
    exact (slot n).injective.extend_apply _ _ _
  refine ⟨f, fun x y n diff => ?_⟩
  by_contra! same
  apply diff
  apply E.injective
  funext j
  let i := n*(H+2)+(slot n j).val
  have lt : i < (n+1)*(H+2) := by unfold i; rw [Nat.succ_mul]; omega
  have e := same (i+1) lt
  rw [follow, follow, same i lt.le] at e
  have equal : f x i = f y i := valid n j _ e
  rw [← digit, ← digit]
  exact equal

end Tree
end SpecialNumbers.Layers.Grid
end
