module

public import SpecialNumbers.Order

/-!
# Reflection of the slope

Away from integral multiples reflection acts by u ↦ −u−1. The added
constant costs at most one order. At every rational slope both signs
already admit geometric sequences.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Finset Fast

theorem Fast.FullLaw.affine {d : ℕ} {c : Fin d → ℝ} {u : ℕ → ℝ}
    (law : FullLaw u d c) (a b : ℝ) :
    ∃ e, FullLaw (fun i => a * u i + b) (d+1) e := by
  let v := fun i => a * u i + b
  let s : Fin (d+1) → ℝ := Fin.cons 0 c
  let t : Fin (d+1) → ℝ := Fin.snoc (α := fun _ => ℝ) c (-1)
  have val (i) : ∑ j, c j * v (i+j.val) = a * u (i+d) + ∑ j, c j * b := by
    rw [law, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold v; ring
  refine ⟨fun j => s j - t j, fun i => ?_⟩
  change v (i+(d+1)) = ∑ j, (s j - t j) * v (i+j.val)
  simp only [sub_mul, sum_sub_distrib]
  have left : ∑ j, s j * v (i+j.val) = ∑ j : Fin d, c j * v (i+1+j.val) := by
    rw [Fin.sum_univ_succ]
    simp [s, add_comm 1, add_assoc]
  have right : ∑ j, t j * v (i+j.val) = (∑ j : Fin d, c j * v (i+j.val)) - v (i+d) := by
    rw [Fin.sum_univ_castSucc]
    simp [t,sub_eq_add_neg]
  rw [left,right,val,val, show i+(d+1) = i+1+d by omega]
  unfold v
  ring

theorem beatty_neg {r : ℝ} (irr : ¬ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (m:ℝ)*r = z)
    {n : ℕ} (pos : 0 < n) : beatty (-r) n = -1 * beatty r n + -1 := by
  have low : beatty r n < (n:ℝ) * r :=
    (Int.floor_le _).lt_of_ne (fun eq => irr ⟨n,pos,_,eq.symm⟩)
  have high : (n:ℝ) * r < beatty r n + 1 := Int.lt_floor_add_one _
  have fl : ⌊(n:ℝ) * -r⌋ = -⌊(n:ℝ)*r⌋ - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    unfold beatty at low high
    constructor <;> linarith
  rw [beatty,fl,beatty]
  push_cast
  ring

theorem AtMost.neg {r : ℝ} {k : ℕ} (h : AtMost k r) : AtMost (k+1) (-r) := by
  by_cases rational : ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (m:ℝ)*r = z
  · obtain ⟨m,mp,z,eq⟩ := rational
    exact (ratio_of_multiple (b := 2) (z := -z) (by decide) mp (by push_cast; rw [mul_neg,eq])).atMost
      (by omega)
  obtain ⟨f,pos,mono,d,hd,le,c,law⟩ := h
  obtain ⟨e,hf⟩ := law.affine (-1) (-1)
  have eq : (fun i => beatty (-r) (f i)) = fun i => -1 * beatty r (f i) + -1 := by
    funext i
    exact beatty_neg rational (pos i)
  exact ⟨f,pos,mono,d+1,by omega,by omega,e,by rw [eq]; exact hf⟩

theorem special_neg (r : ℝ) : Special (-r) ↔ Special r := by
  have imp (s : ℝ) (h : Special s) : Special (-s) := by
    by_cases small : |s| ≤ 1
    · exact small_special (by simpa)
    have big := lt_of_not_ge small
    obtain ⟨j,hj⟩ := Codes.permanent h
    exact ((atMost_iff_code big).mpr ⟨j,le_rfl,hj⟩).neg.special
  exact ⟨fun h => by simpa using imp (-r) h, imp r⟩

theorem AtMost.mono {k l : ℕ} {r : ℝ} (h : AtMost k r) (le : k ≤ l) : AtMost l r := by
  obtain ⟨f,pos,m,d,hd,dk,c,eq⟩ := h
  exact ⟨f,pos,m,d,hd,dk.trans le,c,eq⟩

end SpecialNumbers
end
