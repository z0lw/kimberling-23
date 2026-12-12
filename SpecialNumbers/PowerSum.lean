module

public import SpecialNumbers.Order
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The reference words for the least-order layers

Use Q(n) = A^n + A^(2n) + ... + A^(kn). Its k summands satisfy a
common order-k law. The dominant exponential is bounded on both sides
uniformly in k at all positive levels.
-/

@[expose] public section

namespace SpecialNumbers.Layers
open Matrix Finset Fast

def Q (A k n : ℕ) : ℕ := ∑ j : Fin k, (A^n)^(j.val+1)

noncomputable section
variable {A k : ℕ}

theorem Q_mono (ha : 1 < A) : Monotone (Q A k) := by
  intro m n h
  exact sum_le_sum (fun j _ =>
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega : 0 < A) h) (j.val+1))

theorem Q_strict (ha : 1 < A) (hk : 0 < k) : StrictMono (Q A k) := by
  intro m n h
  let j : Fin k := ⟨0, hk⟩
  exact sum_lt_sum (fun i _ =>
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega : 0 < A) h.le) (i.val+1))
    ⟨j, mem_univ j, by simp [j, Nat.pow_lt_pow_right ha h]⟩

theorem Q_lower (hk : 0 < k) (n : ℕ) : (A^n)^k ≤ Q A k n := by
  let j : Fin k := ⟨k-1, by omega⟩
  have e : j.val+1 = k := by dsimp [j]; omega
  exact (congrArg ((A^n)^·) e.symm).le.trans
    (single_le_sum (f := fun i : Fin k => (A^n)^(i.val+1)) (fun _ _ => Nat.zero_le _)
      (mem_univ j))

theorem Q_upper (ha : 1 < A) (k n : ℕ) : Q A k n ≤ k * (A^n)^k := by
  have h : 0 < A^n := pow_pos (by omega) _
  simpa [Q] using sum_le_card_nsmul univ (fun j : Fin k => (A^n)^(j.val+1))
    ((A^n)^k) (fun j _ => Nat.pow_le_pow_right h j.isLt)

theorem Q_tight (ha : 1 < A) (k : ℕ) {n : ℕ} (hn : 0 < n) : Q A k n + 2 ≤ 2 * (A^n)^k := by
  have big : 2 ≤ A^n := ha.trans_le (Nat.le_self_pow (by omega : n ≠ 0) A)
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    have suc : Q A (k+1) n = Q A k n + (A^n)^(k+1) := by
      simp [Q, Fin.sum_univ_castSucc]
    have le : 2 * (A^n)^k ≤ (A^n)^(k+1) := by
      rw [pow_succ', mul_comm 2]
      simpa [mul_comm] using Nat.mul_le_mul_right ((A^n)^k) big
    rw [suc]
    omega

theorem Q_pos (ha : 1 < A) (hk : 0 < k) (n : ℕ) : 0 < Q A k n :=
  lt_of_lt_of_le (pow_pos (pow_pos (by omega : 0 < A) _) _) (Q_lower hk n)

theorem Q_geom (A k n : ℕ) :
    (Q A k n : ℝ) = ∑ j : Fin k, ((A:ℝ)^(j.val+1))^n := by
  unfold Q
  push_cast
  exact sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm n]

theorem Q_law (ha : 1 < A) (k : ℕ) :
    ∃ a : Fin k → ℝ, ∀ N, FullLaw (fun i => (Q A k (N+i) : ℝ)) k a := by
  let x : Fin k → ℝ := fun j => (A:ℝ)^(j.val+1)
  have inj : Function.Injective x := by
    intro i j h
    have e : A^(i.val+1) = A^(j.val+1) := by unfold x at h; exact_mod_cast h
    exact Fin.ext (by have := (Nat.pow_le_pow_iff_right ha).mp e.le
                      have := (Nat.pow_le_pow_iff_right ha).mp e.ge
                      omega)
  let V := vandermonde x
  let b := fun j => x j ^ k
  let a := V⁻¹ *ᵥ b
  have inv : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr inj)
  have eq : V *ᵥ a = b := by
    unfold a
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ inv, Matrix.one_mulVec]
  have row (j : Fin k) : x j ^ k = ∑ i : Fin k, x j ^ i.val * a i := by
    have h := (congrFun eq j).symm
    simpa [V, b, Matrix.mulVec, dotProduct] using h
  refine ⟨a, fun N n => ?_⟩
  simp_rw [Q_geom, Finset.mul_sum]
  rw [sum_comm (f := fun i j => a i * x j ^ (N+(n+i.val)))]
  refine sum_congr rfl fun j _ => ?_
  change x j ^ (N+(n+k)) = ∑ i, a i * x j ^ (N+(n+i.val))
  simp_rw [← Nat.add_assoc]
  rw [pow_add, row, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

theorem Q_witness {r : ℝ} (hr : 1 < |r|) (ha : 1 < A) (hk : 0 < k) (N : ℕ)
    (hit : ∀ n ≥ N, Int.fract (-(Q A k n:ℝ) * r⁻¹) < |r⁻¹|) : AtMost k r := by
  obtain ⟨a, law⟩ := Q_law ha k
  choose f pos eq using fun i =>
    (occurs_iff_arc hr (Q_pos ha hk (N+i))).mpr (hit (N+i) (by omega))
  have mon : StrictMono (fun i => Q A k (N+i)) :=
    fun _ _ lt => Q_strict ha hk (Nat.add_lt_add_left lt N)
  refine ⟨f, pos, indices_increase hr eq mon, k, hk, le_rfl, a, ?_⟩
  rw [funext eq]
  exact (law N).times _

end
end SpecialNumbers.Layers
