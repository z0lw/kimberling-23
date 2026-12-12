module

public import SpecialNumbers.Spaced

/-!
# Distance from the reference word

The bounded-ratio hypothesis gives an explicit bound on the offsets
of reference levels in any fixed-length block. Errors are measured in
the integer alphabet, before division by the slope.
-/

@[expose] public section

namespace SpecialNumbers.Layers
open Fast Finset

def Near (x y C : ℕ) : Prop := y ≤ x+C ∧ x ≤ y+C

def offsetBound (k C b : ℕ) := b * (k * (2*C+1)) + (k+2*C)

def patterns (k C b : ℕ) := ((offsetBound k C b + 1) * (2*C+1)) ^ k

def horizon (k C b : ℕ) := (patterns k C b * k + k) * (2*C+1)

variable {A k C b : ℕ} {v : ℕ → ℕ}

theorem step_lower (mv : StrictMono v) (i L : ℕ) : v i + L ≤ v (i+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have := mv (Nat.lt_succ_self (i+L))
    exact Nat.succ_le_of_lt (ih.trans_lt this)

theorem step_upper (hv : ∀ i, v (i+1) ≤ 2^b * v i) (i L : ℕ) :
    v (i+L) ≤ 2^(b*L) * v i := by
  induction L with
  | zero => simp
  | succ L ih =>
    refine (hv (i+L)).trans ((Nat.mul_le_mul_left _ ih).trans ?_)
    rw [Nat.mul_succ, Nat.add_comm (b*L), pow_add, mul_assoc]

theorem index_close (ha : 1 < A) (hk : 0 < k) {m n x y l : ℕ}
    (nx : Near x (Q A k n) C) (ny : Near y (Q A k m) C) (growth : y ≤ 2^l * x) :
    m-n ≤ l+(k+2*C) := by
  by_cases le : n ≤ m
  · let T := (A^n)^k
    have pos : 0 < T := by unfold T; positivity
    have head : x ≤ k*T+C := nx.2.trans (Nat.add_le_add_right (Q_upper ha k n) _)
    have bound : y+C ≤ 2^l * ((k+2*C) * T) := by
      calc
        y+C ≤ 2^l * (k*T+C)+C :=
          Nat.add_le_add_right (growth.trans (Nat.mul_le_mul_left _ head)) _
        _ ≤ 2^l * ((k*T+C)+C) := by
          rw [mul_add _ (k*T+C)]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _
        _ ≤ 2^l * ((k+2*C) * T) := by
          apply Nat.mul_le_mul_left
          rw [add_mul, add_assoc, ← two_mul]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
    have power : 2^(m-n) * T ≤ (A^m)^k := by
      calc
        2^(m-n) * T ≤ (A^(m-n))^k * T :=
          Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left ha _).trans
            (Nat.le_self_pow hk.ne' _))
        _ = (A^m)^k := by rw [show T = _ from rfl, ← mul_pow, ← pow_add, Nat.sub_add_cancel le]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.le_of_mul_le_mul_right _ pos
    refine power.trans ((Q_lower hk m).trans (ny.1.trans (bound.trans ?_)))
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right T (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
  · omega

theorem sampled_strict (ha : 1 < A) (mv : StrictMono v) {i j n m : ℕ} (lt : i < j)
    (nx : Near (v i) (Q A k n) C) (ny : Near (v j) (Q A k m) C)
    (gap : i+2*C < j) : n < m := by
  have g := step_lower mv i (j-i)
  rw [Nat.add_sub_of_le lt.le] at g
  by_contra! le
  have := Q_mono (k := k) ha le
  have := nx.1
  have := ny.2
  omega

theorem error_signed {x y : ℕ} (h : Near x y C) :
    (x : ℝ) = ((x+C-y : ℕ) : ℝ) - C + y := by
  have e : ((x+C-y:ℕ) : ℝ) + (y:ℝ) = (x:ℝ)+C := by
    exact_mod_cast Nat.sub_add_cancel h.1
  linarith

end SpecialNumbers.Layers
