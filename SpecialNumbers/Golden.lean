module

public import SpecialNumbers.Order
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Two infinite, explicit code certificates

At φ and -φ, the codes 1048709 and 4211288 work for every precision.
None of the infinite assertions is inferred from a finite run.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Golden
open Nat Fast Codes

def phi : ℝ := (1 + Real.sqrt 5) / 2
def plus (i : ℕ) : ℕ := fib (2*i+2)
def minus (i : ℕ) : ℕ := fib (i+3) + 2

theorem quadratic : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem bounds : 3 / 2 < phi ∧ phi < 2 := by
  unfold phi
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
    Real.sqrt_nonneg 5]

theorem error (n : ℕ) : (fib n : ℝ) * phi - fib (n+1) = -(1-phi)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← neg_mul, ← ih, show n+1+1 = n+2 by omega, fib_add_two]
    push_cast
    linear_combination (fib n:ℝ) * quadratic

theorem plus_floor (i : ℕ) : ⌊(fib (2*i+1):ℝ) * phi⌋ = (plus i:ℤ) := by
  have e := error (2*i+1)
  rw [show 2*i+1+1 = 2*i+2 by omega, show 1-phi = -(phi-1) by ring,
    pow_succ, pow_mul, neg_sq] at e
  have hp : 0 < phi-1 := by linarith [bounds.1]
  have hs : phi-1 < 1 := by linarith [bounds.2]
  have lt := pow_lt_one₀ hp.le hs (show 2*i+1 ≠ 0 by omega)
  have pos := pow_pos hp (2*i+1)
  rw [pow_succ, pow_mul] at lt pos
  rw [Int.floor_eq_iff, Int.cast_natCast]
  unfold plus
  constructor <;> linarith

theorem minus_floor (i : ℕ) : ⌊((fib (i+2)+1:ℕ):ℝ) * -phi⌋ = -(minus i:ℤ) := by
  have e := error (i+2)
  have small : |(1-phi)^(i+2)| ≤ 2-phi := by
    rw [abs_pow, abs_of_neg (by linarith [bounds.1] : 1-phi < 0)]
    have t : (-(1-phi))^2 = 2-phi := by nlinarith [quadratic]
    rw [← t]
    exact pow_le_pow_of_le_one (by linarith [bounds.1]) (by linarith [bounds.2]) (by omega)
  obtain ⟨lo, hi⟩ := abs_le.mp small
  rw [Int.floor_eq_iff]
  unfold minus
  push_cast
  constructor <;> linarith [bounds.1]

theorem bisected (c : ℕ) : FullLaw (realOf (fun i => fib (2*i+c))) 2 ![-1, 3] := by
  intro i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, add_zero, realOf]
  let n := 2*i+c
  rw [show 2*(i+2)+c = n+4 by unfold n; omega,
    show 2*(i+1)+c = n+2 by unfold n; omega]
  have eq : fib (n+4) + fib n = 3 * fib (n+2) := by
    have a : fib (n+2) = fib n + fib (n+1) := fib_add_two
    have b : fib (n+3) = fib (n+1) + fib (n+2) := fib_add_two
    have c : fib (n+4) = fib (n+2) + fib (n+3) := fib_add_two
    omega
  have e : (fib (n+4):ℝ) + fib n = 3 * (fib (n+2):ℝ) := by exact_mod_cast eq
  change (fib (n+4):ℝ) = -1 * (fib n : ℝ) + 3 * (fib (n+2):ℝ)
  linarith

theorem plus_law : FullLaw (realOf plus) 2 ![-1, 3] := bisected 2

theorem minus_law : FullLaw (realOf minus) 3 ![-1, 0, 2] := by
  intro i
  simp [Fin.sum_univ_three, realOf, minus]
  have a := fib_add_two (n := i+3)
  have b := fib_add_two (n := i+4)
  change fib (i+5) = fib (i+3) + fib (i+4) at a
  change fib (i+6) = fib (i+4) + fib (i+5) at b
  have eq : fib (i+6) + fib (i+3) = 2 * fib (i+5) := by omega
  have e : (fib (i+3+3):ℝ) + fib (i+3) = 2 * (fib (i+2+3):ℝ) := by exact_mod_cast eq
  linarith

theorem plus_det : (initial (realOf plus) 2).det = -1 := by
  rw [Matrix.det_fin_two]
  have evals : plus 0 = 1 ∧ plus 1 = 3 ∧ plus 2 = 8 := by decide
  obtain ⟨e0, e1, e2⟩ := evals
  norm_num [initial, realOf, e0, e1, e2]

theorem minus_det : (initial (realOf minus) 3).det = 2 := by
  rw [Matrix.det_fin_three]
  simp only [initial, Matrix.of_apply, realOf]
  have evals : minus 0 = 4 ∧ minus 1 = 5 ∧ minus 2 = 7 ∧ minus 3 = 10 ∧ minus 4 = 15 := by
    decide
  obtain ⟨e0, e1, e2, e3, e4⟩ := evals
  norm_num [e0, e1, e2, e3, e4]

theorem plus_forever : word 1048709 = plus ∧ Works phi 1048709 := by
  have pack_eq : pack plus 2 = 1048709 := by decide
  rw [← pack_eq]
  have hp (i) : 0 < plus i := fib_pos.mpr (by omega)
  have hm : StrictMono plus := fun i j h => (fib_lt_fib (by omega : 2 ≤ 2*i+2)).mpr (by omega)
  have he (i) : |phi| ≤ 1 ∨ Window phi (plus i) := by
    have hr : 1 < |phi| := by linarith [bounds.1, le_abs_self phi]
    have mag : magnitude phi (fib (2*i+1)) = plus i := by
      rw [magnitude, plus_floor, Int.natAbs_natCast]
    rw [← mag]
    exact Or.inr ⟨_, Finset.mem_Icc.mpr ⟨fib_pos.mpr (by omega), (mag_strict hr).id_le _⟩,
      mag_bounds _ _⟩
  exact (Codes.encode hp hm he (by decide : 0 < 2)
    (by rw [plus_det]; norm_num) plus_law).2

theorem minus_forever : word 4211288 = minus ∧ Works (-phi) 4211288 := by
  have pack_eq : pack minus 3 = 4211288 := by decide
  rw [← pack_eq]
  have hp (i) : 0 < minus i := by unfold minus; omega
  have hm : StrictMono minus := fun i j h =>
    Nat.add_lt_add_right ((fib_lt_fib (by omega : 2 ≤ i+3)).mpr
      (show i+3 < j+3 by omega)) _
  have he (i) : |-phi| ≤ 1 ∨ Window (-phi) (minus i) := by
    have hr : 1 < |-phi| := by rw [abs_neg]; linarith [bounds.1, le_abs_self phi]
    have mag : magnitude (-phi) (fib (i+2)+1) = minus i := by
      rw [magnitude, minus_floor, Int.natAbs_neg, Int.natAbs_natCast]
    rw [← mag]
    exact Or.inr ⟨_, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (mag_strict hr).id_le _⟩,
      mag_bounds _ _⟩
  exact (Codes.encode hp hm he (by decide : 0 < 3)
    (by rw [minus_det]; norm_num) minus_law).2

/-- The small negative code above has width three, but the slope also
admits a subsequence of order at most two. -/
theorem minus_two : AtMost 2 (-phi) := by
  have h (i : ℕ) : beatty (-phi) (plus i) = -1 * (fib (2*i+3):ℝ) := by
    have e := error (2*i+2)
    have hp : 0 < phi-1 := by linarith [bounds.1]
    have hs : phi-1 < 1 := by linarith [bounds.2]
    have eq : (1-phi)^(2*i+2) = (phi-1)^(2*i+2) := by
      rw [show 1-phi = -(phi-1) by ring, show 2*i+2 = 2*(i+1) by omega,
        pow_mul, neg_sq, ← pow_mul]
    rw [eq] at e
    have fl : ⌊(plus i:ℝ)* -phi⌋ = -(fib (2*i+3):ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_natCast, plus]
      constructor <;> linarith [pow_lt_one₀ hp.le hs (show 2*i+2 ≠ 0 by omega),
        pow_pos hp (2*i+2)]
    rw [beatty, fl, Int.cast_neg, Int.cast_natCast, neg_one_mul]
  refine ⟨plus, fun i => fib_pos.mpr (by omega), fun i j lt =>
    (fib_lt_fib (by omega : 2 ≤ 2*i+2)).mpr (by omega), 2, by decide, le_rfl, ![-1,3], ?_⟩
  rw [funext h]
  exact (bisected 3).times (-1)

end SpecialNumbers.Golden
end
