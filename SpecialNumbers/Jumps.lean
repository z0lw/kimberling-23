module

public import SpecialNumbers.Minimal

/-!
# Skipping to distant blocks without growth hypotheses

An invertible leading Hankel block G interpolates every translate through
the first d columns. Hence H(m+n) = H(m) G⁻¹ H(n). This gives a way to
exclude even slowly growing candidates with few integer matrix operations.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Fast
open Matrix Finset

def FullLaw (u : ℕ → ℝ) (d : ℕ) (c : Fin d → ℝ) : Prop :=
  ∀ i, u (i+d) = ∑ j : Fin d, c j * u (i+j.val)

def square (u : ℕ → ℝ) (d n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u (n+i.val+j.val)

variable {u : ℕ → ℝ} {d : ℕ} {c : Fin d → ℝ}

theorem invertible_bounded (law : FullLaw u d c) (hu : 0 < u 0) :
    ∃ m ≤ d, 0 < m ∧ (initial u m).det ≠ 0 ∧ ∃ a : Fin m → ℝ, FullLaw u m a := by
  classical
  have ex : ∃ t, ∃ a : Fin t → ℝ, FullLaw u t a := ⟨d, c, law⟩
  have candidate : ∃ m ≤ d, (∃ a, FullLaw u m a) ∧ ∀ i < m, ¬ ∃ a, FullLaw u i a :=
    ⟨Nat.find ex, Nat.find_min' ex ⟨c, law⟩, Nat.find_spec ex, fun _ hi => Nat.find_min ex hi⟩
  obtain ⟨m, md, ⟨c, hc⟩, least⟩ := candidate
  cases m with
  | zero =>
    have e := hc 0
    simp at e
    exact (hu.ne' e).elim
  | succ k =>
    refine ⟨k+1, md, by omega, ?_, c, hc⟩
    intro bad
    obtain ⟨a, ne, mem⟩ := nontrivial_kernel bad
    have relation (i : ℕ) (_ : i ∈ Set.univ) :
        ∑ j : Fin (k+1), u (i+j.val) * a j = 0 :=
      propagate (n := i+1) (c := c) (fun n _ => hc n) a mem i (Nat.lt_succ_self _)
    obtain ⟨t, ht, b, htLaw⟩ := monic_on Set.univ a ne relation
    exact least t (by omega) ⟨b, fun i => htLaw i (Set.mem_univ i)⟩

theorem invertible_start (hr : Recurrent u) (hu : 0 < u 0) :
    ∃ d : ℕ, 0 < d ∧ (initial u d).det ≠ 0 ∧ ∃ c : Fin d → ℝ, FullLaw u d c := by
  obtain ⟨E, hE⟩ := hr
  obtain ⟨m, _, hm⟩ := invertible_bounded (c := E.coeffs) hE hu
  exact ⟨m, hm⟩

theorem interpolate (law : FullLaw u d c) (det : (initial u d).det ≠ 0) (m : ℕ)
    (i : Fin d) (k : ℕ) :
    u (m+i.val+k) = ∑ j : Fin d, (square u d m * (initial u d)⁻¹) i j * u (j.val+k) := by
  let A := square u d m * (initial u d)⁻¹
  have first : A * initial u d = square u d m := by
    rw [show A = _ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr det), Matrix.mul_one]
  change u (m+i.val+k) = ∑ j : Fin d, A i j * u (j.val+k)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k < d
    · have e := congrArg (fun H : Matrix (Fin d) (Fin d) ℝ => H i ⟨k, small⟩) first
      exact e.symm
    · let t := k-d
      have eq : k = t+d := (Nat.sub_add_cancel (le_of_not_gt small)).symm
      have hk (z : ℕ) : u (z+k) = ∑ j, c j * u (z+(t+j.val)) := by
        rw [eq, ← add_assoc, law]
        simp only [add_assoc]
      rw [hk]
      simp_rw [hk, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j l : Fin d => A i j * (c l * u (j.val+(t+l.val))))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih _ (by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem square_add (law : FullLaw u d c) (det : (initial u d).det ≠ 0)
    (m n : ℕ) : square u d (m+n) = square u d m * (initial u d)⁻¹ * square u d n := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [square, Matrix.of_apply]
  rw [show m+n+i.val+j.val = m+i.val+(n+j.val) by omega, interpolate law det]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show k.val+(n+j.val) = n+k.val+j.val by omega]
  rfl

/-- Matrix doubling, with the leading inverse fixed throughout. -/
def jumps {t : ℕ} (G V : Matrix (Fin t) (Fin t) ℝ) : ℕ → Matrix (Fin t) (Fin t) ℝ
  | 0 => V
  | n+1 => jumps G V n * G⁻¹ * jumps G V n

theorem jumps_exact (u : ℕ → ℝ) (hr : Recurrent u) (hu : 0 < u 0) :
    ∃ d : ℕ, 0 < d ∧ (initial u d).det ≠ 0 ∧
      ∀ n, jumps (initial u d) (square u d 1) n = square u d (2^n) := by
  obtain ⟨t, ht, det, a, law⟩ := invertible_start hr hu
  refine ⟨t, ht, det, fun n => ?_⟩
  induction n with
  | zero => simp [jumps]
  | succ n ih => rw [jumps, ih, ← square_add law det, pow_succ, mul_two]

end SpecialNumbers.Fast
end
