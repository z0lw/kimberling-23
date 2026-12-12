module

public import SpecialNumbers.Operator

/-!
# Algebraicity forced by a bounded residual

For two sequences of algebraic numbers sharing an annihilating polynomial
over the algebraic numbers, a bounded difference r*x-y forces either
algebraicity of r or boundedness of x. The induction is on the degree of
the annihilator. Neither a dominant-root hypothesis nor a simple-root
hypothesis is needed.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Difference
open Polynomial

private theorem factor (p : A[X]) (hp : p ≠ 0) (hd : p.natDegree ≠ 0) :
    ∃ (a : A) (q : A[X]), p = (X-C a)*q ∧ q ≠ 0 ∧ q.natDegree < p.natDegree := by
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree hp]
    exact mt WithBot.coe_eq_zero.mp hd)
  obtain ⟨q, eq⟩ := dvd_iff_isRoot.mpr ha
  have hq : q ≠ 0 := by rintro rfl; simp [eq] at hp
  refine ⟨a, q, eq, hq, ?_⟩
  rw [eq, natDegree_mul (X_sub_C_ne_zero a) hq, natDegree_X_sub_C]
  omega

private theorem annihilate_diff {p q : A[X]} {a : A} {x : ℕ → A}
    (hp : p = (X-C a)*q) (hx : act p x = 0) :
    act q (diff a x) = 0 := by
  rwa [hp, mul_comm, act_mul, act_linear] at hx

private theorem root_error {p q : A[X]} {a : A} {x y : ℕ → A}
    (hp : p = (X-C a)*q) (hx : act p x = 0) (hy : act p y = 0) (r : ℂ) :
    diff (inc a) (residual r (act q x) (act q y)) = 0 := by
  rw [hp, act_mul, act_linear] at hx hy
  rw [← residual_diff, hx, hy]
  funext n
  simp [residual]

theorem bounded_of_transcendental {r : ℂ} (hr : r ∉ algebraicClosure ℚ ℂ)
    {p : A[X]} (hp : p ≠ 0) {x y : ℕ → A} (hx : act p x = 0) (hy : act p y = 0)
    (h : BoundedSeq (residual r x y)) : BoundedSeq x := by
  generalize hd : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing x y p with
  | ind d ih =>
    by_cases hd0 : p.natDegree = 0
    · rw [zero_of_const hp hd0 hx]
      exact bounded_zero
    have step (b : A) (q : A[X]) (eq : p = (X-C b)*q) : BoundedSeq (diff b x) := by
      have hq : q ≠ 0 := by rintro rfl; simp [eq] at hp
      have lt : q.natDegree < d := by
        rw [← hd, eq, natDegree_mul (X_sub_C_ne_zero b) hq, natDegree_X_sub_C]
        omega
      have small := filter_bounded (X-C b) h
      rw [act_linear, act_linear] at small
      exact ih _ lt hq (annihilate_diff eq hx) (annihilate_diff eq hy) small rfl
    obtain ⟨a, q, eq, hq, lt⟩ := factor p hp hd0
    have ha := step a q eq
    have remaining (e : residual r (act q x) (act q y) = 0) : BoundedSeq x := by
      obtain ⟨zx, zy⟩ := residual_faithful hr e
      exact ih _ (hd ▸ lt) hq zx zy h rfl
    have geo := root_error eq hx hy r
    rcases lt_trichotomy ‖a‖ 1 with less | unit | more
    · exact bounded_of_contracting_diff less ha
    · by_cases qzero : q.natDegree = 0
      · exact bounded_geometric unit.le (zero_of_const hq qzero (annihilate_diff eq hx))
      obtain ⟨b, v, ev, _, _⟩ := factor q hq qzero
      by_cases same : a = b
      · subst b
        apply remaining
        rw [ev, act_mul, act_mul, act_linear, act_linear, residual_diff] at geo ⊢
        exact repeated_unit (a := inc a) unit (filter_bounded v h) geo
      · have eb : p = (X-C b)*((X-C a)*v) := by rw [eq, ev, mul_left_comm]
        exact bounded_of_two_diffs same ha (step b _ eb)
    · exact remaining (zero_of_expanding (a := inc a) more (filter_bounded q h) geo)

theorem algebraic_of_bounded_error {r : ℝ} (m u : ℕ → ℤ)
    (hm : Recurrent (fun n => (m n : ℝ))) (hu : Recurrent (fun n => (u n : ℝ)))
    (grow : ∀ M : ℝ, ∃ n, M < (m n : ℝ))
    (err : ∃ B : ℝ, ∀ n, |(m n : ℝ)*r - (u n : ℝ)| ≤ B) : IsAlgebraic ℚ r := by
  by_contra tr
  have hr : (r : ℂ) ∉ algebraicClosure ℚ ℂ := by
    exact fun h => tr (mem_algebraicClosure_iff.mp
      ((map_mem_algebraicClosure_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ)).mp h))
  obtain ⟨p, hp, hx⟩ := polynomial_of_integer_recurrence m hm
  obtain ⟨q, hq, hy⟩ := polynomial_of_integer_recurrence u hu
  have x : act (p*q) (fun i => (m i : A)) = 0 := by
    rw [mul_comm, act_mul, hx, act, map_zero]
  have y : act (p*q) (fun i => (u i : A)) = 0 := by
    rw [act_mul, hy, act, map_zero]
  have b : BoundedSeq (residual (r : ℂ) (fun i => (m i : A)) (fun i => (u i : A))) := by
    obtain ⟨B, hB⟩ := err
    refine ⟨B, fun n => ?_⟩
    have e := hB n
    rw [← Real.norm_eq_abs, ← Complex.norm_real] at e
    simpa only [residual, map_intCast, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_intCast, mul_comm] using e
  obtain ⟨M, hM⟩ := bounded_of_transcendental hr (mul_ne_zero hp hq) x y b
  obtain ⟨n, hn⟩ := grow M
  have hmn : ‖inc (m n : A)‖ ≤ M := hM n
  rw [map_intCast, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hmn
  exact (not_lt_of_ge ((le_abs_self _).trans hmn)) hn

end SpecialNumbers.Difference
end
