module

public import SpecialNumbers.Prefix
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Trace.Basic

/-!
# Integer traces concentrated at one real embedding

Mathlib's unit theorem gives an algebraic integer contracting at every other
infinite place. Twice a sufficiently large even power still contracts there
and expands positively at the distinguished embedding. Thus traces of its
powers, with any fixed integral multiplier, have a one-term asymptotic.
-/

@[expose] public section

noncomputable section

namespace SpecialNumbers
open Filter NumberField
open scoped NumberField Topology

variable {K : Type} [Field K] [NumberField K]

def cplx (σ : K →+* ℝ) : K →+* ℂ := Complex.ofRealHom.comp σ

omit [NumberField K] in
theorem cplx_apply (σ : K →+* ℝ) (x : K) : cplx σ x = (σ x : ℂ) := rfl

theorem contracting_integer (σ : K →+* ℝ) :
    ∃ b : 𝓞 K, 1 < σ (b : K) ∧ ∀ φ : K →+* ℂ, φ ≠ cplx σ → ‖φ (b : K)‖ < 1 := by
  let w := InfinitePlace.mk (cplx σ)
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K w
  let a : 𝓞 K := u
  have small : ∀ ⦃v : InfinitePlace K⦄, v ≠ w → v (a : K) < 1 :=
    fun v h => (Real.log_neg_iff (Units.pos_at_place u v)).mp (hu v h)
  have big : 1 ≤ |σ (a : K)| := by
    have h := InfinitePlace.one_le_of_lt_one (w := w) (a := a) u.ne_zero small
    rwa [InfinitePlace.apply, cplx_apply, Complex.norm_real, Real.norm_eq_abs] at h
  have main : ComplexEmbedding.conjugate (cplx σ) = cplx σ := by
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq, cplx_apply, Complex.conj_ofReal]
  have finish : ∀ᶠ n : ℕ in atTop,
      ∀ φ : K →+* ℂ, φ ≠ cplx σ → 2 * (‖φ (a : K)‖^2)^n < 1 := by
    rw [eventually_all]
    intro φ
    by_cases h : φ = cplx σ
    · exact Eventually.of_forall fun _ he => (he h).elim
    have hv : InfinitePlace.mk φ ≠ w := by
      intro hv
      rcases InfinitePlace.mk_eq_iff.mp hv.symm with e | e
      · exact h e.symm
      · rw [main] at e
        exact h e.symm
    have hs : ‖φ (a : K)‖ < 1 := small hv
    have tend := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ‖φ (a : K)‖)
      (pow_lt_one₀ (norm_nonneg _) hs (by decide : (2:ℕ) ≠ 0))
    filter_upwards [tend.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn _
    linarith
  obtain ⟨n, hn⟩ := finish.exists
  refine ⟨2 * (a^2)^n, ?_, ?_⟩
  · simp only [map_mul, map_ofNat, map_pow]
    have b := one_le_pow₀ (n := n) (one_le_pow₀ (n := 2) big)
    rw [sq_abs] at b
    change 1 < 2 * (σ (a : K)^2)^n
    linarith
  · intro φ hf
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat, map_pow, norm_mul,
      Complex.norm_ofNat, norm_pow] using hn φ hf

theorem trace_complex (x : 𝓞 K) :
    (Algebra.trace ℤ (𝓞 K) x : ℂ) = ∑ φ : K →+* ℂ, φ (x : K) := by
  calc
    _ = (algebraMap ℚ ℂ) (Algebra.trace ℚ K (x : K)) := by
      rw [← Algebra.coe_trace_int]
      simp
    _ = ∑ φ : K →ₐ[ℚ] ℂ, φ (x : K) := trace_eq_sum_embeddings ℂ
    _ = _ := (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ (fun _ => rfl)).symm

def powersTrace (a b : 𝓞 K) (n : ℕ) : ℤ := Algebra.trace ℤ (𝓞 K) (a * b^n)

theorem powersTrace_limit (σ : K →+* ℝ) {b : 𝓞 K}
    (hb : ∀ φ : K →+* ℂ, φ ≠ cplx σ → ‖φ (b : K)‖ < 1) (a : 𝓞 K) :
    Tendsto (fun n => (powersTrace a b n : ℝ) - σ (a : K) * σ (b : K)^n) atTop (𝓝 0) := by
  classical
  let t := Finset.univ.erase (cplx σ)
  let f := fun (φ : K →+* ℂ) (n : ℕ) => φ (a : K) * φ (b : K)^n
  have ht : Tendsto (fun n => ∑ φ ∈ t, f φ n) atTop (𝓝 0) := by
    have h : ∀ φ ∈ t, Tendsto (f φ) atTop (𝓝 0) := by
      intro φ hφ
      have he := (Finset.mem_erase.mp hφ).1
      have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hb φ he)
      simpa only [mul_zero] using hpow.const_mul (φ (a : K))
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (a := fun _ => 0) t h
  have eq : ∀ n : ℕ, ∑ φ ∈ t, f φ n =
      ((powersTrace a b n : ℝ) - σ (a : K) * σ (b : K)^n : ℝ) := by
    intro n
    rw [Complex.ofReal_sub, Complex.ofReal_intCast, Complex.ofReal_mul,
      Complex.ofReal_pow, powersTrace, trace_complex]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    simpa only [f, t, cplx_apply, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]
      using Finset.add_sum_erase Finset.univ (fun φ => f φ n) (Finset.mem_univ (cplx σ))
  simp_rw [eq] at ht
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    (Complex.continuous_re.tendsto 0).comp ht

end SpecialNumbers
end
