module

public import SpecialNumbers.Trace

/-!
# Every real algebraic number admits recurrent indices and recurrent values

We clear denominators inside the ring of integers and use two growing traces.
Adding 1 to the index and floor(r) to the value makes the error tend to the
fractional part of r, strictly inside the correct cell unless r is integral.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Filter NumberField
open scoped NumberField IntermediateField Topology

def Synchronized (r : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
    Recurrent (fun i => (f i : ℝ)) ∧ Recurrent (fun i => beatty r (f i))

theorem Synchronized.special {r : ℝ} (h : Synchronized r) : Special r := by
  obtain ⟨f, hp, hmono, _, hy⟩ := h
  exact ⟨f, hp, hmono, hy⟩

/-- A positive common order bounded in advance. -/
def SharedOrder (r : ℝ) (B : ℕ) : Prop :=
  ∃ (f : ℕ → ℕ) (E : LinearRecurrence ℤ), (∀ i, 0 < f i) ∧ StrictMono f ∧
    0 < E.order ∧ E.order ≤ B ∧ E.IsSolution (fun n => (f n : ℤ)) ∧
    E.IsSolution (fun n => ⌊(f n : ℝ) * r⌋)

theorem SharedOrder.synchronized {r : ℝ} {B : ℕ} (h : SharedOrder r B) :
    Synchronized r := by
  obtain ⟨f, E, pos, mono, _, _, hf, hu⟩ := h
  refine ⟨f, pos, mono, ?_, (integer_recurrence_iff _).mp ⟨E, hu⟩⟩
  simpa only [Int.cast_natCast] using (integer_recurrence_iff (fun i => (f i:ℤ))).mp ⟨E, hf⟩

theorem integral_shared_order (z : ℤ) {B : ℕ} (hB : 1 ≤ B) : SharedOrder (z : ℝ) B := by
  let E : LinearRecurrence ℤ := ⟨1, fun _ => 2⟩
  refine ⟨fun i => 2^i, E, fun i => by positivity,
    pow_right_strictMono₀ (by decide), Nat.one_pos, hB, ?_, ?_⟩
  · intro i
    simp [E, pow_succ, mul_comm]
  · have he (i : ℕ) : ⌊((2^i : ℕ) : ℝ) * (z : ℝ)⌋ = (2:ℤ)^i*z := by
      rw [← Int.floor_intCast (R := ℝ) ((2:ℤ)^i*z)]
      push_cast
      rfl
    intro i
    simp only [E, he, Fin.sum_univ_one, Fin.val_zero, Nat.add_zero]
    rw [pow_succ]
    ring

/-- The minimum polynomial of (b,1) supplies an order at most one more
than the degree of K, including both the exponential and constant terms. -/
private theorem power_dependence {R : Type} [CommRing R] [Nontrivial R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Algebra.IsIntegral ℤ R] (x : R) :
    ∃ (d : ℕ) (c : Fin d → ℤ), 0 < d ∧ d ≤ Module.finrank ℤ R ∧
      ∑ i : Fin d, c i • (x^i.val) = x^d := by
  let p := minpoly ℤ x
  have hx := Algebra.IsIntegral.isIntegral (R := ℤ) x
  refine ⟨p.natDegree, fun i => -p.coeff i.val,
    minpoly.natDegree_pos hx, minpoly.natDegree_le x, ?_⟩
  have e : Polynomial.aeval x p = 0 := minpoly.aeval ℤ x
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    (show p.Monic from minpoly.monic hx).coeff_natDegree, one_smul] at e
  simp only [neg_smul, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x^i)]
  exact (neg_eq_of_add_eq_zero_right e)

variable {K : Type} [Field K] [NumberField K]

/-- A single monic integer relation works for every multiplier, shift and offset. -/
theorem powersTrace_relation (b : 𝓞 K) :
    ∃ E : LinearRecurrence ℤ, 0 < E.order ∧ E.order ≤ Module.finrank ℚ K + 1 ∧
      ∀ (a : 𝓞 K) (z : ℤ) (N : ℕ),
      E.IsSolution (fun n => powersTrace a b (N+n) + z) := by
  let w := fun i : ℕ => (b^i, (1:ℤ))
  obtain ⟨d, c, hd, le, rel⟩ := power_dependence (b, (1:ℤ))
  rw [Module.finrank_prod, RingOfIntegers.rank, Module.finrank_self] at le
  have pw (i : ℕ) : (b, (1:ℤ))^i = w i := by ext <;> simp [w]
  simp_rw [pw] at rel
  refine ⟨⟨d, c⟩, hd, le, fun a z N n => ?_⟩
  let L : (𝓞 K × ℤ) →ₗ[ℤ] ℤ :=
    ((Algebra.trace ℤ (𝓞 K)).comp (LinearMap.mulLeft ℤ (a * b^(N+n)))).comp
      (LinearMap.fst ℤ _ _) + (LinearMap.mulLeft ℤ z).comp (LinearMap.snd ℤ _ _)
  have he (i : ℕ) : L (w i) = powersTrace a b (N+(n+i)) + z := by
    simp only [L, w, powersTrace, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.mulLeft_apply, mul_one,
      ← Nat.add_assoc, pow_add, mul_assoc]
  have e := congrArg L rel
  rw [map_sum, he] at e
  simp_rw [map_zsmul, he, zsmul_eq_mul] at e
  exact e.symm

private theorem grows {t a : ℝ} (ht : 1 < t) (ha : 0 < a)
    {x : ℕ → ℤ} (hx : Tendsto (fun n => (x n : ℝ) - a * t^n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < x n + 1 ∧ x n + 1 < x (n+1) + 1 := by
  have ht' := tendsto_pow_atTop_atTop_of_one_lt ht
  have hpos := ht'.const_mul_atTop ha
  have hgap := hpos.atTop_mul_const (sub_pos.mpr ht)
  have hx' := hx.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hpos.eventually (eventually_gt_atTop 1),
    hgap.eventually (eventually_gt_atTop 2),
    hx.eventually_lt_const (by norm_num : (0:ℝ) < 1),
    hx.eventually_const_lt (by norm_num : (-1:ℝ) < 0),
    hx'.eventually_const_lt (by norm_num : (-1:ℝ) < 0)] with n p gap hi lo lo'
  change -1 < (x (n+1) : ℝ) - a*t^(n+1) at lo'
  rw [pow_succ] at lo'
  have e : (0:ℝ) < x n + 1 ∧ (x n : ℝ) + 1 < x (n+1) + 1 := by
    constructor <;> linarith
  exact_mod_cast e

private theorem traces_synchronize (r : ℝ) (hfrac : 0 < Int.fract r)
    (σ : K →+* ℝ) (a y : 𝓞 K) (ha : 0 < σ (a : K)) (hy : r * σ (a : K) = σ (y : K)) :
    SharedOrder r (Module.finrank ℚ K + 1) := by
  obtain ⟨b, hb, hb'⟩ := contracting_integer σ
  let x := fun n => powersTrace a b n + 1
  let u := fun n => powersTrace y b n + ⌊r⌋
  have hx := powersTrace_limit σ hb' a
  have hu := powersTrace_limit σ hb' y
  have err : Tendsto (fun n => (x n : ℝ)*r - (u n : ℝ)) atTop (𝓝 (Int.fract r)) := by
    have h := ((hx.const_mul r).sub hu).add_const (Int.fract r)
    rw [mul_zero, sub_zero, zero_add] at h
    refine h.congr (fun n => ?_)
    simp only [x, u, Int.cast_add, Int.cast_one, Int.fract, ← hy]
    ring
  have all : ∀ᶠ n in atTop, (0 < x n ∧ x n < x (n+1)) ∧ ⌊(x n : ℝ)*r⌋ = u n := by
    filter_upwards [grows hb ha hx, err.eventually_const_lt hfrac,
      err.eventually_lt_const (Int.fract_lt_one r)] with n gp l h
    exact ⟨gp, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp all
  let f := fun n : ℕ => (x (N+n)).toNat
  have p (n : ℕ) := hN (N+n) (by omega)
  have eq (n : ℕ) : (f n : ℝ) = (x (N+n) : ℝ) := by
    have e : (f n : ℤ) = x (N+n) := Int.toNat_of_nonneg (p n).1.1.le
    exact_mod_cast e
  obtain ⟨E, hp, le, hE⟩ := powersTrace_relation b
  refine ⟨f, E, ?_, strictMono_nat_of_lt_succ ?_, hp, le, ?_, ?_⟩
  · intro n
    have := (p n).1.1
    unfold f
    omega
  · intro n
    have := (p n).1.2
    have hp := (p n).1.1
    unfold f
    rw [← Nat.add_assoc]
    omega
  · have idx (n) : (f n : ℤ) = x (N+n) := Int.toNat_of_nonneg (p n).1.1.le
    simp_rw [idx]
    exact hE a 1 N
  · simp_rw [eq, fun n => (p n).2]
    exact hE y ⌊r⌋ N

theorem numberField_shared_order (σ : K →+* ℝ) (x : K) :
    SharedOrder (σ x) (Module.finrank ℚ K + 1) := by
  by_cases hi : σ x = (⌊σ x⌋ : ℝ)
  · rw [hi]
    exact integral_shared_order _ (by omega)
  obtain ⟨u, v, hv, he⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hv' : (v : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero hv)
  have hv'' : σ (v : K) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hv'
  refine traces_synchronize (σ x) (Int.fract_pos.mpr hi) σ (v^2) (u*v) ?_ ?_
  · change 0 < σ (algebraMap (𝓞 K) K (v^2))
    rw [map_pow, map_pow]
    exact sq_pos_of_ne_zero hv''
  · rw [← he]
    simp only [map_mul, map_pow, map_div₀]
    change (σ (u : K) / σ (v : K)) * σ (v : K)^2 = σ (u : K) * σ (v : K)
    field_simp

theorem algebraic_shared_order {r : ℝ} (hr : IsAlgebraic ℚ r) :
    SharedOrder r ((minpoly ℚ r).natDegree + 1) := by
  let K := ℚ⟮r⟯
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hr.isIntegral
  let : NumberField K := NumberField.of_module_finite ℚ K
  rw [← IntermediateField.adjoin.finrank hr.isIntegral]
  exact numberField_shared_order K.val.toRingHom ⟨r, IntermediateField.mem_adjoin_simple_self ℚ r⟩

theorem algebraic_synchronized {r : ℝ} (hr : IsAlgebraic ℚ r) : Synchronized r :=
  (algebraic_shared_order hr).synchronized

theorem algebraic_special {r : ℝ} (hr : IsAlgebraic ℚ r) : Special r :=
  (algebraic_synchronized hr).special

end SpecialNumbers
end
