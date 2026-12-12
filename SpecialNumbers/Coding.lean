module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A separated digit set of large Hausdorff dimension

Interpret a base-m expansion in a larger base b. Separation gives a
Hölder inverse coding onto [0,1], including the ambiguous endpoints.
Using only the first m digits ensures that every tail is at most m/b.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Coding
open Metric Set
open scoped NNReal ENNReal Classical Topology

variable {m b : ℕ}

/-- Read a sequence on the smaller alphabet in a larger base. -/
def encode (h : m ≤ b) (x : ℕ → Fin m) : ℝ :=
  Real.ofDigits fun i => (x i).castLE h

def tail (x : ℕ → Fin m) (n : ℕ) := fun i => x (i+n)

theorem nonneg (h : m ≤ b) (x : ℕ → Fin m) : 0 ≤ encode h x :=
  Real.ofDigits_nonneg _

theorem one_step (h : m ≤ b) (x : ℕ → Fin m) :
    (b : ℝ) * encode h x = ((x 0).val : ℝ) + encode h (tail x 1) := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr ((Fin.pos (x 0)).trans_le h)
  unfold encode
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, Fin.val_castLE,
    zero_add, pow_one, tail]
  field_simp

theorem small (h : m ≤ b) (x : ℕ → Fin m) : encode h x ≤ (m:ℝ) / b := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr ((Fin.pos (x 0)).trans_le h)
  rw [le_div_iff₀ hb, mul_comm, one_step]
  have ht : encode h (tail x 1) ≤ 1 := Real.ofDigits_le_one _
  have hd : ((x 0).val : ℝ) + 1 ≤ (m:ℝ) := by exact_mod_cast (x 0).isLt
  linarith

/-- The integer part of a shift, without having to choose a convention
for expansions terminating in zeros or repeated last digits. -/
theorem shift (h : m ≤ b) (x : ℕ → Fin m) (n : ℕ) :
    ∃ a : ℕ, (b:ℝ) ^ n * encode h x = (a:ℝ) + encode h (tail x n) := by
  induction n with
  | zero => exact ⟨0, by simp; rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨b*a + (x n).val, ?_⟩
    rw [pow_succ', mul_assoc, ha, mul_add, one_step]
    have et : tail (tail x n) 1 = tail x (n+1) := by
      funext i
      simp only [tail]
      congr 1
      omega
    rw [et]
    simp [tail, add_assoc]

theorem first_gap (h : m ≤ b) (hs : (m:ℝ)/b ≤ 1/2) {x y : ℕ → Fin m}
    (hd : x 0 ≠ y 0) : 1 ≤ (2 * b : ℝ) * |encode h x - encode h y| := by
  have hb : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  have e : (2 * b : ℝ) * |encode h x - encode h y| =
      2 * |((x 0).val:ℝ) + encode h (tail x 1) - ((y 0).val + encode h (tail y 1))| := by
    rw [mul_assoc, ← abs_of_nonneg hb, ← abs_mul, mul_sub,
      one_step, one_step]
  rw [e]
  have ex := (small h (tail x 1)).trans hs
  have ey := (small h (tail y 1)).trans hs
  rcases lt_or_gt_of_ne hd with lt | lt
  · have hx : ((x 0).val:ℝ) + 1 ≤ (y 0).val := by exact_mod_cast (show (x 0).val < (y 0).val from lt)
    have ha := neg_le_abs (((x 0).val:ℝ) + encode h (tail x 1) -
      ((y 0).val + encode h (tail y 1)))
    linarith [nonneg h (tail y 1)]
  · have hy : ((y 0).val:ℝ) + 1 ≤ (x 0).val := by exact_mod_cast (show (y 0).val < (x 0).val from lt)
    have ha := le_abs_self (((x 0).val:ℝ) + encode h (tail x 1) -
      ((y 0).val + encode h (tail y 1)))
    linarith [nonneg h (tail x 1)]

theorem gap (h : m ≤ b) (hs : (m:ℝ)/b ≤ 1/2) {x y : ℕ → Fin m} {n : ℕ}
    (hp : ∀ i < n, x i = y i) (hd : x n ≠ y n) :
    1 ≤ (2 * b : ℝ) * |encode h x - encode h y| * (b:ℝ)^n := by
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr ((Fin.pos (x 0)).trans_le h)
  have e : encode h x - encode h y =
      ((b:ℝ)^n)⁻¹ * (encode h (tail x n) - encode h (tail y n)) := by
    unfold encode
    rw [Real.ofDigits_eq_sum_add_ofDigits _ n, Real.ofDigits_eq_sum_add_ofDigits
      (fun i => (y i).castLE h) n]
    have ep : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j => (x j).castLE h) i =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun j => (y j).castLE h) i :=
      Finset.sum_congr rfl fun i hi => by simp [Real.ofDigitsTerm, hp i (Finset.mem_range.mp hi)]
    rw [ep, add_sub_add_left_eq_sub, ← mul_sub]
    rfl
  have g := first_gap h hs (x := tail x n) (y := tail y n) (by simpa [tail] using hd)
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((b:ℝ)^n)⁻¹)]
  convert g using 1
  field_simp


theorem first_diff {x y : ℕ → Fin m} (h : x ≠ y) :
    ∃ n, (∀ i < n, x i = y i) ∧ x n ≠ y n := by
  have hh : ∃ n, x n ≠ y n := Function.ne_iff.mp h
  exact ⟨Nat.find hh, fun i hi => not_not.mp (Nat.find_min hh hi), Nat.find_spec hh⟩

theorem injective (h : m ≤ b) (hs : (m:ℝ)/b ≤ 1/2) : Function.Injective (encode h) := by
  intro x y eq
  by_contra ne
  obtain ⟨n, hp, hd⟩ := first_diff ne
  have g := gap h hs hp hd
  norm_num [eq] at g

section Separated
variable {f : (ℕ → Fin m) → ℝ} {D B : ℝ}
variable (sep : ∀ {x y : ℕ → Fin m} {n : ℕ}, (∀ i < n, x i = y i) → x n ≠ y n →
  1 ≤ D * |f x - f y| * B^n)

include sep

theorem decode_bound (hpD : 0 < D) (bp : 0 < B)
    {α : ℝ} (ha : 0 < α) (he : B ^ α ≤ m) (x y : ℕ → Fin m) :
    |Real.ofDigits x - Real.ofDigits y| ≤ D ^ α * |f x - f y| ^ α := by
  by_cases eq : x = y
  · subst y
    simp [Real.zero_rpow ha.ne']
  obtain ⟨n, hp, hd⟩ := first_diff eq
  have g := sep hp hd
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Fin.pos (x 0))
  refine (Real.abs_ofDigits_sub_ofDigits_le hp).trans ?_
  apply (inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ) < (m:ℝ)^n)).mpr
  have r := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) g ha.le
  rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hpD.le (abs_nonneg _), ← Real.rpow_pow_comm bp.le] at r
  exact r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n) (by positivity))

/-- A shared lower bound for fixed alphabets and for grids with two
restricted transitions per block. -/
theorem separated_dimension (dp : 0 < D) (bp : 0 < B) (hm : 1 < m)
    {α : ℝ≥0} (ha : 0 < α) (he : B ^ (α:ℝ) ≤ m) :
    (α : ℝ≥0∞) ≤ dimH (range f) := by
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    obtain ⟨_, hp, hd⟩ := first_diff ne
    have g := sep hp hd
    norm_num [eq] at g
  have : Nonempty (ℕ → Fin m) := ⟨fun _ => ⟨0, by omega⟩⟩
  let g : ℝ → ℝ := Real.ofDigits ∘ Function.invFun f
  have ge (x) : g (f x) = Real.ofDigits x :=
    congrArg Real.ofDigits (Function.leftInverse_invFun inj x)
  let C : ℝ≥0 := ⟨D ^ (α:ℝ), by positivity⟩
  have holder : HolderOnWith C α g (range f) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [ge, ge, edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, Real.dist_eq]
    exact decode_bound sep dp bp (NNReal.coe_pos.mpr ha) he x y
  have sub : Icc (0:ℝ) 1 ⊆ g '' range f := by
    intro y hy
    obtain ⟨x, -, eq⟩ := Real.ofDigits_SurjOn hm hy
    exact ⟨_, mem_range_self x, (ge x).trans eq⟩
  have dem : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds (Icc_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num)),
      Module.finrank_self, Nat.cast_one]
  have bound := (dimH_mono sub).trans (holder.dimH_image_le ha)
  rw [dem, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr ha.ne'))
    (Or.inl ENNReal.coe_ne_top), one_mul] at bound
  exact bound


end Separated

theorem dim_lower (h : m ≤ b) (hs : (m:ℝ)/b ≤ 1/2) (hm : 1 < m)
    {α : ℝ≥0} (ha : 0 < α) (he : (b:ℝ) ^ (α:ℝ) ≤ m) :
    (α : ℝ≥0∞) ≤ dimH (range (encode h)) := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr ((zero_lt_one.trans hm).trans_le h)
  exact separated_dimension (D := 2*b) (fun hp hd => gap h hs hp hd)
    (by positivity) bp hm ha he

/-- The number of digits can be an arbitrarily small fixed fraction of
the base, while the dimension tends to one as the base grows. -/
theorem choose_bases {δ α : ℝ} (hd : 0 < δ) (ha : α < 1) :
    ∃ m b : ℕ, 1 < m ∧ m ≤ b ∧ (m:ℝ)/b < δ ∧ (b:ℝ) ^ α ≤ m := by
  obtain ⟨L, hL⟩ := exists_nat_gt (max 1 δ⁻¹)
  obtain ⟨hL1, hLd⟩ := max_lt_iff.mp hL
  have Lgt : 1 < L := by exact_mod_cast hL1
  have Lpos : (0:ℝ) < L := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (((L:ℝ)^α) ^ ((1-α)⁻¹)))
  obtain ⟨hm1, hmL⟩ := max_lt_iff.mp hm
  have mgt : 1 < m := by exact_mod_cast hm1
  have mpos : (0:ℝ) < m := by linarith
  refine ⟨m, L*m, mgt, Nat.le_mul_of_pos_left m (by omega), ?_, ?_⟩
  · rw [Nat.cast_mul, div_lt_iff₀ (by positivity)]
    have e : 1 < δ * L := (inv_lt_iff_one_lt_mul₀' hd).mp hLd
    simpa [mul_assoc] using mul_lt_mul_of_pos_right e mpos
  · have hi : 0 < 1-α := by linarith
    have h := Real.rpow_le_rpow (by positivity) hmL.le hi.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hi.ne', Real.rpow_one] at h
    rw [Nat.cast_mul, Real.mul_rpow Lpos.le mpos.le]
    apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg mpos.le α)).trans
    rw [← Real.rpow_add mpos, sub_add_cancel, Real.rpow_one]

end SpecialNumbers.Coding
end
