module

public import SpecialNumbers.Restriction
public import SpecialNumbers.Dimension
public import Mathlib.Topology.Instances.Irrational

/-!
# Localizing the construction on either side of zero

The first tile is chosen inside an arbitrary open set of outer slopes in
the coordinate x = −1/r. The scales are the reference word after a shift
N, chosen late enough to fit the initial tile. An optional translation
of at most two units allows the two signs to have the same exact order.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set Metric Filter
open scoped Topology

def slope (x : ℝ) := (-x)⁻¹

def separated_offsets (p : Band) (V : Set ℝ) : Prop :=
  ∀ j : Fin 3, ∃ z : ℤ, ∀ x ∈ V,
    (z:ℝ)+2*p.a+p.e < -((j.val:ℝ)+1)*x ∧ -((j.val:ℝ)+1)*x < (z:ℝ)+1-2*p.a-p.e

theorem local_band {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hu : ∀ r ∈ U, 1 < |r|) :
    ∃ (p : Band) (l h : ℝ), l < h ∧ separated_offsets p (Icc l h) ∧
      ∀ x ∈ Icc l h, slope x ∈ U ∧ p.a+p.w < |x| ∧ |x| < p.T := by
  obtain ⟨r,irr,hr⟩ := dense_irrational.exists_mem_open ho hn
  change Irrational r at irr
  have gt := hu r hr
  let x := -r⁻¹
  have eq : slope x = r := by simp [slope,x]
  have small : |x| < 1 := by
    rw [show x = -r⁻¹ from rfl, abs_neg, abs_inv]
    exact inv_lt_one_of_one_lt₀ gt
  have pos : 0 < |x| := by
    rw [show x = -r⁻¹ from rfl, abs_neg, abs_inv]
    exact inv_pos.mpr (by linarith)
  let c (j : Fin 3) := -((j.val:ℝ)+1)
  let z (j) := ⌊c j * x⌋
  have gap : ∀ᶠ d : ℝ in 𝓝 0, ∀ j, (z j:ℝ)+3*d < c j*x ∧ c j*x < (z j:ℝ)+1-3*d := by
    apply eventually_all.mpr
    intro j
    have ix : Irrational (c j*x) := by
      have ir := irr.inv.neg.natCast_mul (Nat.succ_ne_zero j.val)
      simpa only [x,c,neg_mul,Nat.cast_succ] using ir.neg
    have lower := (Int.floor_le (c j*x)).lt_of_ne (ix.ne_int (z j)).symm
    have upper : c j*x < (z j:ℝ)+1 := Int.lt_floor_add_one _
    have b : ContinuousAt (fun d : ℝ => 3*d) 0 := continuousAt_const.mul continuousAt_id
    exact ((continuousAt_const.add b).eventually_lt continuousAt_const
      (by simpa using lower : (z j:ℝ)+3*(0:ℝ) < c j*x)).and
      (continuousAt_const.eventually_lt (continuousAt_const.sub b)
        (by simpa using upper : c j*x < (z j:ℝ)+1-3*(0:ℝ)))
  obtain ⟨δ,δp,safe⟩ := Metric.eventually_nhds_iff.mp gap
  let d := min δ (min |x| (1-|x|))/300
  have dp : 0 < d := div_pos (lt_min δp (lt_min pos (by linarith))) (by norm_num)
  have a1 : 300*d ≤ |x| := by
    have := (min_le_right δ (min |x| (1-|x|))).trans (min_le_left _ _)
    unfold d
    linarith
  have a2 : 300*d ≤ 1-|x| := by
    have := (min_le_right δ (min |x| (1-|x|))).trans (min_le_right _ _)
    unfold d
    linarith
  have ld : 200*d < |x| := by linarith
  have hd : |x| + 200*d < 1 := by linarith
  have dt : d^5 < d := by
    rw [show 5 = 4+1 by decide, pow_succ]
    exact mul_lt_of_lt_one_left dp (pow_lt_one₀ dp.le (by linarith) (by decide))
  let p : Band := ⟨d, |x|+d^5, dp, by linarith [pow_pos dp 5], by linarith⟩
  have lo : p.a+p.w < |x| := by simp only [p, Band.w, Band.a]; linarith [pow_pos dp 5]
  have hi : |x| < p.T := lt_add_of_pos_right _ (pow_pos dp 5)
  have mem : slope x ∈ U := eq.symm ▸ hr
  have cont : ContinuousAt slope x :=
    (continuousAt_id.neg).inv₀ (neg_ne_zero.mpr (abs_pos.mp pos))
  have hits : ∀ᶠ y in 𝓝 x, slope y ∈ U := cont.preimage_mem_nhds (ho.mem_nhds mem)
  have near : ∀ᶠ y in 𝓝 x, slope y ∈ U ∧ p.a+p.w < |y| ∧ |y| < p.T :=
    hits.and ((continuousAt_const.eventually_lt continuousAt_id.abs lo).and
      (continuousAt_id.abs.eventually_lt continuousAt_const hi))
  have middle := safe (y := d) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos dp]
    have := min_le_left δ (min |x| (1-|x|))
    unfold d
    linarith)
  have bound : 2*p.a + p.e < 3*d := by
    have h : p.e < d := p.e_lt
    linarith [p.a_small]
  have extra : ∀ᶠ y in 𝓝 x, ∀ j,
      (z j:ℝ)+2*p.a+p.e < c j*y ∧ c j*y < (z j:ℝ)+1-2*p.a-p.e := by
    apply eventually_all.mpr
    intro j
    have ct : ContinuousAt (fun y => c j*y) x := continuousAt_const.mul continuousAt_id
    exact (continuousAt_const.eventually_lt ct
      (by linarith [(middle j).1] : (z j:ℝ)+2*p.a+p.e < c j*x)).and
      (ct.eventually_lt continuousAt_const
        (by linarith [(middle j).2] : c j*x < (z j:ℝ)+1-2*p.a-p.e))
  obtain ⟨ε, ep, hε⟩ := nhds_basis_closedBall.mem_iff.mp (near.and extra)
  rw [Real.closedBall_eq_Icc] at hε
  exact ⟨p, x-ε, x+ε, by linarith, fun j => ⟨z j,fun _ h => (hε h).2 j⟩,fun _ h => (hε h).1⟩

structure Scene (k : ℕ) (U : Set ℝ) (off : ℕ := 0) extends Grid where
  A : ℕ
  N : ℕ
  root : ℤ
  ha : 1 < A
  hk : 0 < k
  hn : 0 < N
  small_offset : off ≤ 2
  freq : ∀ n, s n = ((Q A k (N+n)+off:ℕ) : ℝ)
  safe : separated_offsets toGrid.toBand (toGrid.cell 0 root)
  rapid : 10 < toGrid.e * (A:ℝ)^k
  outside : ∀ r ∈ U, 1 < |r|
  inside : ∀ x ∈ toGrid.cell 0 root, slope x ∈ U ∧ toGrid.a+toGrid.w < |x| ∧ |x| < toGrid.T

theorem sandwich {A k o : ℕ} (ha : 1 < A) (hk : 0 < k) (sm : o ≤ 2) {n : ℕ} (hn : 0 < n) :
    ((A:ℝ)^k)^n ≤ ((Q A k n+o:ℕ):ℝ) ∧ ((Q A k n+o:ℕ):ℝ) ≤ 2*((A:ℝ)^k)^n := by
  rw [← pow_mul, mul_comm k n, pow_mul]
  have := Q_lower (A := A) hk n
  have := Q_tight ha k hn
  exact ⟨by exact_mod_cast (show (A^n)^k ≤ Q A k n + o by omega),
    by exact_mod_cast (show Q A k n+o ≤ 2*(A^n)^k by omega)⟩

theorem start {U : Set ℝ} {p : Band} {l h : ℝ} (lt : l < h)
    (safe : separated_offsets p (Icc l h)) {o : ℕ} (sm : o ≤ 2)
    (loc : ∀ x ∈ Icc l h, slope x ∈ U ∧ p.a+p.w < |x| ∧ |x| < p.T)
    (hu : ∀ r ∈ U, 1 < |r|) {A k : ℕ} (ha : 1 < A) (hk : 0 < k)
    (rapid : 10 < p.e * (A:ℝ)^k) :
    ∃ g : Scene k U o, g.toGrid.toBand = p ∧ g.A = A := by
  let B := (A:ℝ)^k
  have big : 1 < B := one_lt_pow₀ (by exact_mod_cast ha) hk.ne'
  obtain ⟨N, hn, long⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_pow_atTop_atTop_of_one_lt big).atTop_mul_const (sub_pos.mpr lt)).eventually
      (eventually_gt_atTop 3))).exists
  let s := fun i => ((Q A k (N+i)+o:ℕ):ℝ)
  have hs (i) : B^(N+i) ≤ s i ∧ s i ≤ 2*B^(N+i) :=
    sandwich ha hk sm (by omega)
  have sp (i) : 0 < s i := (pow_pos (by linarith) _).trans_le (hs i).1
  have jump (i) : 4*s i < p.e*s (i+1) := by
    have lo := mul_le_mul_of_nonneg_left (hs (i+1)).1 p.ep.le
    rw [← add_assoc, pow_succ] at lo
    have e : 10 < p.e*B := rapid
    have z := pow_pos (by linarith : 0 < B) (N+i)
    linarith [mul_lt_mul_of_pos_right e z, (hs i).2]
  have room : (↑(1:ℕ):ℝ)+2 ≤ s 0*(h-l) := by
    have hl := mul_le_mul_of_nonneg_right (hs 0).1 (sub_nonneg.mpr lt.le)
    change 3 < B^N * (h-l) at long
    norm_num at hl ⊢
    linarith
  obtain ⟨f, _, good⟩ := p.count (sp 0) room
  let g : Grid := ⟨p,s,sp,jump⟩
  have ok : separated_offsets p (g.cell 0 (f 0)) := by
    intro j
    obtain ⟨z,hz⟩ := safe j
    exact ⟨z, fun x hx => hz x (good 0 hx)⟩
  exact ⟨⟨g,A,N,f 0,ha,hk,hn,sm,fun _ => rfl,ok,rapid,hu,fun x hx => loc x (good 0 hx)⟩,rfl,rfl⟩

end SpecialNumbers.Layers
end
