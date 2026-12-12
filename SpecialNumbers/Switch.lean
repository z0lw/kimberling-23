module

public import SpecialNumbers.Chains

/-!
# Preserving a geometric tail while keeping the reference constraints

Every parent admits a child that forces the next symbol of one and the
same geometric word. Permanently choosing such children gives order one.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers.Scene
open Set Grid
variable {k : ℕ} {U : Set ℝ} (g : Scene k U)

def D := ⌈8/g.w⌉₊
def V (n : ℕ) := g.D * g.B^(g.N+n)

theorem D_pos : 0 < g.D := Nat.ceil_pos.mpr (div_pos (by norm_num) g.wp)
theorem V_pos (n) : 0 < g.V n := Nat.mul_pos g.D_pos (pow_pos (zero_lt_one.trans g.B_gt) _)

theorem D_width : 8 ≤ (g.D:ℝ)*g.w := (div_le_iff₀ g.wp).mp (Nat.le_ceil _)

theorem D_small : (g.D:ℝ)*g.e < g.w := by
  have ce : (g.D:ℝ) < 8/g.w+1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) g.wp.le)
  have le : (g.D:ℝ) * g.w < 9 := by
    have e := (lt_div_iff₀ g.wp).mp (show (g.D:ℝ)-1 < 8/g.w by linarith)
    linarith [g.w1]
  apply lt_of_mul_lt_mul_right _ g.wp.le
  linarith [mul_lt_mul_of_pos_right le g.ep, g.product, g.ep,
    mul_lt_mul_of_pos_right (by linarith [g.wide,g.dp] : g.d < g.w) g.wp]

theorem geometric (P : Cell) :
    ∃ R, R.level = P.level+1 ∧ g.Chain P R ∧
      ∀ x ∈ g.body R, Int.fract ((g.V P.level:ℝ)*x) ≤ g.a+g.w := by
  let n := P.level
  let m := P.tag
  let v := (g.V n:ℝ)
  have vp : 0 < v := Nat.cast_pos.mpr (g.V_pos n)
  have e : v = (g.D:ℝ)*(g.B:ℝ)^(g.N+n) := by simp [v,V]
  have span : 3 < v*(g.hi n m - g.lo n m) := by
    apply lt_of_mul_lt_mul_left _ (g.sp n).le
    rw [mul_left_comm, g.length_eq, e]
    linarith [mul_le_mul_of_nonneg_right g.D_width (pow_nonneg g.bp.le (g.N+n)),
      (g.scale n).2, g.sp n]
  have cap : 2 * |v| < g.w/2 * g.s (n+1) := by
    rw [abs_of_pos vp, e]
    have dpos : 0 < (g.D:ℝ) := Nat.cast_pos.mpr g.D_pos
    linarith [mul_le_mul_of_nonneg_left (g.scale n).1 dpos.le,
      mul_lt_mul_of_pos_left (g.jump n) dpos, mul_lt_mul_of_pos_right g.D_small (g.sp (n+1))]
  let z := ⌈v*g.lo n m⌉
  let u := ((z:ℝ)+g.a+g.w/2)/v
  have fst : v*g.lo n m ≤ (z:ℝ) := Int.le_ceil _
  have snd : (z:ℝ) < v*g.lo n m+1 := Int.ceil_lt_add_one _
  have a1 : g.a+g.w < 1 := by unfold Band.w; linarith [g.ap,g.t1]
  have hu : u ∈ g.cell n m := by
    exact ⟨(le_div_iff₀' vp).mpr (by linarith [g.ap,g.wp]),
      (div_le_iff₀' vp).mpr (by linarith [g.wp])⟩
  obtain ⟨j, link, est⟩ := g.refine_point hu cap
  refine ⟨⟨n+1,j⟩,rfl,g.single P link,fun x hx => ?_⟩
  obtain ⟨l,h⟩ := _root_.abs_lt.mp (est x hx)
  have value : v*u = (z:ℝ)+g.a+g.w/2 := mul_div_cancel₀ _ vp.ne'
  have fl : ⌊v*x⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith [g.ap],by linarith⟩
  change Int.fract (v*x) ≤ g.a+g.w
  rw [Int.fract, fl]
  linarith

theorem order_one {x : ℝ} (hx : x ∈ g.cell 0 g.root) (n : ℕ)
    (tail : ∀ i, Int.fract ((g.V (n+i):ℝ)*x) ≤ g.a+g.w) :
    Ratio g.B (slope x) := by
  apply (ratio_iff_arcs g.B_gt (g.outer hx)).mpr
  refine ⟨g.V n, g.V_pos n, fun i => ?_⟩
  have e : g.V n * g.B ^ i = g.V (n+i) := by
    rw [V,V,mul_assoc,← pow_add,add_assoc]
  rw [e]
  simpa [slope] using (tail i).trans_lt (g.inside x hx).2.1

theorem discard_lower (P : Cell) (v : boundedWords (k-1)) :
    ∃ R, P.level < R.level ∧ g.Chain P R ∧
      ∃ i, ∀ x ∈ g.body R, g.T < Int.fract ((v.val i:ℝ)*x) := by
  obtain ⟨D,le,i,kill⟩ := g.plan v P.level
  obtain ⟨R,lt,c,h⟩ := g.implement P D le kill
  exact ⟨R,lt,c,i,h⟩

end SpecialNumbers.Layers.Scene
end
