module

public import SpecialNumbers.Escape

/-!
# Nested intervals for the order layers

The admissible inner arc is [a,a+w] inside [0,T]. A refinement can
move the scaled position by at most two. The estimates below make the
loss explicit even in the case of a near match of frequencies.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers

structure Band where
  d : ℝ
  T : ℝ
  dp : 0 < d
  low : 100*d < T
  high : T+100*d < 1

namespace Band
variable (p : Band)

def u := p.d^2
def e := p.d^3
def a := p.d^5
def w := p.T - 3*p.a

theorem tp : 0 < p.T := by linarith [p.dp, p.low]
theorem t1 : p.T < 1 := by linarith [p.dp, p.high]
theorem small : p.d < 1/100 := by linarith [p.low, p.high]
theorem up : 0 < p.u := by unfold u; exact pow_pos p.dp _
theorem ep : 0 < p.e := by unfold e; exact pow_pos p.dp _
theorem ap : 0 < p.a := by unfold a; exact pow_pos p.dp _

theorem u_small : 100*p.u < p.d := by
  unfold u
  nlinarith [mul_pos p.dp (sub_pos.mpr p.small)]

theorem e_small : 100*p.e < p.u := by
  have h := mul_lt_mul_of_pos_right p.u_small p.dp
  unfold u at h
  unfold e u
  linarith

theorem a_small : p.a < p.e := by
  have lt : p.d^2 < 1 := by change p.u < 1; linarith [p.small, p.u_small]
  unfold a e
  rw [show 5 = 3 + 2 by decide, pow_add]
  exact mul_lt_of_lt_one_right p.ep lt

theorem wide : 99*p.d < p.w := by
  unfold w
  linarith [p.low, p.a_small, p.e_small, p.u_small, p.dp]

theorem wp : 0 < p.w := by linarith [p.dp, p.wide]
theorem wt : p.w < p.T := by unfold w; linarith [p.ap]
theorem w1 : p.w < 1 := p.wt.trans p.t1

theorem product : 20*p.e < p.d*p.w := by
  have lt := mul_lt_mul_of_pos_left p.wide p.dp
  have h := p.e_small
  unfold u at h
  linarith [p.ep]

theorem gap : (1-p.u)*(1-p.w) < 1-p.T-2*p.e := by
  have h := mul_lt_mul_of_pos_left
    (show 100*p.d < 1-p.w by linarith [p.wt, p.high]) p.up
  have eq : p.u * p.d = p.e := by unfold u e; ring
  have hw : p.w = p.T - 3*p.a := rfl
  linarith [p.ap, p.a_small, p.ep]

theorem sweep : p.T + 2*p.e < (1+p.u)*p.w := by
  have h := mul_lt_mul_of_pos_left p.wide p.up
  have eq : p.u * p.d = p.e := by unfold u e; ring
  have hw : p.w = p.T - 3*p.a := rfl
  linarith [p.a_small, p.ep]

theorem double : p.T + 4*p.d < 2*p.w := by
  unfold w
  linarith [p.low, p.a_small, p.e_small, p.u_small, p.dp]

theorem offset : 2*(2*p.a+p.e) < p.T := by
  linarith [p.low, p.a_small, p.e_small, p.u_small, p.dp]

theorem offset_small : 2*(2*p.a+p.e) + 2*p.e < p.d*p.w := by
  linarith [p.product, p.a_small, p.ep]

theorem margin : p.T + 4*p.d < 1 := by linarith [p.high, p.dp]
theorem e_lt : p.e < p.d := by linarith [p.e_small, p.u_small, p.dp]
theorem e1 : p.e < 1 := by linarith [p.e_lt, p.small]
theorem e_lt_w : p.e < p.w := by linarith [p.e_lt, p.wide, p.dp]
theorem u_lt : p.u < p.d := by linarith [p.u_small, p.dp]

end Band
end SpecialNumbers.Layers
end
