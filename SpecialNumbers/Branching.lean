module

public import SpecialNumbers.Scene

/-!
# The number of unrestricted children

Given any exponent β less than one, the dominant base B can be
chosen so that B^β children are available on every unrestricted step.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Set

def Grid.Branches (g : Grid) (M : ℕ) : Prop :=
  ∀ (n : ℕ) (m : ℤ), ∃ f : Fin M → ℤ, Function.Injective f ∧ ∀ j, g.link n m (f j)

namespace Scene
variable {k o : ℕ} {U : Set ℝ} (g : Scene k U o)

def B := g.A^k

theorem B_gt : 1 < g.B := one_lt_pow₀ g.ha g.hk.ne'

theorem big : (1:ℝ) < g.B := by exact_mod_cast g.B_gt

theorem bp : (0:ℝ) < g.B := zero_lt_one.trans g.big

theorem scale (i : ℕ) :
    (g.B:ℝ)^(g.N+i) ≤ g.s i ∧ g.s i ≤ 2*(g.B:ℝ)^(g.N+i) := by
  rw [B, Nat.cast_pow, g.freq]
  exact sandwich g.ha g.hk g.small_offset (g.hn.trans_le (Nat.le_add_right _ _))

theorem enough {M : ℕ} (many : 2*((M:ℝ)+2) ≤ g.w*g.B) : g.Branches M := by
  intro n m
  apply g.count (g.sp (n+1))
  apply le_of_mul_le_mul_left _ (g.sp n)
  rw [mul_left_comm, g.length_eq]
  have lo := mul_le_mul_of_nonneg_right (g.scale (n+1)).1 g.wp.le
  rw [← add_assoc, pow_succ] at lo
  linarith [mul_le_mul_of_nonneg_left (g.scale n).2
      (by positivity : 0 ≤ (M:ℝ)+2),
    mul_le_mul_of_nonneg_right many (pow_nonneg g.bp.le (g.N+n))]

def Rich (M : ℕ) : Prop := 2*((M:ℝ)+2) ≤ g.e*g.B

theorem Rich.branches {M : ℕ} {g : Scene k U o} (rich : g.Rich M) : g.Branches M :=
  g.enough (rich.trans (mul_le_mul_of_nonneg_right g.e_lt_w.le g.bp.le))

theorem abundant (sm : o ≤ 2) (C : ℝ) (hc : C < 1) (hk : 0 < k)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    ∃ (g : Scene k U o) (M : ℕ), 1 < M ∧ (g.B:ℝ)^C ≤ M ∧ g.Rich M := by
  obtain ⟨p,l,h,lt,safe,loc⟩ := local_band ho hn hu
  obtain ⟨m,A,hm,ma,small,power⟩ := Coding.choose_bases
    (show 0 < p.e/100 by linarith [p.ep]) hc
  have ha : 1 < A := hm.trans_le ma
  have ap : (0:ℝ) < A := by positivity
  have mp : (1:ℝ) < m := by exact_mod_cast hm
  have cp : (m:ℝ) < p.e/100 * A := (div_lt_iff₀ ap).mp small
  have grow : (A:ℝ) ≤ (A:ℝ)^k := le_self_pow₀ (by exact_mod_cast ha.le) hk.ne'
  have rapid : 10 < p.e*(A:ℝ)^k := by
    linarith [mul_le_mul_of_nonneg_left grow p.ep.le]
  obtain ⟨g,pg,ag⟩ := start lt safe sm loc hu ha hk rapid
  have eb : (g.B:ℝ) = (A:ℝ)^k := by rw [B,ag,Nat.cast_pow]
  have ew : g.e = p.e := by rw [pg]
  have strong : 1 < m^k := one_lt_pow₀ hm hk.ne'
  refine ⟨g, m^k, strong, ?_, ?_⟩
  · rw [eb, Nat.cast_pow, ← Real.rpow_pow_comm ap.le]
    exact pow_le_pow_left₀ (by positivity) power k
  · have ratio : (m:ℝ)^k / (A:ℝ)^k < p.e/100 := by
      rw [← div_pow]
      have le : (m:ℝ)/A ≤ 1 := (div_le_one ap).mpr (by exact_mod_cast ma)
      exact (pow_le_of_le_one (by positivity) le hk.ne').trans_lt small
    have large : (1:ℝ) < (m:ℝ)^k := one_lt_pow₀ mp hk.ne'
    unfold Rich
    rw [Nat.cast_pow, ew, eb]
    linarith [(div_lt_iff₀ (pow_pos ap k)).mp ratio]

theorem available (C : ℝ) (hc : C < 1) (hk : 0 < k)
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|) :
    ∃ (g : Scene k U) (M : ℕ), 1 < M ∧ (g.B:ℝ)^C ≤ M ∧ g.Branches M := by
  obtain ⟨s,M,high,power,rich⟩ := abundant (o := 0) (by decide) C hc hk ho hn hu
  exact ⟨s,M,high,power,rich.branches⟩

end Scene
end SpecialNumbers.Layers
end
