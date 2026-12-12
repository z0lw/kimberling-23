module

public import SpecialNumbers.FixedRatio
public import Mathlib.NumberTheory.Transcendental.Liouville.Residual

/-!
# Liouville points in a geometric family

On a separated binary digit set, finite truncations have rational
images under our fractional linear map. Every truncation can be
perturbed, however slightly, by changing one late digit. Thus the
open tests for Liouville approximation pull back to dense open sets.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Coding
open Set Metric Filter
open scoped Topology Classical

abbrev Digits := ℕ → Fin 2

def cut (x : Digits) (n : ℕ) : Digits := fun i => if i < n then x i else 0

theorem cut_limit (x : Digits) : Tendsto (cut x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop i] with n h
  simp [cut, h]

theorem other_limit (x : Digits) :
    ∃ y : ℕ → Digits, Tendsto y atTop (𝓝 x) ∧ ∀ n, y n ≠ x := by
  choose v hv using fun n => exists_ne (x n)
  refine ⟨fun n => Function.update x n (v n), tendsto_pi_nhds.mpr (fun i => ?_), ?_⟩
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ne_atTop i] with n h
    exact Function.update_of_ne h.symm _ _
  · intro n h
    exact hv n (by simpa only [Function.update_self] using congrFun h n)

theorem liouville_preimage {f : Digits → ℝ} (cont : Continuous f)
    (inj : Function.Injective f)
    (rat : ∀ x n, ∃ q : ℚ, (q : ℝ) = f (cut x n)) :
    Dense {x | Liouville (f x)} := by
  let O (n : ℕ) := ⋃ (a : ℤ) (b : ℤ) (_ : 1 < b),
    ball ((a:ℝ) / b) (1 / (b:ℝ)^n) \ {(a:ℝ) / b}
  change Dense (f ⁻¹' {x | Liouville x})
  rw [setOfPred_liouville_eq_iInter_iUnion, preimage_iInter]
  refine dense_iInter_of_isOpen (fun n => IsOpen.preimage cont ?_) ?_
  · exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_ball.inter isClosed_singleton.isOpen_compl
  intro n
  change Dense (f ⁻¹' O n)
  apply dense_iff_inter_open.mpr
  rintro V o ⟨x, hx⟩
  obtain ⟨k, hk⟩ := ((cut_limit x).eventually (o.eventually_mem hx)).exists
  let y := cut x k
  obtain ⟨q, hq⟩ := rat x k
  let a : ℤ := q.num * 2
  let b : ℤ := q.den * 2
  have hb : 1 < b := by have := q.den_pos; unfold b; omega
  have eq : f y = (a:ℝ)/b := by
    unfold y
    rw [← hq, Rat.cast_def]
    dsimp [a, b]
    push_cast
    rw [mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]
  obtain ⟨w, hw, ne⟩ := other_limit y
  have bp : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hball := (cont.continuousAt.tendsto.comp hw).eventually
    (ball_mem_nhds (f y) (by positivity : (0:ℝ) < 1/(b:ℝ)^n))
  obtain ⟨j, jv, jb⟩ := ((hw.eventually (o.eventually_mem hk)).and hball).exists
  refine ⟨w j, jv, ?_⟩
  change f (w j) ∈ O n
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, by
    rw [← eq]
    exact ⟨jb, fun e => ne j (inj e)⟩⟩⟩⟩

theorem cut_rational {B : ℕ} (h : 2 ≤ B) (x : Digits) (n : ℕ) :
    ∃ q : ℚ, (q:ℝ) = encode h (cut x n) := by
  have tail0 : encode h (tail (cut x n) n) = 0 := by
    simp [encode, Real.ofDigits, Real.ofDigitsTerm, tail, cut]
  obtain ⟨a, ha⟩ := shift h (cut x n) n
  rw [tail0, add_zero] at ha
  refine ⟨(a:ℚ) / B^n, ?_⟩
  push_cast
  rw [div_eq_iff (by positivity), mul_comm, ha]

theorem encode_continuous {B : ℕ} (h : 2 ≤ B) :
    Continuous (encode h) := by
  have c : Continuous (fun x : Digits => fun i => (x i).castLE h) :=
    continuous_pi fun i => (continuous_of_discreteTopology (f := Fin.castLE h)).comp
      (continuous_apply i)
  exact Real.continuous_ofDigits.comp c

theorem liouville_coding {B : ℕ} (h : 2 ≤ B) (hs : (2:ℝ)/B ≤ 1/2)
    (a : ℤ) {d : ℕ} (hd : 0 < d)
    (hn : ∀ x : Digits, ((a:ℝ) - encode h x) / d ≠ 0) :
    ∃ x : Digits, Liouville ((((a:ℝ) - encode h x) / d)⁻¹) := by
  let f := fun x : Digits => (((a:ℝ) - encode h x)/d)⁻¹
  have cont : Continuous f :=
    ((continuous_const.sub (encode_continuous h)).div_const (d:ℝ)).inv₀ hn
  have inj : Function.Injective f := by
    intro x y eq
    apply injective h (by simpa using hs)
    dsimp only [f] at eq
    rw [inv_inj, div_left_inj₀ (by positivity), sub_right_inj] at eq
    exact eq
  have rat (x : Digits) (n : ℕ) : ∃ q : ℚ, (q:ℝ) = f (cut x n) := by
    obtain ⟨q, eq⟩ := cut_rational h x n
    exact ⟨(((a:ℚ)-q)/d)⁻¹, by simp [f, eq]⟩
  exact (liouville_preimage cont inj rat).nonempty

end SpecialNumbers.Coding

namespace SpecialNumbers
open Set Coding

theorem fixed_ratio_liouville {b : ℕ} (hb : 1 < b) {U : Set ℝ}
    (ho : IsOpen U) (hn : U.Nonempty) (hu : ∀ r ∈ U, 1 < |r|)
    (upper : ∀ r ∈ U, |r| < (b:ℝ)) :
    ∃ r ∈ U, Ratio b r ∧ Liouville r := by
  obtain ⟨a, d, B, h, hd, hs, all⟩ := fixed_ratio_family hb ho hn hu upper
  obtain ⟨x, hx⟩ := liouville_coding h hs a hd (fun x => (all x).1)
  exact ⟨_, (all x).2.1, (all x).2.2, hx⟩

end SpecialNumbers
end
