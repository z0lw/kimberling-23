module

public import SpecialNumbers.Interval

/-!
# Finite Hankel rank and short seeds

Minimal order makes the leading square matrix invertible. This proof
propagates an alleged shorter relation directly inside a finite block.
It does not posit any growth or integrality of an arbitrary extension.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Fast
open Matrix Finset

def Law (u : ℕ → ℝ) (n d : ℕ) (c : Fin d → ℝ) : Prop :=
  ∀ i < n, u (i+d) = ∑ j : Fin d, c j * u (i+j.val)

def initial (u : ℕ → ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u (i.val+j.val)

variable {u : ℕ → ℝ} {n d : ℕ} {c : Fin d → ℝ}

theorem Law.singular (h : Law u n d c) : Singular u d n :=
  singular_iff.mpr (relation_on (Set.Iio n) c h)

theorem monic_of_singular (h : Singular u d n) :
    ∃ t ≤ d, ∃ a : Fin t → ℝ, Law u n t a := by
  obtain ⟨a, ne, rel⟩ := singular_iff.mp h
  exact monic_on (Set.Iio n) a ne rel

theorem propagate (h : Law u n d c) (a : Fin d → ℝ)
    (hz : (initial u d) *ᵥ a = 0) :
    ∀ i < n, ∑ j : Fin d, u (i+j.val) * a j = 0 := by
  let z (i : ℕ) := ∑ j : Fin d, u (i+j.val) * a j
  have diff (k : ℕ) (hk : k+d < n) : z (k+d) = ∑ j : Fin d, c j * z (k+j.val) := by
    unfold z
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun j i : Fin d =>
      c j * (u (k+j.val+i.val) * a i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k+d+i.val = k+i.val+d by omega, h _ (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k+i.val+j.val = k+j.val+i.val by omega, mul_assoc]
  intro i
  change i < n → z i = 0
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases small : i < d
    · exact congrFun hz ⟨i, small⟩
    · rw [← Nat.sub_add_cancel (le_of_not_gt small), diff _ (by omega)]
      exact Finset.sum_eq_zero fun j _ => by rw [ih _ (by omega) (by omega), mul_zero]

theorem nontrivial_kernel {t : ℕ} (bad : (initial u t).det = 0) :
    ∃ a : Fin t → ℝ, a ≠ 0 ∧ initial u t *ᵥ a = 0 := by
  have ker : LinearMap.ker (initial u t).mulVecLin ≠ ⊥ := by
    rw [ne_eq, LinearMap.ker_eq_bot]
    change ¬ Function.Injective (initial u t).mulVec
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, bad]
    simp
  obtain ⟨a, mem, ne⟩ := (Submodule.ne_bot_iff _).mp ker
  exact ⟨a, ne, mem⟩

theorem initial_invertible (h : Law u n d c)
    (minimal : ∀ t < d, ¬ Singular u t n) : (initial u d).det ≠ 0 := by
  cases d with
  | zero => simp
  | succ d =>
    intro bad
    obtain ⟨a, ne, mem⟩ := nontrivial_kernel bad
    exact minimal d (Nat.lt_succ_self d) (singular_iff.mpr ⟨a, ne, propagate h a mem⟩)

/-- A singular strip always truncates to a uniquely identifiable law.
Positivity of the first symbol excludes order zero. -/
theorem short_seed (hs : Singular u d n) (hu : 0 < u 0) (hn : 0 < n) :
    ∃ t ≤ d, 0 < t ∧ (initial u t).det ≠ 0 ∧ ∃ a : Fin t → ℝ, Law u n t a := by
  classical
  have ex : ∃ k, Singular u k n := ⟨d, hs⟩
  let t := Nat.find ex
  have ht : t ≤ d := Nat.find_min' ex hs
  have least : ∀ s < t, ¬ Singular u s n := fun _ le => Nat.find_min ex le
  obtain ⟨k, hk, a, law⟩ := monic_of_singular (Nat.find_spec ex)
  have e : k = t := le_antisymm hk (Nat.find_min' ex law.singular)
  subst k
  refine ⟨t, ht, ?_, initial_invertible law least, a, law⟩
  by_contra! bad
  have z : t = 0 := by omega
  have law0 : ∃ b : Fin 0 → ℝ, Law u n 0 b := by
    exact Eq.mp (congrArg (fun i => ∃ b, Law u n i b) z) ⟨a, law⟩
  obtain ⟨_, init⟩ := law0
  have h0 := init 0 hn
  simp at h0
  exact hu.ne' h0

end SpecialNumbers.Fast
end
