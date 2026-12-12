module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Order.KonigLemma
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite Gram determinants and homogeneous linear recurrences

The coefficients and even the order of a relation supplied by a singular
finite matrix may depend on the length of the prefix.  The descending chain
argument below removes that dependence.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Matrix Finset

/-- Ordinary homogeneous linear recurrence with constant real coefficients. -/
def Recurrent (u : ℕ → ℝ) : Prop := ∃ E : LinearRecurrence ℝ, E.IsSolution u

/-- A Hankel strip with n rows and d+1 columns. -/
def strip (u : ℕ → ℝ) (d n : ℕ) : Matrix (Fin n) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => u (i.val + j.val)

/-- A scalar test using only entries numbered 0 through n+d-1. -/
def Singular (u : ℕ → ℝ) (d n : ℕ) : Prop :=
  ((strip u d n)ᵀ * strip u d n).det = 0

theorem mem_strip_ker {u : ℕ → ℝ} {d n : ℕ} (a : Fin (d+1) → ℝ) :
    a ∈ LinearMap.ker (strip u d n).mulVecLin ↔
      ∀ i : ℕ, i < n → ∑ j : Fin (d+1), u (i+j.val) * a j = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro e i hi
    exact congrFun e ⟨i, hi⟩
  · intro e
    funext i
    exact e i.val i.isLt

theorem singular_iff_ker {u : ℕ → ℝ} {d n : ℕ} :
    Singular u d n ↔ LinearMap.ker (strip u d n).mulVecLin ≠ ⊥ := by
  rw [← Matrix.ker_mulVecLin_transpose_mul_self]
  rw [ne_eq, LinearMap.ker_eq_bot]
  change _ ↔ ¬ Function.Injective ((strip u d n)ᵀ * strip u d n).mulVec
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  rfl

theorem singular_iff {u : ℕ → ℝ} {d n : ℕ} :
    Singular u d n ↔ ∃ a : Fin (d+1) → ℝ, a ≠ 0 ∧
      ∀ i : ℕ, i < n → ∑ j : Fin (d+1), u (i+j.val) * a j = 0 := by
  simp only [singular_iff_ker, Submodule.ne_bot_iff, mem_strip_ker, and_comm]

theorem smaller_ker {u : ℕ → ℝ} {d : ℕ} :
    Antitone (fun n => LinearMap.ker (strip u d n).mulVecLin) := by
  intro n m h a ha
  exact (mem_strip_ker a).mpr fun i hi => (mem_strip_ker a).mp ha i (hi.trans_le h)

theorem monic_on (S : Set ℕ) {u : ℕ → ℝ} {d : ℕ} (a : Fin (d+1) → ℝ)
    (ha : a ≠ 0) (rel : ∀ i ∈ S, ∑ j : Fin (d+1), u (i+j.val) * a j = 0) :
    ∃ t ≤ d, ∃ c : Fin t → ℝ, ∀ i ∈ S, u (i+t) = ∑ j : Fin t, c j * u (i+j.val) := by
  induction d with
  | zero =>
    have h : a 0 ≠ 0 := by
      intro h0
      exact ha (funext fun j => by rw [show j = 0 by omega]; exact h0)
    refine ⟨0, le_rfl, fun _ => 0, ?_⟩
    intro i hiS
    have hi : u i * a 0 = 0 := by simpa using rel i hiS
    simpa using (mul_eq_zero.mp hi).resolve_right h
  | succ d ih =>
    by_cases last : a (Fin.last (d+1)) = 0
    · apply (show (∃ t ≤ d, ∃ c : Fin t → ℝ, ∀ i ∈ S,
        u (i+t) = ∑ j : Fin t, c j * u (i+j.val)) → _ from
        fun ⟨t, le, e⟩ => ⟨t, Nat.le_succ_of_le le, e⟩)
      refine ih (fun j => a j.castSucc) ?_ ?_
      · intro z
        apply ha
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · exact last
        · exact congrFun z i
      · intro i hiS
        simpa [Fin.sum_univ_castSucc (n := d+1), last] using rel i hiS
    · refine ⟨d+1, le_rfl, fun j => -a j.castSucc / a (Fin.last (d+1)), ?_⟩
      intro i hiS
      change u (i + (d+1)) =
        ∑ j : Fin (d+1), -a j.castSucc / a (Fin.last (d+1)) * u (i+j.val)
      simp_rw [div_mul_eq_mul_div, neg_mul, mul_comm (a _), div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← div_eq_mul_inv, eq_div_iff last]
      have e := rel i hiS
      rw [Fin.sum_univ_castSucc] at e
      simp only [Fin.val_castSucc, Fin.val_last] at e
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)

theorem recurrence_of_relation {u : ℕ → ℝ} {d : ℕ} (a : Fin (d+1) → ℝ)
    (ha : a ≠ 0) (rel : ∀ i, ∑ j : Fin (d+1), u (i+j.val) * a j = 0) :
    Recurrent u := by
  obtain ⟨t, _, c, e⟩ := monic_on Set.univ a ha (fun i _ => rel i)
  exact ⟨⟨t, c⟩, fun i => e i (Set.mem_univ i)⟩

theorem relation_on (S : Set ℕ) {u : ℕ → ℝ} {d : ℕ} (c : Fin d → ℝ)
    (he : ∀ i ∈ S, u (i+d) = ∑ j : Fin d, c j * u (i+j.val)) :
    ∃ a : Fin (d+1) → ℝ, a ≠ 0 ∧
      ∀ i ∈ S, ∑ j : Fin (d+1), u (i+j.val) * a j = 0 := by
  let a : Fin (d+1) → ℝ := Fin.snoc (α := fun _ => ℝ) c (-1)
  refine ⟨a, ?_, ?_⟩
  · intro heq
    have hz := congrFun heq (Fin.last d)
    simp [a] at hz
  · intro i hi
    rw [Fin.sum_univ_castSucc]
    simp only [a, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
      mul_neg, mul_one, ← sub_eq_add_neg, sub_eq_zero]
    rw [he i hi]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem relation_of_recurrence {u : ℕ → ℝ} (hu : Recurrent u) :
    ∃ (d : ℕ) (a : Fin (d+1) → ℝ), a ≠ 0 ∧
      ∀ i, ∑ j : Fin (d+1), u (i+j.val) * a j = 0 := by
  obtain ⟨E, he⟩ := hu
  obtain ⟨a, ha, e⟩ := relation_on Set.univ E.coeffs (fun i _ => he i)
  exact ⟨E.order, a, ha, fun i => e i (Set.mem_univ i)⟩

/-- A uniform width with a singular strip at every height gives a single
    recurrence, even when the null vectors at individual heights differ. -/
theorem recurrent_iff_singular (u : ℕ → ℝ) :
    Recurrent u ↔ ∃ d : ℕ, ∀ n, Singular u d n := by
  constructor
  · intro hu
    obtain ⟨d, a, h, e⟩ := relation_of_recurrence hu
    exact ⟨d, fun _ => singular_iff.mpr ⟨a, h, fun i _ => e i⟩⟩
  · rintro ⟨d, hs⟩
    obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition (smaller_ker (u := u) (d := d))
    obtain ⟨a, ha, hne⟩ := (Submodule.ne_bot_iff _).mp (singular_iff_ker.mp (hs n))
    refine recurrence_of_relation a hne fun i => ?_
    rw [hn (n+i+1) (by omega)] at ha
    exact (mem_strip_ker a).mp ha i (by omega)

theorem Recurrent.smul {u : ℕ → ℝ} (h : Recurrent u) (c : ℝ) :
    Recurrent (fun n => c * u n) := by
  obtain ⟨E, he⟩ := h
  exact ⟨E, E.solSpace.smul_mem c (show u ∈ E.solSpace from he)⟩

theorem recurrent_progression (a b : ℝ) : Recurrent (fun n => a * n + b) := by
  refine ⟨⟨2, ![-1, 2]⟩, ?_⟩
  intro n
  simp [Fin.sum_univ_succ]
  ring

end SpecialNumbers
