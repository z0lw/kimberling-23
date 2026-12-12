module

public import SpecialNumbers.PowerSum
public import Mathlib.Combinatorics.Pigeonhole

/-!
# A finite obstruction from equally spaced shifts

Any k shifts of a word of order less than k are dependent. If the word
shadows the reference set, k+1 blocks sharing the same offsets and errors
would instead force independence by two Vandermonde systems.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Matrix Finset Fast

theorem shifts_relation {u : ℕ → ℝ} {d k : ℕ} {c : Fin d → ℝ}
    (law : FullLaw u d c) (small : d < k) (s : Fin k → ℕ) :
    ∃ a : Fin k → ℝ, a ≠ 0 ∧ ∀ i : ℕ, ∑ j : Fin k, a j * u (i+s j) = 0 := by
  let E : LinearRecurrence ℝ := ⟨d,c⟩
  let w (j : Fin k) (n : ℕ) := u (n+s j)
  have valid (j : Fin k) : w j ∈ E.solSpace := by
    intro i
    change u (i + d + s j) = ∑ t, c t * u (i+t.val+s j)
    simp_rw [add_right_comm i _ (s j)]
    exact law (i+s j)
  let v (j : Fin k) : E.solSpace := ⟨w j, valid j⟩
  let z (j : Fin k) := E.toInit (v j)
  have dep : ¬ LinearIndependent ℝ z := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at le
    exact small.not_ge le
  obtain ⟨a, eq, j, h⟩ := Fintype.not_linearIndependent_iff.mp dep
  have zero : ∑ j, a j • v j = 0 := by
    apply E.toInit.injective
    rw [map_sum, map_zero]
    simp_rw [map_smul]
    exact eq
  refine ⟨a, fun e => h (congrFun e j), fun i => ?_⟩
  have aux := congrArg E.solSpace.subtype zero
  rw [map_sum, map_zero] at aux
  simp_rw [map_smul] at aux
  have h0 := congrFun aux i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  exact h0

theorem spaced_relation {u : ℕ → ℝ} {d k : ℕ} {c : Fin d → ℝ}
    (law : FullLaw u d c) (small : d < k) (L : ℕ) :
    ∃ a : Fin k → ℝ, a ≠ 0 ∧ ∀ i : ℕ, ∑ j : Fin k, a j * u (i+j.val*L) = 0 :=
  shifts_relation law small (fun j => j.val*L)

theorem repetition {α β : Type} [Fintype α] [Fintype β] {k : ℕ} (f : α → β)
    (big : Fintype.card β * k < Fintype.card α) :
    ∃ e : Fin (k+1) ↪ α, ∀ i, f (e i) = f (e 0) := by
  classical
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f big
  let F := univ.filter fun x => f x = y
  have h : Fintype.card (Fin (k+1)) ≤ Fintype.card F := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hy
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let g : Fin (k+1) ↪ α := e.trans (Function.Embedding.subtype (· ∈ F))
  have hit (i) : f (g i) = y := (mem_filter.mp (e i).property).2
  exact ⟨g, fun i => (hit i).trans (hit 0).symm⟩

/-- Expand each row as a polynomial of degree at most k in the row scale
R. Distinct row scales determine its coefficients. The k nonconstant
coefficients give a second Vandermonde system in the column scales x. -/
theorem double_vandermonde {k : ℕ} {R : Fin (k+1) → ℝ} {x : Fin k → ℝ}
    (hr : Function.Injective R) (hx : Function.Injective x) (nz : ∀ j, x j ≠ 0)
    (a E : Fin k → ℝ)
    (eq : ∀ i : Fin (k+1), ∑ j : Fin k,
      a j * (E j + ∑ h : Fin k, (R i * x j)^(h.val+1)) = 0) : a = 0 := by
  let z (h : Fin k) := ∑ j : Fin k, a j * x j ^ (h.val+1)
  let b : Fin (k+1) → ℝ := Fin.cons (∑ j, a j * E j) z
  have first : b = 0 := by
    apply eq_zero_of_forall_index_sum_mul_pow_eq_zero hr
    intro i
    rw [Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ,
      Fin.val_succ, z, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun h j : Fin k =>
      a j * x j ^ (h.val+1) * R i ^ (h.val+1)), ← Finset.sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (eq i)
    rw [mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun h _ => by rw [mul_pow]; ring)
  have second : (fun j => a j * x j) = 0 := by
    apply eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
    intro h
    have zero : z h = 0 := by simpa [b] using congrFun first h.succ
    refine Eq.trans (sum_congr rfl fun j _ => ?_) zero
    rw [pow_succ]
    ring
  funext j
  exact (mul_eq_zero.mp (congrFun second j)).resolve_right (nz j)

end SpecialNumbers.Layers
end
