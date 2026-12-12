module

public import SpecialNumbers.Score
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Real versus integer coefficients

For an integer-valued recurrent sequence, look at its shifts on their
first d coordinates. This gives a submodule of ℤ^d. Stabilization there
and uniqueness for the real recurrence produce a monic integer recurrence.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers
open Finset

/-- A monic relation among initial vectors over a Noetherian integer module. -/
theorem module_dependence {M : Type*} [AddCommGroup M] [IsNoetherian ℤ M]
    (w : ℕ → M) :
    ∃ (n : ℕ) (c : Fin n → ℤ), ∑ i : Fin n, c i • w i.val = w n := by
  let V : ℕ →o Submodule ℤ M :=
    ⟨fun n => Submodule.span ℤ (Set.range fun i : Fin n => w i.val), by
      intro n m le
      apply Submodule.span_mono
      rintro x ⟨i, rfl⟩
      exact ⟨i.castLE le, rfl⟩⟩
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition V
  have mem : w n ∈ V n := by
    rw [hn (n+1) (Nat.le_succ _)]
    exact Submodule.subset_span (Set.mem_range.mpr ⟨Fin.last n, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ
    (v := fun i : Fin n => w i.val)).mp mem
  exact ⟨n, c, hc⟩

private theorem integer_dependence {d : ℕ} (w : ℕ → Fin d → ℤ) :
    ∃ (n : ℕ) (c : Fin n → ℤ), ∀ j : Fin d, ∑ i : Fin n, c i * w i.val j = w n j := by
  obtain ⟨n, c, hc⟩ := module_dependence w
  refine ⟨n, c, fun j => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc j

theorem integer_recurrence_iff (u : ℕ → ℤ) :
    (∃ E : LinearRecurrence ℤ, E.IsSolution u) ↔
    Recurrent (fun k => (u k : ℝ)) := by
  constructor
  · rintro ⟨E, sol⟩
    refine ⟨⟨E.order, fun i => (E.coeffs i : ℝ)⟩, ?_⟩
    intro n
    have eq := congrArg (fun a : ℤ => (a : ℝ)) (sol n)
    push_cast at eq
    exact eq
  · rintro ⟨E, sol⟩
    let w : ℕ → Fin E.order → ℤ := fun i j => u (j.val + i)
    obtain ⟨n, c, hc⟩ := integer_dependence w
    let v : ℕ → ℕ → ℝ := fun i j => (u (j+i) : ℝ)
    have hv : ∀ i, v i ∈ E.solSpace := by
      intro i k
      change (u (k + E.order + i) : ℝ) = ∑ t, E.coeffs t * (u (k + t.val + i) : ℝ)
      simpa only [add_right_comm k _ i] using sol (k+i)
    let y : ℕ → ℝ := ∑ i : Fin n, (c i : ℝ) • v i.val
    have hy : y ∈ E.solSpace :=
      E.solSpace.sum_mem fun i _ => E.solSpace.smul_mem _ (hv _)
    have agree : y = v n := by
      apply (E.eq_iff_eqOn_range_order _ _ hy (hv n)).mpr
      intro j hj
      have h := congrArg (fun a : ℤ => (a : ℝ)) (hc ⟨j, mem_range.mp hj⟩)
      simpa only [y, v, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
        Int.cast_mul] using h
    refine ⟨⟨n, c⟩, ?_⟩
    intro k
    apply Int.cast_injective (α := ℝ)
    simpa only [y, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul] using (congrFun agree k).symm

/-- An explicit version with integer coefficients and no definitions of
    recurrence or of specialness on the left. -/
theorem integer_bounded_score_iff (r : ℝ) :
    (∃ f : ℕ → ℕ, (∀ i, 0 < f i) ∧ StrictMono f ∧
      ∃ (d : ℕ) (c : Fin d → ℤ), ∀ i : ℕ,
        ⌊(f (i+d) : ℝ) * r⌋ = ∑ j : Fin d, c j * ⌊(f (i+j.val) : ℝ) * r⌋) ↔
    ∃ k : ℕ, ∀ n : ℕ, score r n ≤ k := by
  rw [← bounded_score_iff, Special]
  constructor
  · rintro ⟨f, pos, mono, d, c, hc⟩
    exact ⟨f, pos, mono, (integer_recurrence_iff (fun k => ⌊(f k : ℝ) * r⌋)).mp
      ⟨⟨d, c⟩, hc⟩⟩
  · rintro ⟨f, pos, mono, rec⟩
    obtain ⟨E, sol⟩ := (integer_recurrence_iff (fun k => ⌊(f k : ℝ) * r⌋)).mpr rec
    exact ⟨f, pos, mono, E.order, E.coeffs, sol⟩

end SpecialNumbers
