module

public import SpecialNumbers.Selection
public import Mathlib.Data.ZMod.Basic

/-!
# Correcting the closed endpoints

A closed cell can supply a value one below the true floor. If that
happens even once, the correction is determined by a single residue.
The orbit of each residue block is deterministic. Combining these
finite states with initial values over the integers gives a recurrence
for the corrected sequence sampled at any fixed stride.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Codes
open Finset

/-- If there is a spurious endpoint, choose the absolute value of the
corresponding nonzero integral multiple of r as modulus. -/
theorem residue_correction {r : ℝ} (hr : 1 < |r|) {f : ℕ → ℕ} {z : ℕ → ℤ}
    (hf : ∀ i, 0 < f i)
    (hz : ∀ i, (z i : ℝ) ≤ f i * r ∧ (f i : ℝ) * r ≤ z i + 1) :
    ∃ M : ℕ, 0 < M ∧ ∀ i j, (z i : ZMod M) = (z j : ZMod M) →
      ⌊(f i : ℝ) * r⌋ - z i = ⌊(f j : ℝ) * r⌋ - z j := by
  by_cases exacts : ∀ i, ⌊(f i : ℝ) * r⌋ = z i
  · exact ⟨1, by decide, fun i j _ => by rw [exacts, exacts, sub_self, sub_self]⟩
  push Not at exacts
  obtain ⟨t, ht⟩ := exacts
  let Z := z t + 1
  have edge : (f t : ℝ) * r = Z := by
    have ub := (hz t).2
    have ge : (z t : ℝ) + 1 ≤ (f t : ℝ) * r :=
      le_of_not_gt fun lt => ht (Int.floor_eq_iff.mpr ⟨(hz t).1, lt⟩)
    simpa only [Z, Int.cast_add, Int.cast_one] using le_antisymm ub ge
  have hZ : Z ≠ 0 := by
    intro e
    rw [e, Int.cast_zero] at edge
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (hf t).ne')
      (abs_pos.mp (by linarith : 0 < |r|)) edge
  refine ⟨Z.natAbs, Int.natAbs_pos.mpr hZ, fun i j he => ?_⟩
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  rw [Int.natCast_natAbs, abs_dvd] at hd
  obtain ⟨k, hk⟩ := hd
  let a : ℤ := f j - (f i : ℤ) - k * f t
  have rel : (a : ℝ) * r = ((f j : ℝ) * r - z j) - ((f i : ℝ) * r - z i) := by
    have e := congrArg (fun b : ℤ => (b : ℝ)) hk
    push_cast at e
    rw [← edge] at e
    dsimp [a]
    push_cast
    linarith
  have bound : |(a : ℝ) * r| ≤ 1 := by
    rw [rel, abs_le]
    constructor <;> linarith [(hz i).1, (hz i).2, (hz j).1, (hz j).2]
  have ha : a = 0 := by
    by_contra ne
    have ge : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ne
    rw [abs_mul] at bound
    nlinarith [abs_nonneg r]
  rw [ha, Int.cast_zero, zero_mul, eq_comm, sub_eq_zero] at rel
  rw [← Int.floor_sub_intCast, ← Int.floor_sub_intCast, rel]

/-- Matching one state of integer residues matches all subsequent symbols. -/
theorem state_future {E : LinearRecurrence ℤ} {z : ℕ → ℤ} (sol : E.IsSolution z)
    (M : ℕ) {i j : ℕ}
    (he : (fun p : Fin E.order => (z (i+p.val) : ZMod M)) =
      (fun p : Fin E.order => (z (j+p.val) : ZMod M))) (k : ℕ) :
    (z (i+k) : ZMod M) = (z (j+k) : ZMod M) := by
  let F : LinearRecurrence (ZMod M) := ⟨E.order, fun p => (E.coeffs p : ZMod M)⟩
  let u (s t : ℕ) := (z (s+t) : ZMod M)
  have su (s) : F.IsSolution (u s) := by
    intro t
    have e := congrArg (fun a : ℤ => (a : ZMod M)) (sol (s+t))
    push_cast at e
    simpa only [u, F, add_assoc] using e
  have eq : u i = u j := by
    apply (F.eq_iff_eqOn_range_order _ _ (su i) (su j)).mpr
    exact fun t ht => congrFun he ⟨t, mem_range.mp ht⟩
  exact congrFun eq k

/-- Add a residue-dependent correction and take a decimation. Neither
invertibility of the recurrence nor pure periodicity is required. -/
theorem corrected_recurrence {z a : ℕ → ℤ} {E : LinearRecurrence ℤ} (sol : E.IsSolution z)
    {M : ℕ} (pos : 0 < M)
    (corr : ∀ i j, (z i : ZMod M) = (z j : ZMod M) → a i - z i = a j - z j)
    (stride : ℕ) : ∃ H : LinearRecurrence ℤ, H.IsSolution (fun k => a (stride*k)) := by
  classical
  let _ : NeZero M := ⟨pos.ne'⟩
  let S := Fin E.order → ZMod M
  let state (t : ℕ) : S := fun p => (z (t+p.val) : ZMod M)
  let rep := Function.invFun state
  let δ (k) := a k - z k
  have same (t k) : δ (rep (state t) + k) = δ (t+k) :=
    corr _ _ (state_future sol M (Function.invFun_eq (f := state) ⟨t, rfl⟩) k)
  let v (k t : ℕ) := z (t+stride*k)
  let w (k : ℕ) : (Fin E.order → ℤ) × (S → ℤ) :=
    (fun p => v k p.val, fun s => δ (rep s + stride*k))
  obtain ⟨n, c, hc⟩ := module_dependence w
  have hv (k) : v k ∈ E.solSpace := by
    intro t
    simpa only [v, add_right_comm t _ (stride*k)] using sol (t+stride*k)
  let y : ℕ → ℤ := ∑ i : Fin n, c i • v i.val
  have hy : y ∈ E.solSpace := E.solSpace.sum_mem fun _ _ => E.solSpace.smul_mem _ (hv _)
  have agree : y = v n := by
    apply (E.eq_iff_eqOn_range_order _ _ hy (hv n)).mpr
    intro t ht
    have e := congrArg Prod.fst hc
    rw [Prod.fst_sum] at e
    simpa only [Prod.smul_fst, w, y, Finset.sum_apply, Pi.smul_apply] using
      congrFun e ⟨t, mem_range.mp ht⟩
  have sumδ (t : ℕ) : ∑ i : Fin n, c i * δ (t+stride*i.val) = δ (t+stride*n) := by
    have e := congrArg Prod.snd hc
    rw [Prod.snd_sum] at e
    simpa only [Prod.smul_snd, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, same] using
      congrFun e (state t)
  refine ⟨⟨n,c⟩, fun t => ?_⟩
  change a (stride*(t+n)) = ∑ i : Fin n, c i * a (stride*(t+i.val))
  have h₁ : ∑ i : Fin n, c i * z (stride*t+stride*i.val) = z (stride*t+stride*n) := by
    simpa only [y, v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun agree (stride*t)
  have h₂ := sumδ (stride*t)
  simp only [δ, mul_sub, sum_sub_distrib, h₁] at h₂
  simp only [mul_add]
  exact (sub_left_inj.mp h₂).symm

theorem floor_recurrence {r : ℝ} (hr : 1 < |r|) {f : ℕ → ℕ} {z : ℕ → ℤ}
    (hf : ∀ i, 0 < f i)
    (hz : ∀ i, (z i : ℝ) ≤ f i * r ∧ (f i : ℝ) * r ≤ z i + 1)
    (rec : Recurrent (fun i => (z i : ℝ))) (stride : ℕ) :
    Recurrent (fun i => beatty r (f (stride*i))) := by
  obtain ⟨M, hp, hM⟩ := residue_correction hr hf hz
  obtain ⟨E, sol⟩ := (integer_recurrence_iff z).mpr rec
  exact (integer_recurrence_iff (fun i => ⌊(f (stride*i) : ℝ)*r⌋)).mp
    (corrected_recurrence (a := fun i => ⌊(f i : ℝ)*r⌋) sol hp hM stride)

end SpecialNumbers.Codes
end
