module

public import SpecialNumbers.Holes

/-!
# Reducing an arbitrary F-sigma set to eventually zero binary streams

The least index of a closed piece still compatible with the observed
prefix cannot decrease. Record a bit exactly when that index changes.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Streams
open Set Filter
open scoped Topology Classical

abbrev Bits := ℕ → Bool

def FiniteOnes (x : Bits) : Prop := ∃ N, ∀ n ≥ N, x n = false

theorem prefix_nhds (x : Bits) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i < n, y i = x i := by
  have step (i : Fin n) : ∀ᶠ y in 𝓝 x, y i = x i := by
    have e := (continuous_apply i.val (A := fun _ : ℕ => Bool)).tendsto x
    rwa [nhds_discrete Bool, tendsto_pure] at e
  filter_upwards [eventually_all.mpr step] with y hy i hi
  exact hy ⟨i, hi⟩

variable (F : ℕ → Set Bits)

def compatible (x : Bits) (n j : ℕ) : Prop :=
  n < j ∨ ∃ y ∈ F j, ∀ i < n, y i = x i

theorem available (x : Bits) (n : ℕ) : ∃ j, compatible F x n j :=
  ⟨n+1, Or.inl (Nat.lt_succ_self _)⟩

def record (x : Bits) (n : ℕ) : ℕ := Nat.find (available F x n)

theorem record_mono (x : Bits) : Monotone (record F x) := by
  intro n m le
  apply Nat.find_min' (available F x n)
  rcases Nat.find_spec (available F x m) with h | ⟨y, hy, e⟩
  · exact Or.inl (le.trans_lt h)
  · exact Or.inr ⟨y, hy, fun i hi => e i (hi.trans_le le)⟩

theorem record_prefix {x y : Bits} {n : ℕ} (eq : ∀ i < n, y i = x i) :
    record F y n = record F x n := by
  have h (j) : compatible F y n j ↔ compatible F x n j := by
    unfold compatible
    exact or_congr_right
      ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, fun i hi => (e i hi).trans (eq i hi)⟩,
       fun ⟨z, hz, e⟩ => ⟨z, hz, fun i hi => (e i hi).trans (eq i hi).symm⟩⟩
  exact le_antisymm
    (Nat.find_min' (available F y n) ((h _).mpr (Nat.find_spec (available F x n))))
    (Nat.find_min' (available F x n) ((h _).mp (Nat.find_spec (available F y n))))

def changes (x : Bits) (n : ℕ) : Bool := decide (record F x (n+1) ≠ record F x n)

theorem changes_continuous : Continuous (changes F) := by
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [prefix_nhds x (n+1)] with y hy
  have earlier : ∀ i < n, y i = x i := fun i hi => hy i (by omega)
  unfold changes
  rw [record_prefix F hy, record_prefix F earlier]

private theorem closed_membership (hc : ∀ j, IsClosed (F j)) {x : Bits} {j N : ℕ}
    (h : ∀ n ≥ N, record F x n = j) : x ∈ F j := by
  have avail (n : ℕ) : ∃ y ∈ F j, ∀ i < n, y i = x i := by
    let m := N + j + n
    have hit : compatible F x m (record F x m) := Nat.find_spec (available F x m)
    rw [h m (by unfold m; omega)] at hit
    unfold compatible at hit
    obtain ⟨y, hy, pref⟩ := hit.resolve_left (by unfold m; omega)
    exact ⟨y, hy, fun i hi => pref i (by unfold m; omega)⟩
  choose y hy pref using avail
  have lim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_nhds_of_eventually_eq
      (eventually_atTop.mpr ⟨i+1, fun n hn => pref n i hn⟩)
  exact (hc j).mem_of_tendsto lim (Eventually.of_forall hy)

theorem changes_iff (hc : ∀ j, IsClosed (F j)) (x : Bits) :
    FiniteOnes (changes F x) ↔ x ∈ ⋃ j, F j := by
  constructor
  · rintro ⟨N, hN⟩
    apply mem_iUnion.mpr
    refine ⟨record F x N, closed_membership F hc (N := N) ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e : record F x (n+1) = record F x n := not_not.mp (of_decide_eq_false (hN n hn))
      exact e.trans ih
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    have bound : ∀ n, record F x n ≤ j := fun n =>
      Nat.find_min' (available F x n) (Or.inr ⟨x, hj, fun _ _ => rfl⟩)
    obtain ⟨N, e⟩ := (monotone_stabilizes_iff (record_mono F x)).mp ⟨j, bound⟩
    exact ⟨N, fun n hn => by simp [changes, e n hn, e (n+1) (by omega)]⟩

end SpecialNumbers.Streams
end
