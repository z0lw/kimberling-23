module

public import SpecialNumbers.Distance

/-!
# The uniform escape theorem

Every sufficiently long block of a strictly increasing positive integer
word of order less than k contains a term further than C from every Q(n).
The bound is polynomial in C and in the bit bound for the ratios, at fixed k.
It does not involve the size of the word, the coefficients, or the base A.
-/

@[expose] public section

noncomputable section
namespace SpecialNumbers.Layers
open Fast Finset

variable {A k C b : ℕ}

private theorem cast_power_inj (ha : 1 < A) {α : Type} {f : α → ℕ}
    (hi : Function.Injective f) : Function.Injective (fun i => (A:ℝ)^(f i)) := by
  intro i j eq
  have e : A^(f i) = A^(f j) := by dsimp only at eq; exact_mod_cast eq
  exact hi (le_antisymm ((Nat.pow_le_pow_iff_right ha).mp e.le)
    ((Nat.pow_le_pow_iff_right ha).mp e.ge))

private theorem factor (ha : 1 < A) {v n : ℕ → ℕ} {r : ℕ}
    (close : ∀ i ≤ r+k, Near (v i) (Q A k (n i)) C)
    (inc : ∀ i j, i < j → j ≤ r+k → n i < n j)
    (a : Fin k → ℝ) (ne : a ≠ 0)
    (rel : ∀ i, ∑ j : Fin k, a j * (v (i+j.val):ℝ) = 0)
    (e : Fin (k+1) ↪ Fin (r+1))
    (same : ∀ i (j : Fin k),
      n ((e i).val+j.val) - n (e i).val = n ((e 0).val+j.val) - n (e 0).val ∧
      v ((e i).val+j.val) + C - Q A k (n ((e i).val+j.val)) =
        v ((e 0).val+j.val) + C - Q A k (n ((e 0).val+j.val))) : False := by
  let row (i) := (e i).val
  let x (j : Fin k) := n (row 0+j.val) - n (row 0)
  let err (j : Fin k) := v (row 0+j.val) + C - Q A k (n (row 0+j.val))
  have bound (i) : row i ≤ r := Nat.le_of_lt_succ (e i).isLt
  have step (i) (j : Fin k) : n (row i+j.val) = n (row i) + x j := by
    have le : n (row i) ≤ n (row i+j.val) := by
      have := bound i
      rcases Nat.eq_zero_or_pos j.val with h|h
      · simp [h]
      · exact (inc _ _ (by omega) (by omega)).le
    exact (Nat.add_sub_of_le le).symm.trans (congrArg (n (row i) + ·) (same i j).1)
  have rows : Function.Injective (fun i => n (row i)) := by
    intro i l h
    apply e.injective
    apply Fin.ext
    change row i = row l
    rcases lt_trichotomy (row i) (row l) with lt | eq | lt
    · exact ((inc _ _ lt ((bound l).trans (by omega))).ne h).elim
    · exact eq
    · exact ((inc _ _ lt ((bound i).trans (by omega))).ne h.symm).elim
  have cols : StrictMono x := by
    intro j l lt
    have le := bound 0
    have h := inc (row 0+j.val) (row 0+l.val) (by omega) (by omega)
    rw [step 0 j, step 0 l] at h
    omega
  apply ne
  apply double_vandermonde (cast_power_inj ha rows) (cast_power_inj ha cols.injective)
    (fun _ => by positivity) a (fun j => (err j:ℝ)-C)
  intro i
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (rel (row i))
  congr 1
  have le := bound i
  have st := error_signed (close (row i+j.val) (by omega))
  have he : v (row i+j.val) + C - Q A k (n (row i+j.val)) = err j := (same i j).2
  rw [he, step i j] at st
  rw [st]
  congr 1
  unfold Q
  push_cast
  rw [pow_add]

theorem repeated_blocks (ha : 1 < A) (v n : ℕ → ℕ)
    (close : ∀ i ≤ patterns k C b * k + k, Near (v i) (Q A k (n i)) C)
    (inc : ∀ i j, i < j → j ≤ patterns k C b * k + k → n i < n j)
    (limited : ∀ i ≤ patterns k C b * k, ∀ j < k, n (i+j) - n i ≤ offsetBound k C b)
    (a : Fin k → ℝ) (ne : a ≠ 0)
    (rel : ∀ i, ∑ j : Fin k, a j * (v (i+j.val):ℝ) = 0) : False := by
  let r := patterns k C b * k
  let code (i : Fin (r+1)) (j : Fin k) : Fin (offsetBound k C b+1) × Fin (2*C+1) :=
    (⟨n (i.val+j.val) - n i.val, Nat.lt_succ_of_le
      (limited i.val (Nat.le_of_lt_succ i.isLt) j.val j.isLt)⟩,
     ⟨v (i.val+j.val) + C - Q A k (n (i.val+j.val)), by
        have h := (close (i.val+j.val) (by unfold r at i; omega)).2
        omega⟩)
  obtain ⟨e, same⟩ := repetition (k := k) code (by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_self r)
  refine factor (r := r) ha close inc a ne rel e fun i j => ?_
  have eq := congrFun (same i) j
  exact ⟨congrArg (fun p => p.1.val) eq, congrArg (fun p => p.2.val) eq⟩

/-- A bound uniform over all bases, initial terms, coefficient vectors
and starting positions. The parameter b bounds the binary logarithm of
the growth ratios. -/
theorem escape_within (ha : 1 < A) {v : ℕ → ℕ} (mv : StrictMono v)
    (hv : ∀ i, v (i+1) ≤ 2^b * v i) {d : ℕ} {c : Fin d → ℝ}
    (law : FullLaw (realOf v) d c) (small : d < k) (C N : ℕ) :
    ∃ i, N ≤ i ∧ i ≤ N + horizon k C b ∧ ∀ n, ¬ Near (v i) (Q A k n) C := by
  by_contra! bad
  let L := 2*C+1
  let r := patterns k C b * k
  let t (i : ℕ) := N + i*L
  let w := v ∘ t
  have hits (i) : ∃ n, i ≤ r+k → Near (w i) (Q A k n) C := by
    by_cases hi : i ≤ r+k
    · obtain ⟨n, hn⟩ := bad (t i) (by unfold t; omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose n close using hits
  have inc (i j) (lt : i < j) (hj : j ≤ r+k) : n i < n j := by
    have gap : t i+2*C < t j := by
      have hl := Nat.mul_le_mul_right L (show i+1 ≤ j from lt)
      rw [Nat.succ_mul] at hl
      unfold t
      unfold L at hl ⊢
      omega
    exact sampled_strict ha mv (show t i < t j by omega)
      (close i (by omega)) (close j hj) gap
  have limited (i) (hi : i ≤ r) (j) (hj : j < k) : n (i+j) - n i ≤ offsetBound k C b := by
    apply index_close (l := b * (k*L)) ha (by omega : 0 < k) (close i (by omega))
      (close (i+j) (by omega))
    have le : t (i+j) ≤ t i+k*L := by
      unfold t
      rw [add_mul, ← add_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _
    exact (mv.monotone le).trans (step_upper hv (t i) (k*L))
  obtain ⟨a, ne, hrel⟩ := spaced_relation law small L
  apply repeated_blocks (b := b) ha w n close inc limited a ne
  intro i
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (hrel (t i))
  simp [w, t, realOf, add_mul, add_assoc]

theorem far_symbol (ha : 1 < A) {v : ℕ → ℕ} (pos : ∀ i, 0 < v i) (mv : StrictMono v)
    {d : ℕ} {c : Fin d → ℝ} (law : FullLaw (realOf v) d c) (small : d < k)
    (C N : ℕ) : ∃ i ≥ N, ∀ n, v i + C < Q A k n ∨ Q A k n + C < v i := by
  obtain ⟨b, _, upper⟩ := bounded_ratios pos mv ⟨⟨d,c⟩, law⟩
  have growth (i) : v (i+1) ≤ 2^b * v i :=
    (upper i).trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  obtain ⟨i, le, _, hit⟩ := escape_within ha mv growth law small C N
  refine ⟨i, le, fun n => ?_⟩
  have := hit n
  unfold Near at this
  omega

end SpecialNumbers.Layers
end
