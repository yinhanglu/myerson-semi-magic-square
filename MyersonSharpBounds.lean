import MyersonSemiMagicModThree

/-!
# Worst-case permutation support over the field with three elements

This file extracts the stronger upper bounds from the original proof and proves
a matching asymptotic lower bound using a family with two constant-sign rows.
-/

open Finset BigOperators

namespace Myerson.SharpBounds

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 3)
abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)

def HasLineSum {n : ℕ} (A : Square n) (s : ZMod 3) : Prop :=
  (∀ i, ∑ j, A i j = s) ∧ (∀ j, ∑ i, A i j = s)

def Represents {n : ℕ} (A : Square n) (S : Finset (Permutation n))
    (c : Permutation n → ZMod 3) : Prop :=
  ∀ i j, A i j = ∑ σ ∈ S, c σ * σ.permMatrix (ZMod 3) i j

def HasSupportBound {n : ℕ} (A : Square n) (k : ℕ) : Prop :=
  ∃ S : Finset (Permutation n), S.card ≤ k ∧ ∃ c, Represents A S c

private theorem permMatrix_entry {n : ℕ} (σ : Permutation n) (i j : Fin n) :
    σ.permMatrix (ZMod 3) i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private theorem support_of_short {n k : ℕ} {A : Square n} (h : Short A k) :
    HasSupportBound A k := by
  obtain ⟨S, hS, c, hc⟩ := distinct_decomposition A k h
  exact ⟨S, hS, c, fun i j => by simpa [permMatrix_entry, permEntry] using hc i j⟩

theorem zero_line_sum_upper {n : ℕ} {A : Square n} (h : HasLineSum A 0) :
    HasSupportBound A (2 * ((2 * n + 2) / 3)) := by
  apply support_of_short
  simpa using short_main A 0 (by decide) (by simpa using h.1) (by simpa using h.2)

theorem nonzero_line_sum_upper {n : ℕ} {A : Square n} {s : ZMod 3}
    (hs : s ≠ 0) (h : HasLineSum A s) :
    HasSupportBound A (2 * ((2 * n + 1) / 3) + 1) := by
  have upper_one (B : Square n) (hB : HasLineSum B 1) :
      Short B (2 * ((2 * n + 1) / 3) + 1) := by
    have h' := short_main B 1 (by decide) (by simpa using hB.1) (by simpa using hB.2)
    simpa only [Fintype.card_fin, show ∀ t : ℕ, t + 2 - 1 = t + 1 by omega] using h'
  rcases zmod3_cases s with h0 | h1 | h2
  · exact (hs h0).elim
  · exact support_of_short (upper_one A (h1 ▸ h))
  · have hneg : HasLineSum (fun i j => -A i j) 1 := by
      have hn : -(2 : ZMod 3) = 1 := by decide
      exact ⟨fun i => by rw [sum_neg_distrib, h.1, h2, hn],
        fun j => by rw [sum_neg_distrib, h.2, h2, hn]⟩
    apply support_of_short
    simpa using short_neg (upper_one _ hneg)

theorem uniform_upper {n : ℕ} {A : Square n} (h : ∃ s, HasLineSum A s) :
    HasSupportBound A (4 * n / 3 + 2) := by
  obtain ⟨s, hs⟩ := h
  have weaken {k : ℕ} (hk : HasSupportBound A k) (hle : k ≤ 4 * n / 3 + 2) :
      HasSupportBound A (4 * n / 3 + 2) := by
    obtain ⟨S, hS, c, hc⟩ := hk
    exact ⟨S, hS.trans hle, c, hc⟩
  by_cases hz : s = 0
  · exact weaken (zero_line_sum_upper (hz ▸ hs)) (by omega)
  · exact weaken (nonzero_line_sum_upper hz hs) (by omega)

/-- The asymmetric triangle inequality used to count terms in a row. -/
private def weight (a : ZMod 3) : ℕ :=
  if a = 0 then 0 else if a = 1 then 2 else 1

private theorem weight_zero : weight 0 = 0 := by decide
private theorem weight_one : weight 1 = 2 := by decide

private theorem weight_add (a b : ZMod 3) : weight (a + b) ≤ weight a + weight b := by
  revert a b
  decide

private theorem weight_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 3) :
    weight (∑ i ∈ S, f i) ≤ ∑ i ∈ S, weight (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight_zero]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (weight_add _ _).trans (Nat.add_le_add_left ih _)

private theorem row_weight_le {n : ℕ} {A : Square n} {S : Finset (Permutation n)}
    {c : Permutation n → ZMod 3} (h : Represents A S c) (i : Fin n) :
    ∑ j, weight (A i j) ≤ ∑ σ ∈ S, weight (c σ) := by
  calc
    _ ≤ ∑ j : Fin n, ∑ σ ∈ S, weight (c σ * σ.permMatrix (ZMod 3) i j) :=
      sum_le_sum fun j _ => h i j ▸ weight_sum S _
    _ = ∑ σ ∈ S, ∑ j : Fin n, weight (c σ * σ.permMatrix (ZMod 3) i j) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro σ _
      simp only [permMatrix_entry, mul_ite, mul_one, mul_zero, apply_ite weight, weight_zero]
      simp

/-- Rows containing at least `m` copies of each respective sign force at least
`4*m/3` terms, independently of all entries outside the two marked sets. -/
theorem opposite_rows_lower {n m : ℕ} {A : Square n} {S : Finset (Permutation n)}
    {c : Permutation n → ZMod 3} (h : Represents A S c) (i k : Fin n)
    (T : Finset (Fin n)) (hT : m ≤ T.card)
    (hpos : ∀ j ∈ T, A i j = 1) (hneg : ∀ j ∈ T, A k j = -1) :
    4 * m ≤ 3 * S.card := by
  have hNegRep : Represents (fun i j => -A i j) S (fun σ => -c σ) := by
    intro i j
    change -A i j = ∑ σ ∈ S, (-c σ) * σ.permMatrix (ZMod 3) i j
    rw [h i j, ← sum_neg_distrib]
    simp only [neg_mul]
  have row_lower (f : Fin n → ZMod 3) (hf : ∀ j ∈ T, f j = 1) :
      2 * m ≤ ∑ j, weight (f j) := calc
    _ ≤ 2 * T.card := Nat.mul_le_mul_left 2 hT
    _ = ∑ j ∈ T, weight (f j) := by
      rw [show (∑ j ∈ T, weight (f j)) = ∑ _j ∈ T, 2 by
        exact sum_congr rfl fun j hj => by rw [hf j hj, weight_one]]
      simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have h1 := (row_lower (A i) hpos).trans (row_weight_le h i)
  have h2 := (row_lower (fun j => -A k j) (fun j hj => by simp [hneg j hj])).trans
    (row_weight_le hNegRep k)
  have hweights (a : ZMod 3) : weight a + weight (-a) ≤ 3 := by
    revert a
    decide
  have h3 : (∑ σ ∈ S, weight (c σ)) + (∑ σ ∈ S, weight (-c σ)) ≤ 3 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _σ ∈ S, 3 := sum_le_sum fun σ _ => hweights (c σ)
      _ = _ := by simp [Nat.mul_comm]
  omega

private def initialIndicator {n : ℕ} (m : ℕ) (i : Fin n) : ZMod 3 :=
  if i.val < m then 1 else 0

private theorem sum_prefix (n m : ℕ) (h : m ≤ n) :
    ∑ i : Fin n, initialIndicator m i = (m : ZMod 3) := by
  rw [show (∑ i : Fin n, initialIndicator m i) = ((univ.filter fun i : Fin n => i.val < m).card : ZMod 3) by
    simp [initialIndicator]]
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- The first three active rows are constant (+1), and the remaining active rows
are constant (-1), on the largest square block with size divisible by three. -/
def lowerExample (n : ℕ) : Square n :=
  fun i j => (2 * initialIndicator 3 i - initialIndicator (3 * (n / 3)) i) * initialIndicator (3 * (n / 3)) j

theorem lowerExample_line_sum {n : ℕ} (hn : 6 ≤ n) : HasLineSum (lowerExample n) 0 := by
  have hm : 3 * (n / 3) ≤ n := by omega
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hz : ((3 * (n / 3) : ℕ) : ZMod 3) = 0 := by
    push_cast
    simp [h3]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp only [lowerExample, ← mul_sum, sum_prefix n _ hm, hz, mul_zero]
  · simp only [lowerExample, ← sum_mul, sum_sub_distrib, ← mul_sum]
    rw [sum_prefix n 3 (by omega), sum_prefix n _ hm, hz]
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, mul_zero, sub_zero, zero_mul]

theorem lowerExample_card {n : ℕ} (hn : 6 ≤ n) {S : Finset (Permutation n)}
    {c : Permutation n → ZMod 3} (h : Represents (lowerExample n) S c) :
    4 * (n / 3) ≤ S.card := by
  let m := 3 * (n / 3)
  have hm : m ≤ n := by dsimp [m]; omega
  have hm6 : 6 ≤ m := by dsimp [m]; omega
  let i : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨3, by omega⟩
  let T : Finset (Fin n) := univ.filter fun j => j.val < m
  have hT : T.card = m := by
    dsimp [T]
    rw [Fin.card_filter_val_lt, min_eq_right hm]
  have hi : ∀ j ∈ T, lowerExample n i j = 1 := by
    intro j hj
    have hj' : j.val < m := (mem_filter.mp hj).2
    change (2 * initialIndicator 3 i - initialIndicator m i) * initialIndicator m j = 1
    simp [initialIndicator, i, show 0 < m by omega, hj']
    decide
  have hk : ∀ j ∈ T, lowerExample n k j = -1 := by
    intro j hj
    have hj' : j.val < m := (mem_filter.mp hj).2
    change (2 * initialIndicator 3 k - initialIndicator m k) * initialIndicator m j = -1
    simp [initialIndicator, k, show 3 < m by omega, hj']
  have hh := opposite_rows_lower h i k T (le_of_eq hT.symm) hi hk
  dsimp [m] at hh
  omega

/-- The least uniform support bound at order `n`. -/
def UniformBound (n k : ℕ) : Prop :=
  ∀ A : Square n, (∃ s, HasLineSum A s) → HasSupportBound A k

private theorem uniformBound_exists (n : ℕ) : ∃ k, UniformBound n k :=
  ⟨4 * n / 3 + 2, fun _ => uniform_upper⟩

noncomputable def worstCase (n : ℕ) : ℕ := by
  classical
  exact Nat.find (uniformBound_exists n)

theorem worstCase_spec (n : ℕ) : UniformBound n (worstCase n) := by
  classical
  exact Nat.find_spec (uniformBound_exists n)

theorem worstCase_upper (n : ℕ) : worstCase n ≤ 4 * n / 3 + 2 := by
  classical
  exact Nat.find_min' (uniformBound_exists n) (fun _ => uniform_upper)

theorem worstCase_lower {n : ℕ} (hn : 6 ≤ n) : 4 * (n / 3) ≤ worstCase n := by
  obtain ⟨S, hS, c, hc⟩ := worstCase_spec n (lowerExample n) ⟨0, lowerExample_line_sum hn⟩
  exact (lowerExample_card hn hc).trans hS

/-- The explicit squeeze proves a worst-case leading constant of (4/3). -/
theorem worstCase_bounds {n : ℕ} (hn : 6 ≤ n) :
    4 * (n / 3) ≤ worstCase n ∧ worstCase n ≤ 4 * n / 3 + 2 :=
  ⟨worstCase_lower hn, worstCase_upper n⟩

/-- The zero-line-sum upper bound is attained whenever (n=3k) and (k≥2). -/
theorem zero_line_sum_exact_multiple {k : ℕ} (hk : 2 ≤ k) :
    (∀ A : Square (3 * k), HasLineSum A 0 → HasSupportBound A (4 * k)) ∧
    (∃ A : Square (3 * k), HasLineSum A 0 ∧
      ∀ S c, Represents A S c → 4 * k ≤ S.card) := by
  have hn : 6 ≤ 3 * k := by omega
  constructor
  · intro A hA
    have h := zero_line_sum_upper hA
    rwa [show 2 * ((2 * (3 * k) + 2) / 3) = 4 * k by omega] at h
  · refine ⟨lowerExample (3 * k), lowerExample_line_sum hn, fun S c h => ?_⟩
    have h' := lowerExample_card hn h
    rwa [show 3 * k / 3 = k by omega] at h'

end Myerson.SharpBounds
