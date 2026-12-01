import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-!
# The permutation support of semi-magic squares over the field with three elements

This answers the third question in Gerry Myerson's MathOverflow answer 499014.
Source: https://mathoverflow.net/a/499014
A semi-magic square of order n over ZMod 3 is a linear combination of at most
the ceiling of 3*n/2 distinct permutation matrices.

The proof first rounds integer flows from units of one third to whole units.
At a vertex, split the required allocation into identical slots. Hall's theorem
assigns each fractional edge to an endpoint, giving an integral allocation.
A layered bipartite network applies this rounding to a matrix and controls the
rounded total in a chosen class of entries on every line.

The resulting signed integer lift has a constant line sum and bounded negative
mass on each line. Pad both its positive and negative parts by the same matrix
to make them regular. Applying Hall's theorem to the support of each regular
matrix decomposes it into the required number of permutation matrices.

For common residue 1, use a matching that avoids any zero which is the only
zero in its row or column. The order-four case uses two such matchings which
share no entry of residue 2. The two matchings yield a lift with line sum -2
and negative mass at most four. Negation transfers residue 1 to residue 2.
-/

open Finset BigOperators

namespace Myerson

/-! ## Rounding fractional flows by Hall matching -/

theorem weighted_assignment {E V : Type*} [Fintype E] [Fintype V]
    (w : E → V → ℕ) (q : V → ℕ)
    (hedge : ∀ e, ∑ v, w e v = 3) (hvertex : ∀ v, ∑ e, w e v = 3 * q v) :
    ∃ f : E ≃ (Σ v, Fin (q v)), ∀ e, 0 < w e (f e).1 := by
  classical
  let N (e : E) : Finset (Σ v, Fin (q v)) := univ.filter fun a => 0 < w e a.1
  have hhall (s : Finset E) : s.card ≤ (s.biUnion N).card := by
    let U : Finset V := univ.filter fun v => ∃ e ∈ s, 0 < w e v
    have hsigma : s.biUnion N = U.sigma (fun v => univ : ∀ v, Finset (Fin (q v))) := by
      ext a
      simp [N, U]
    rw [hsigma, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    have hrestrict (e : E) (he : e ∈ s) : ∑ v ∈ U, w e v = 3 := by
      rw [← hedge e]
      apply sum_subset (subset_univ _)
      intro v _ hv
      have hn : ¬ 0 < w e v := fun h => hv (by exact mem_filter.mpr ⟨mem_univ _, e, he, h⟩)
      omega
    have hsum : s.card * 3 ≤ ∑ v ∈ U, 3 * q v := calc
      s.card * 3 = ∑ e ∈ s, ∑ v ∈ U, w e v := by simp [sum_congr rfl hrestrict]
      _ = ∑ v ∈ U, ∑ e ∈ s, w e v := sum_comm
      _ ≤ ∑ v ∈ U, 3 * q v := sum_le_sum fun v _ => by
        rw [← hvertex v]
        exact sum_le_sum_of_subset (subset_univ _)
    rw [← mul_sum] at hsum
    omega
  obtain ⟨f, hf, hsupport⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hhall
  have hc : Fintype.card E = Fintype.card (Σ v, Fin (q v)) := by
    have hw : (Fintype.card E) * 3 = 3 * ∑ v, q v := calc
      _ = ∑ e, ∑ v, w e v := by simp [hedge]
      _ = ∑ v, ∑ e, w e v := sum_comm
      _ = _ := by simp [hvertex, mul_sum]
    simp only [Fintype.card_sigma, Fintype.card_fin]
    omega
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩
  exact ⟨Equiv.ofBijective f hbij, fun e => by simpa [N] using hsupport e⟩

def divg {E V : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (x : E → ℤ) (v : V) : ℤ :=
  (∑ e, if tail e = v then x e else 0) -
  (∑ e, if head e = v then x e else 0)

theorem divg_add {E V : Type*} [Fintype E] [DecidableEq V]
    (t h : E → V) (x y : E → ℤ) (v : V) :
    divg t h (fun e => x e + y e) v = divg t h x v + divg t h y v := by
  unfold divg
  simp only [ite_add_zero, sum_add_distrib]
  omega

theorem divg_scale {E V : Type*} [Fintype E] [DecidableEq V]
    (t h : E → V) (x : E → ℤ) (c : ℤ) (v : V) :
    divg t h (fun e => c * x e) v = c * divg t h x v := by
  unfold divg
  simp only [mul_sub, mul_sum, mul_ite, mul_zero]

theorem rounding_residues {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (tail head : E → V) (hn : ∀ e, tail e ≠ head e)
    (m : E → ℕ) (hm : ∀ e, m e < 3)
    (hd : ∀ v, 3 ∣ divg tail head (fun e => (m e : ℤ)) v) :
    ∃ x : E → ℤ, (∀ e, |3 * x e - m e| ≤ 2) ∧
      ∀ v, 3 * divg tail head x v = divg tail head (fun e => (m e : ℤ)) v := by
  classical
  let w (e : E) (v : V) := (if tail e = v then m e else 0) +
    (if head e = v then 3 - m e else 0)
  have hcount (v : V) :
      (∑ e, (w e v : ℤ)) = divg tail head (fun e => (m e : ℤ)) v +
        3 * ∑ e : E, (if head e = v then 1 else 0 : ℤ) := by
    have he (e : E) : (w e v : ℤ) = (if tail e = v then (m e : ℤ) else 0) -
        (if head e = v then (m e : ℤ) else 0) + 3 * (if head e = v then 1 else 0) := by
      have hh := hm e
      dsimp [w]
      simp only [apply_ite Nat.cast, Nat.cast_zero]
      rw [Nat.cast_sub (show m e ≤ 3 by omega)]
      split <;> split <;> omega
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, divg]
  let q (v : V) := (∑ e, w e v) / 3
  have hq (v : V) : ∑ e, w e v = 3 * q v := by
    have hcount' := hcount v
    rw [← Nat.cast_sum] at hcount'
    obtain ⟨k, hk⟩ := hd v
    rw [hk] at hcount'
    have hh : (∑ e, w e v) = 3 * (k + (∑ e : E, (if head e = v then 1 else 0 : ℤ))).toNat := by
      omega
    dsimp [q]
    omega
  obtain ⟨f, hf⟩ := weighted_assignment w q
    (fun e => by have := hm e; simp [w, sum_add_distrib]; omega) hq
  let x (e : E) : ℤ := if (f e).1 = tail e then 1 else 0
  have hs (e : E) : (f e).1 = tail e ∨ (f e).1 = head e := by
    have he := hf e
    dsimp [w] at he
    by_cases ht : tail e = (f e).1 <;> by_cases hh : head e = (f e).1 <;> simp_all
  have habs (e : E) : |3 * x e - m e| ≤ 2 := by
    rw [abs_le]
    have he := hf e
    have hne := hn e
    dsimp [w] at he
    dsimp [x]
    rcases hs e with ht | hh
    · simp [ht, Ne.symm hne] at he ⊢
      have := hm e
      omega
    · simp [hh, hne, Ne.symm hne] at he ⊢
      have := hm e
      omega
  refine ⟨x, habs, fun v => ?_⟩
  have hchosen : (∑ e, (if (f e).1 = v then 1 else 0 : ℤ)) = q v := by
    calc
      _ = ∑ a : (Σ v, Fin (q v)), (if a.1 = v then 1 else 0 : ℤ) := Equiv.sum_comp f _
      _ = _ := by
        rw [Fintype.sum_sigma]
        have hinner (u : V) :
            (∑ _ : Fin (q u), (if u = v then 1 else 0 : ℤ)) =
              if u = v then (q v : ℤ) else 0 := by
          by_cases hu : u = v
          · subst u
            simp
          · simp [hu]
        simp only [hinner, sum_ite_eq', mem_univ, if_true]
  have hpoint (e : E) :
      (if (f e).1 = v then 1 else 0 : ℤ) =
        (if tail e = v then x e else 0) - (if head e = v then x e else 0) +
          (if head e = v then 1 else 0) := by
    have hh := hn e
    rcases hs e with ht | hh'
    · by_cases htv : tail e = v <;> by_cases hhv : head e = v <;> simp [x, ht, htv, hhv]
    · simp [x, hh', Ne.symm hh]
  simp only [hpoint, sum_add_distrib, sum_sub_distrib] at hchosen
  change divg tail head x v + _ = _ at hchosen
  have hmassed := hcount v
  rw [← Nat.cast_sum, hq] at hmassed
  push_cast at hmassed
  omega

theorem round_flows {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (tail head : E → V) (hn : ∀ e, tail e ≠ head e)
    (m : E → ℤ) (hd : ∀ v, 3 ∣ divg tail head m v) :
    ∃ y : E → ℤ, (∀ e, |3 * y e - m e| ≤ 2) ∧
      ∀ v, 3 * divg tail head y v = divg tail head m v := by
  let a (e : E) := m e / 3
  let r (e : E) := (m e % 3).toNat
  have hsplit (e : E) : m e = 3 * a e + r e := by
    dsimp [a, r]
    omega
  have hdiv (v : V) : divg tail head m v =
      3 * divg tail head a v + divg tail head (fun e => (r e : ℤ)) v := by
    conv_lhs => rw [show m = (fun e => 3 * a e + (r e : ℤ)) from funext hsplit]
    rw [divg_add, divg_scale]
  obtain ⟨x, hx, hdx⟩ := rounding_residues tail head hn r
    (fun e => by dsimp [r]; omega) (fun v => by
      obtain ⟨k, hk⟩ := hd v
      have hv := hdiv v
      exact ⟨k - divg tail head a v, by omega⟩)
  refine ⟨fun e => a e + x e, fun e => ?_, fun v => ?_⟩
  · simpa only [hsplit e, mul_add, add_sub_add_left_eq_sub] using hx e
  · rw [divg_add, hdiv]
    rw [mul_add, hdx]

/-! ## Rounding matrices while controlling a selected class of entries -/

theorem sum_split {α : Type*} [Fintype α] (f : α → ℤ) (p : α → Bool) :
    (∑ i, (if p i then f i else 0)) + (∑ i, (if p i then 0 else f i)) = ∑ i, f i := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

abbrev FlowVertex (α β : Type*) := (α ⊕ α) ⊕ (β ⊕ β)
abbrev FlowEdge (α β : Type*) := α ⊕ ((α × β) ⊕ β)

def magicTail {α β : Type*} (tag : α → β → Bool) : FlowEdge α β → FlowVertex α β
  | .inl i => .inl (.inl i)
  | .inr (.inl (i, j)) => .inl (if tag i j then .inr i else .inl i)
  | .inr (.inr j) => .inr (.inr j)

def magicHead {α β : Type*} (tag : α → β → Bool) : FlowEdge α β → FlowVertex α β
  | .inl i => .inl (.inr i)
  | .inr (.inl (i, j)) => .inr (if tag i j then .inr j else .inl j)
  | .inr (.inr j) => .inr (.inl j)

theorem magicTail_ne_head {α β : Type*} (tag : α → β → Bool) (e : FlowEdge α β) :
    magicTail tag e ≠ magicHead tag e := by
  rcases e with (i | (p | j))
  · simp [magicTail, magicHead]
  · simp [magicTail, magicHead]
  · simp [magicTail, magicHead]

theorem sumTagged {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq γ]
    (embed : α ⊕ α → γ) (hembed : Function.Injective embed)
    (tag : α → β → Bool) (f : α → β → ℤ) (i : α) (b : Bool) :
    (∑ x, ∑ y, (if (if tag x y then embed (Sum.inr x) else embed (Sum.inl x)) =
        (if b then embed (Sum.inr i) else embed (Sum.inl i)) then f x y else 0)) =
        ∑ y, (if tag i y then (if b then f i y else 0) else (if b then 0 else f i y)) := by
  have he (x : α) : (∑ y, (if (if tag x y then embed (Sum.inr x) else embed (Sum.inl x)) =
      (if b then embed (Sum.inr i) else embed (Sum.inl i)) then f x y else 0)) =
        if x = i then
          (∑ y, (if tag x y then (if b then f x y else 0) else (if b then 0 else f x y))) else 0 := by
    by_cases hx : x = i
    · simp only [hx, if_true]
      apply sum_congr rfl
      intro y _
      cases b <;> cases tag i y <;> simp [hembed.eq_iff]
    · rw [if_neg hx]
      apply sum_eq_zero
      intro y _
      cases b <;> cases tag x y <;> simp [hembed.eq_iff, hx]
  simp only [he, sum_ite_eq', mem_univ, if_true]

theorem magicDiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (tag : α → β → Bool) (m : FlowEdge α β → ℤ) (v : FlowVertex α β) :
    divg (magicTail tag) (magicHead tag) m v =
      match v with
      | .inl (.inl i) => m (.inl i) + ∑ j, (if tag i j then 0 else m (.inr (.inl (i, j))))
      | .inl (.inr i) => (∑ j, (if tag i j then m (.inr (.inl (i, j))) else 0)) - m (.inl i)
      | .inr (.inl j) => -(m (.inr (.inr j)) + ∑ i, (if tag i j then 0 else m (.inr (.inl (i, j)))))
      | .inr (.inr j) => m (.inr (.inr j)) - ∑ i, (if tag i j then m (.inr (.inl (i, j))) else 0) := by
  classical
  rcases v with ((i | i) | (j | j))
  · simp [divg, Fintype.sum_sum_type, Fintype.sum_prod_type, magicTail, magicHead,
      apply_ite Sum.inl]
    simpa using sumTagged Sum.inl Sum.inl_injective tag (fun a b => m (.inr (.inl (a, b)))) i false
  · simp [divg, Fintype.sum_sum_type, Fintype.sum_prod_type, magicTail, magicHead,
      apply_ite Sum.inl]
    simpa using sumTagged Sum.inl Sum.inl_injective tag (fun a b => m (.inr (.inl (a, b)))) i true
  · simp [divg, Fintype.sum_sum_type, Fintype.sum_prod_type_right, magicTail, magicHead,
      apply_ite Sum.inr, add_comm]
    simpa using sumTagged Sum.inr Sum.inr_injective (fun b a => tag a b) (fun b a => m (.inr (.inl (a, b)))) j false
  · simp [divg, Fintype.sum_sum_type, Fintype.sum_prod_type_right, magicTail, magicHead,
      apply_ite Sum.inr]
    simpa using sumTagged Sum.inr Sum.inr_injective (fun b a => tag a b) (fun b a => m (.inr (.inl (a, b)))) j true

theorem round_matrix {α β : Type*} [Fintype α] [Fintype β]
    (tag : α → β → Bool) (m : α → β → ℤ)
    (hrow : ∀ i, 3 ∣ ∑ j, m i j) (hcol : ∀ j, 3 ∣ ∑ i, m i j) :
    ∃ x : α → β → ℤ, (∀ i j, |3 * x i j - m i j| ≤ 2) ∧
      (∀ i, 3 * ∑ j, x i j = ∑ j, m i j) ∧
      (∀ j, 3 * ∑ i, x i j = ∑ i, m i j) ∧
      (∀ i, |3 * (∑ j, if tag i j then x i j else 0) -
        ∑ j, (if tag i j then m i j else 0)| ≤ 2) ∧
      (∀ j, |3 * (∑ i, if tag i j then x i j else 0) -
        ∑ i, (if tag i j then m i j else 0)| ≤ 2) := by
  classical
  let f : FlowEdge α β → ℤ
    | .inl i => ∑ j, if tag i j then m i j else 0
    | .inr (.inl (i, j)) => m i j
    | .inr (.inr j) => ∑ i, if tag i j then m i j else 0
  have hd (v : FlowVertex α β) : 3 ∣ divg (magicTail tag) (magicHead tag) f v := by
    rw [magicDiv]
    rcases v with ((i | i) | (j | j))
    · dsimp [f]
      rw [sum_split (m i) (tag i)]
      exact hrow i
    · simp [f]
    · dsimp [f]
      rw [sum_split (fun i => m i j) (fun i => tag i j)]
      exact dvd_neg.mpr (hcol j)
    · simp [f]
  obtain ⟨g, hg, hgd⟩ := round_flows (magicTail tag) (magicHead tag)
    (magicTail_ne_head tag) f hd
  simp only [magicDiv] at hgd
  let x (i : α) (j : β) := g (.inr (.inl (i, j)))
  have hgrow (i : α) : g (.inl i) = ∑ j, (if tag i j then x i j else 0) := by
    have hh := hgd (.inl (.inr i))
    dsimp [f, x] at hh ⊢
    omega
  have hgcol (j : β) : g (.inr (.inr j)) = ∑ i, (if tag i j then x i j else 0) := by
    have hh := hgd (.inr (.inr j))
    dsimp [f, x] at hh ⊢
    omega
  refine ⟨x, fun i j => hg (.inr (.inl (i, j))), ?_, ?_, ?_, ?_⟩
  · intro i
    have hh := hgd (.inl (.inl i))
    change 3 * (g (.inl i) + ∑ j, (if tag i j then 0 else x i j)) = _ at hh
    rw [hgrow, sum_split (x i) (tag i)] at hh
    simpa [f, sum_split (m i) (tag i)] using hh
  · intro j
    have hh := hgd (.inr (.inl j))
    change 3 * -(g (.inr (.inr j)) + ∑ i, (if tag i j then 0 else x i j)) = _ at hh
    rw [hgcol, sum_split (fun i => x i j) (fun i => tag i j)] at hh
    have he := sum_split (fun i => m i j) (fun i => tag i j)
    simp only [f, he] at hh
    omega
  · intro i
    simpa only [hgrow, f] using hg (.inl i)
  · intro j
    simpa only [hgcol, f] using hg (.inr (.inr j))

/-! ## Permutation decomposition of signed integer lifts -/

def permEntry {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (i j : α) : ℕ :=
  if σ i = j then 1 else 0

theorem permEntry_row {α : Type*} [DecidableEq α] [Fintype α] (σ : Equiv.Perm α) (i : α) :
    ∑ j, permEntry σ i j = 1 := by simp [permEntry]

theorem permEntry_col {α : Type*} [DecidableEq α] [Fintype α] (σ : Equiv.Perm α) (j : α) :
    ∑ i, permEntry σ i j = 1 := by
  have h (i : α) : (σ i = j) = (i = σ.symm j) := by
    exact propext σ.eq_symm_apply.symm
  simp [permEntry, h]

theorem transport {α : Type*} [Fintype α] (r c : α → ℕ) (hc : ∑ i, r i = ∑ j, c j) :
    ∃ Z : α → α → ℕ, (∀ i, ∑ j, Z i j = r i) ∧ (∀ j, ∑ i, Z i j = c j) := by
  classical
  generalize htot : (∑ i, r i) = t
  induction t generalizing r c with
  | zero =>
    have hr : ∀ i, r i = 0 := by simpa using (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (r i))).1 htot
    have hc' : ∀ j, c j = 0 := by
      rw [htot] at hc
      simpa using (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (c j))).1 hc.symm
    exact ⟨fun _ _ => 0, by simp [hr], by simp [hc']⟩
  | succ t ih =>
    have hex (u : α → ℕ) (hu : ∑ a, u a = t+1) : ∃ a, 0 < u a := by
      by_contra! hn
      have hz : ∀ a, u a = 0 := fun a => Nat.eq_zero_of_le_zero (hn a)
      simp [hz] at hu
    obtain ⟨i, hi⟩ := hex r htot
    obtain ⟨j, hj⟩ := hex c (hc ▸ htot)
    let er (a : α) : ℕ := if a = i then 1 else 0
    let ec (a : α) : ℕ := if a = j then 1 else 0
    let r' (a : α) := r a - er a
    let c' (a : α) := c a - ec a
    have hri (a : α) : r' a + er a = r a := by
      by_cases ha : a = i
      all_goals simp_all [r', er]
      omega
    have hcj (a : α) : c' a + ec a = c a := by
      by_cases ha : a = j
      all_goals simp_all [c', ec]
      omega
    have hsr : (∑ a, r' a) = t := by
      have h := sum_congr (s₁ := (univ : Finset α)) rfl (fun a _ => hri a)
      simp [sum_add_distrib, er, htot] at h
      omega
    have hsc : (∑ a, c' a) = t := by
      have h := sum_congr (s₁ := (univ : Finset α)) rfl (fun a _ => hcj a)
      simp [sum_add_distrib, ec, ← hc, htot] at h
      omega
    obtain ⟨Z, hZr, hZc⟩ := ih r' c' (hsr.trans hsc.symm) hsr
    refine ⟨fun a b => Z a b + er a * ec b, ?_, ?_⟩
    · intro a
      simp [sum_add_distrib, ec, hZr, hri]
    · intro b
      simp [sum_add_distrib, er, hZc, hcj]

theorem regular_decomp {α : Type*} [Fintype α] [DecidableEq α] (M : α → α → ℕ) (k : ℕ)
    (hr : ∀ i, ∑ j, M i j = k) (hc : ∀ j, ∑ i, M i j = k) :
    ∃ l : List (Equiv.Perm α), l.length = k ∧
      ∀ i j, M i j = (l.map (fun σ => permEntry σ i j)).sum := by
  classical
  induction k generalizing M with
  | zero =>
    refine ⟨[], rfl, fun i j => ?_⟩
    simpa using (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (M i j))).1 (hr i) j (mem_univ j)
  | succ k ih =>
    let N (i : α) := univ.filter fun j => 0 < M i j
    have hhall (s : Finset α) : s.card ≤ (s.biUnion N).card := by
      have hrs (i : α) : ∑ j ∈ N i, M i j = k + 1 := by
        rw [← hr i]
        refine sum_subset (subset_univ _) (fun j _ h => ?_)
        simp [N] at h
        omega
      have h : s.card * (k+1) ≤ (s.biUnion N).card * (k+1) := calc
        _ = ∑ i ∈ s, ∑ j ∈ N i, M i j := by simp [hrs]
        _ ≤ ∑ i ∈ s, ∑ j ∈ s.biUnion N, M i j := by
          exact sum_le_sum fun i hi => sum_le_sum_of_subset (subset_biUnion_of_mem N hi)
        _ = ∑ j ∈ s.biUnion N, ∑ i ∈ s, M i j := sum_comm
        _ ≤ ∑ j ∈ s.biUnion N, (k+1) := by
          refine sum_le_sum fun j _ => ?_
          rw [← hc j]
          exact sum_le_sum_of_subset (subset_univ _)
        _ = _ := by simp
      exact le_of_mul_le_mul_right h (by omega)
    obtain ⟨a, ha, hNa⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 hhall
    let σ : Equiv.Perm α := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha)
    have hsupport (i j : α) : permEntry σ i j ≤ M i j := by
      by_cases hh : σ i = j
      · subst j
        have hpos : 0 < M i (a i) := by simpa [N] using hNa i
        simpa [permEntry, σ] using Nat.succ_le_of_lt hpos
      · simp [permEntry, hh]
    let M' (i j : α) := M i j - permEntry σ i j
    have hsplit (i j : α) : M' i j + permEntry σ i j = M i j :=
      Nat.sub_add_cancel (hsupport i j)
    have hrow (i : α) : ∑ j, M' i j = k := by
      have h := sum_congr (s₁ := (univ : Finset α)) rfl (fun j _ => hsplit i j)
      simp [sum_add_distrib, permEntry_row, hr] at h
      omega
    have hcol (j : α) : ∑ i, M' i j = k := by
      have h := sum_congr (s₁ := (univ : Finset α)) rfl (fun i _ => hsplit i j)
      simp [sum_add_distrib, permEntry_col, hc] at h
      omega
    obtain ⟨l, hl, hM⟩ := ih M' hrow hcol
    refine ⟨σ::l, by simp [hl], fun i j => ?_⟩
    simp only [List.map_cons, List.sum_cons, ← hM]
    rw [add_comm, hsplit]

def Short {α : Type*} [DecidableEq α] (A : α → α → ZMod 3) (k : ℕ) : Prop :=
  ∃ L : List ((ZMod 3) × Equiv.Perm α), L.length ≤ k ∧
    ∀ i j, A i j = (L.map fun x => x.1 * (permEntry x.2 i j : ZMod 3)).sum

theorem signed_lift {α : Type*} [Fintype α] [DecidableEq α] (D : α → α → ℤ) (p q : ℕ)
    (hr : ∀ i, ∑ j, D i j = (p : ℤ) - q) (hc : ∀ j, ∑ i, D i j = (p : ℤ) - q)
    (hnr : ∀ i, ∑ j, (-D i j).toNat ≤ q)
    (hnc : ∀ j, ∑ i, (-D i j).toNat ≤ q) :
    Short (fun i j => (D i j : ZMod 3)) (p+q) := by
  let P (i j : α) := (D i j).toNat
  let Q (i j : α) := (-D i j).toNat
  have hD (i j : α) : (P i j : ℤ) - Q i j = D i j := by dsimp [P, Q]; omega
  let r (i : α) := q - ∑ j, Q i j
  let c (j : α) := q - ∑ i, Q i j
  have hqr (i : α) : (∑ j, Q i j) + r i = q := by dsimp [r, Q]; have := hnr i; omega
  have hqc (j : α) : (∑ i, Q i j) + c j = q := by dsimp [c, Q]; have := hnc j; omega
  have htot : ∑ i, r i = ∑ j, c j := by
    have hs := sum_congr (s₁ := (univ : Finset α)) rfl (fun i _ => hqr i)
    have ht := sum_congr (s₁ := (univ : Finset α)) rfl (fun j _ => hqc j)
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hs ht
    rw [sum_comm (f := Q)] at hs
    omega
  obtain ⟨Z, hzr, hzc⟩ := transport r c htot
  have hpr (i : α) : ∑ j, (P i j + Z i j) = p := by
    have h := sum_congr (s₁ := (univ : Finset α)) rfl (fun j _ => hD i j)
    rw [sum_sub_distrib, hr, ← Nat.cast_sum, ← Nat.cast_sum] at h
    have ht := hqr i
    rw [sum_add_distrib, hzr]
    omega
  have hpc (j : α) : ∑ i, (P i j + Z i j) = p := by
    have h := sum_congr (s₁ := (univ : Finset α)) rfl (fun i _ => hD i j)
    rw [sum_sub_distrib, hc, ← Nat.cast_sum, ← Nat.cast_sum] at h
    have ht := hqc j
    rw [sum_add_distrib, hzc]
    omega
  obtain ⟨lp, hlp, hp⟩ := regular_decomp (fun i j => P i j + Z i j) p hpr hpc
  obtain ⟨lq, hlq, hq⟩ := regular_decomp (fun i j => Q i j + Z i j) q
    (fun i => by simp only [sum_add_distrib, hzr, hqr])
    (fun j => by simp only [sum_add_distrib, hzc, hqc])
  refine ⟨lp.map (fun a => (1,a)) ++ lq.map (fun a => (-1,a)), by simp [hlp, hlq], ?_⟩
  intro i j
  simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def,
    one_mul, neg_one_mul]
  have hcast (l : List (Equiv.Perm α)) :
      ((l.map (fun σ => permEntry σ i j)).sum : ZMod 3) =
        (l.map (fun σ => (permEntry σ i j : ZMod 3))).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  have hneg (l : List (Equiv.Perm α)) :
      (l.map (fun σ => -(permEntry σ i j : ZMod 3))).sum =
        -(l.map (fun σ => (permEntry σ i j : ZMod 3))).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, add_comm]
  rw [hneg, ← hcast, ← hcast, ← hp, ← hq, ← hD]
  push_cast
  ring

/-! ## The general negative-mass estimate -/

def GoodPosition {α : Type*} (A : α → α → ZMod 3) (i j : α) : Prop :=
  A i j ≠ 0 ∨ ((∃ k, k ≠ j ∧ A i k = 0) ∧ (∃ k, k ≠ i ∧ A k j = 0))

theorem avoid_isolated_zeros {α : Type*} [Fintype α] (A : α → α → ZMod 3)
    (hr : ∀ i, ∃ j, A i j ≠ 0) (hc : ∀ j, ∃ i, A i j ≠ 0) :
    ∃ σ : Equiv.Perm α, ∀ i, GoodPosition A i (σ i) := by
  classical
  let N (i : α) := univ.filter (GoodPosition A i)
  have hhall (S : Finset α) : S.card ≤ (S.biUnion N).card := by
    by_contra! hfail
    let T : Finset α := (S.biUnion N)ᶜ
    have hT : T.card = Fintype.card α - (S.biUnion N).card := card_compl _
    have hSle : S.card ≤ Fintype.card α := card_le_univ _
    have hNle : (S.biUnion N).card ≤ Fintype.card α := card_le_univ _
    have hTle : T.card ≤ Fintype.card α := card_le_univ _
    have hbig : Fintype.card α < S.card + T.card := by omega
    have hbad (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ T) : ¬ GoodPosition A i j := by
      have hnot : j ∉ S.biUnion N := mem_compl.mp hj
      exact fun h => hnot (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    have hz (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ T) : A i j = 0 := by
      by_contra hn
      exact hbad i hi j hj (Or.inl hn)
    by_cases hs : 1 < S.card
    · by_cases ht : 1 < T.card
      · obtain ⟨i,hi,i',hi',hii⟩ := one_lt_card.mp hs
        obtain ⟨j,hj,j',hj',hjj⟩ := one_lt_card.mp ht
        exact hbad i hi j hj (Or.inr ⟨⟨j',hjj.symm,hz i hi j' hj'⟩,
          ⟨i',hii.symm,hz i' hi' j hj⟩⟩)
      · have hsall : S = univ := by
          apply eq_of_subset_of_card_le (subset_univ S)
          simp only [card_univ]
          omega
        obtain ⟨j,hj⟩ : T.Nonempty := card_pos.mp (by omega)
        obtain ⟨i,hi⟩ := hc j
        exact hi (hz i (by simp [hsall]) j hj)
    · have htall : T = univ := by
        apply eq_of_subset_of_card_le (subset_univ T)
        simp only [card_univ]
        omega
      obtain ⟨i,hi⟩ : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨j,hj⟩ := hr i
      exact hj (hz i hi j (by simp [htall]))
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hhall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (hs i)).2⟩

def liftUpper (a : ZMod 3) (e : ℤ) : ℤ := if a = 0 then 3*e else (a.val : ℤ)
def liftMass (a : ZMod 3) (e : ℤ) : ℤ := liftUpper a e - e
def liftWeight (a : ZMod 3) (e : ℤ) : ℤ :=
  liftMass a e + if a = 1 then liftMass a e else 0

theorem zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a
  decide

theorem liftUpper_cast (a : ZMod 3) (e : ℤ) : (liftUpper a e : ZMod 3) = a := by
  by_cases ha : a = 0
  · subst a
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [liftUpper, h3]
  · simp [liftUpper, ha]

theorem weight_le (a : ZMod 3) (e : ℤ) (he : e = 0 ∨ e = 1) : liftWeight a e ≤ 2 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases he with rfl | rfl <;>
    decide

theorem weight_strict_of_nonzero (a : ZMod 3) (ha : a ≠ 0) : liftWeight a 1 ≤ 1 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · exact (ha rfl).elim
  · decide
  · decide

theorem weight_zero : liftWeight 0 0 = 0 := by decide

theorem neg_part (a : ZMod 3) (e x : ℤ) (he : e = 0 ∨ e = 1)
    (hx : |3*x-liftMass a e| ≤ 2) :
    ((-(liftUpper a e - 3*x)).toNat : ℤ) ≤ x + if a = 1 then x else 0 := by
  rw [abs_le] at hx
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases he with rfl | rfl
  · change (-2 ≤ 3*x-0 ∧ 3*x-0 ≤ 2) at hx
    change ((-(0-3*x)).toNat : ℤ) ≤ x+0
    omega
  · change (-2 ≤ 3*x-2 ∧ 3*x-2 ≤ 2) at hx
    change ((-(3-3*x)).toNat : ℤ) ≤ x+0
    omega
  · change (-2 ≤ 3*x-1 ∧ 3*x-1 ≤ 2) at hx
    change ((-(1-3*x)).toNat : ℤ) ≤ x+x
    omega
  · change (-2 ≤ 3*x-0 ∧ 3*x-0 ≤ 2) at hx
    change ((-(1-3*x)).toNat : ℤ) ≤ x+x
    omega
  · change (-2 ≤ 3*x-2 ∧ 3*x-2 ≤ 2) at hx
    change ((-(2-3*x)).toNat : ℤ) ≤ x+0
    omega
  · change (-2 ≤ 3*x-1 ∧ 3*x-1 ≤ 2) at hx
    change ((-(2-3*x)).toNat : ℤ) ≤ x+0
    omega

theorem line_negative {α : Type*} [Fintype α] (a : α → ZMod 3) (e x : α → ℤ) (s : ℕ)
    (hs : s ≤ 1) (he : ∀ i, e i = 0 ∨ e i = 1)
    (hx : ∀ i, |3 * x i - liftMass (a i) (e i)| ≤ 2)
    (hm : 3 * ∑ i, x i = ∑ i, liftMass (a i) (e i))
    (ht : |3 * (∑ i, (if a i = 1 then x i else 0)) -
      ∑ i, (if a i = 1 then liftMass (a i) (e i) else 0)| ≤ 2)
    (hstrict : s = 1 → ∃ i, liftWeight (a i) (e i) ≤ 1) :
    ∑ i, (-(liftUpper (a i) (e i) - 3*x i)).toNat ≤ (2 * Fintype.card α + 2 - s) / 3 := by
  classical
  have hsum (i : α) : liftWeight (a i) (e i) ≤ 2 := weight_le _ _ (he i)
  have hw : (∑ i, liftWeight (a i) (e i)) ≤ 2 * (Fintype.card α : ℤ) - s := by
    by_cases h : s = 1
    · obtain ⟨i,hi⟩ := hstrict h
      calc
        _ ≤ ∑ j : α, (2 - (if j = i then 1 else 0) : ℤ) := sum_le_sum fun j _ => by
          by_cases hj : j = i
          · simpa [hj] using hi
          · simpa [hj] using hsum j
        _ = _ := by simp [h, sum_sub_distrib, mul_comm]
    · have h0 : s = 0 := by omega
      simpa [h0, mul_comm] using sum_le_sum (s := (univ : Finset α)) (fun i _ => hsum i)
  have hn := sum_le_sum (s := (univ : Finset α)) (fun i _ => neg_part (a i) (e i) (x i) (he i) (hx i))
  rw [← Nat.cast_sum, sum_add_distrib] at hn
  simp only [liftWeight, sum_add_distrib] at hw
  rw [abs_le] at ht
  omega

theorem row_strict {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ZMod 3)
    (σ : Equiv.Perm α) (hgood : ∀ i, GoodPosition A i (σ i)) (i : α) :
    ∃ j, liftWeight (A i j) (permEntry σ i j : ℤ) ≤ 1 := by
  rcases hgood i with h | ⟨⟨j,hj,h0⟩,_⟩
  · exact ⟨σ i, by simpa [permEntry] using weight_strict_of_nonzero _ h⟩
  · refine ⟨j, ?_⟩
    simp [h0, permEntry, Ne.symm hj, weight_zero]

theorem col_strict {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ZMod 3)
    (σ : Equiv.Perm α) (hgood : ∀ i, GoodPosition A i (σ i)) (j : α) :
    ∃ i, liftWeight (A i j) (permEntry σ i j : ℤ) ≤ 1 := by
  have hg : GoodPosition A (σ.symm j) j := by simpa using hgood (σ.symm j)
  rcases hg with h | ⟨_,⟨i,hi,h0⟩⟩
  · exact ⟨σ.symm j, by simpa [permEntry] using weight_strict_of_nonzero _ h⟩
  · have hne : σ i ≠ j := fun hh => hi (σ.eq_symm_apply.mpr hh)
    refine ⟨i, ?_⟩
    simp [h0, permEntry, hne, weight_zero]

theorem short_main {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → ZMod 3) (s : ℕ)
    (hs : s ≤ 1) (hr : ∀ i, ∑ j, A i j = (s : ZMod 3)) (hc : ∀ j, ∑ i, A i j = (s : ZMod 3)) :
    Short A (2 * ((2 * Fintype.card α + 2 - s) / 3) + s) := by
  classical
  have hs01 : s = 0 ∨ s = 1 := by omega
  have ex : ∃ σ : Equiv.Perm α, s = 1 → ∀ i, GoodPosition A i (σ i) := by
    rcases hs01 with h | h
    · exact ⟨Equiv.refl _, by omega⟩
    · have hx (u : α → ZMod 3) (hu : ∑ i, u i = (s : ZMod 3)) : ∃ i, u i ≠ 0 := by
        by_contra! hz
        simp [hz,h] at hu
      obtain ⟨σ,hσ⟩ := avoid_isolated_zeros A (fun i => hx _ (hr i)) (fun j => hx _ (hc j))
      exact ⟨σ,fun _ => hσ⟩
  obtain ⟨σ,hσ⟩ := ex
  let e (i j : α) : ℤ := (s : ℤ) * (permEntry σ i j : ℤ)
  have he (i j : α) : e i j = 0 ∨ e i j = 1 := by
    rcases hs01 with h | h
    · simp [e,h]
    · by_cases h' : σ i = j <;> simp [e,h,permEntry,h']
  have her (i : α) : ∑ j, e i j = s := by
    simp only [e, ← mul_sum, ← Nat.cast_sum, permEntry_row, Nat.cast_one, mul_one]
  have hec (j : α) : ∑ i, e i j = s := by
    simp only [e, ← mul_sum, ← Nat.cast_sum, permEntry_col, Nat.cast_one, mul_one]
  let U (i j : α) := liftUpper (A i j) (e i j)
  let m (i j : α) := liftMass (A i j) (e i j)
  have hU (i j : α) : (U i j : ZMod 3) = A i j := liftUpper_cast _ _
  have hmass (i j : α) : m i j = U i j - e i j := rfl
  have hd (a : α → ZMod 3) (u e' m' : α → ℤ)
      (hm : ∀ k, m' k = u k - e' k)
      (hu : ∀ k, (u k : ZMod 3) = a k)
      (ha : ∑ k, a k = (s : ZMod 3)) (he' : ∑ k, e' k = s) : 3 ∣ ∑ k, m' k := by
    change ((3 : ℕ) : ℤ) ∣ ∑ k, m' k
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3]
    simp_rw [hm]
    simp only [sum_sub_distrib, Int.cast_sub, Int.cast_sum, hu, ha]
    rw [← Int.cast_sum, he']
    simp
  obtain ⟨x,hx,hxr,hxc,txr,txc⟩ := round_matrix (fun i j => decide (A i j = 1)) m
    (fun i => hd (A i) (U i) (e i) (m i) (hmass i) (hU i) (hr i) (her i))
    (fun j => hd (fun i => A i j) (fun i => U i j) (fun i => e i j) (fun i => m i j)
      (fun i => hmass i j) (fun i => hU i j) (hc j) (hec j))
  simp only [decide_eq_true_eq] at txr txc
  let D (i j : α) := U i j - 3*x i j
  have hsrow (i : α) : ∑ j, D i j = (s : ℤ) := by
    have h := hxr i
    simp only [hmass, sum_sub_distrib, her] at h
    simp only [D, sum_sub_distrib, ← mul_sum]
    omega
  have hscol (j : α) : ∑ i, D i j = (s : ℤ) := by
    have h := hxc j
    simp only [hmass, sum_sub_distrib, hec] at h
    simp only [D, sum_sub_distrib, ← mul_sum]
    omega
  let q := (2 * Fintype.card α + 2 - s) / 3
  have habrow (i : α) : ∑ j, (-D i j).toNat ≤ q :=
    line_negative (A i) (e i) (x i) s hs (he i) (hx i) (hxr i) (txr i) (fun h => by
      simpa [e,h] using row_strict A σ (hσ h) i)
  have habcol (j : α) : ∑ i, (-D i j).toNat ≤ q :=
    line_negative (fun i => A i j) (fun i => e i j) (fun i => x i j) s hs
      (fun i => he i j) (fun i => hx i j) (hxc j) (txc j) (fun h => by
        simpa [e,h] using col_strict A σ (hσ h) j)
  have hD : (fun i j => (D i j : ZMod 3)) = A := by
    funext i j
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [D,hU,h3]
  rw [show 2 * ((2 * Fintype.card α + 2 - s) / 3) + s = (q+s)+q by dsimp [q]; omega,
    ← hD]
  exact signed_lift D (q+s) q
    (fun i => by rw [hsrow]; push_cast; ring)
    (fun j => by rw [hscol]; push_cast; ring) habrow habcol

/-! ## The order-four case -/

theorem outside_pair {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : 2 < S.card) (a b : α) : ∃ x ∈ S, x ≠ a ∧ x ≠ b := by
  by_contra! h
  have hs : S ⊆ {a,b} := by
    intro x hx
    simp only [mem_insert, mem_singleton]
    by_contra! hn
    exact hn.2 (h x hx hn.1)
  have hc := card_le_card hs
  have hp : ({a,b} : Finset α).card ≤ 2 := by
    have := card_insert_le a ({b} : Finset α)
    simpa using this
  omega

theorem second_matching (A : Fin 4 → Fin 4 → ZMod 3) (σ : Equiv.Perm (Fin 4))
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    ∃ τ : Equiv.Perm (Fin 4), ∀ i, GoodPosition A i (τ i) ∧
      (σ i = τ i → A i (τ i) ≠ 2) := by
  classical
  let N (i : Fin 4) := univ.filter (fun j => GoodPosition A i j ∧ (σ i = j → A i j ≠ 2))
  have hhall (S : Finset (Fin 4)) : S.card ≤ (S.biUnion N).card := by
    by_contra! hfail
    let T : Finset (Fin 4) := (S.biUnion N)ᶜ
    have hTc : T.card = 4 - (S.biUnion N).card := by simp [T, card_compl]
    have hSle : S.card ≤ 4 := by simpa using card_le_univ S
    have hTle : T.card ≤ 4 := by simpa using card_le_univ T
    have hNle : (S.biUnion N).card ≤ 4 := by simpa using card_le_univ (S.biUnion N)
    have hbig : 4 < S.card + T.card := by omega
    have hbad (i : Fin 4) (hi : i ∈ S) (j : Fin 4) (hj : j ∈ T) :
        ¬ (GoodPosition A i j ∧ (σ i = j → A i j ≠ 2)) := by
      exact fun h => (mem_compl.mp hj) (mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have hz (i : Fin 4) (hi : i ∈ S) (j : Fin 4) (hj : j ∈ T) (hn : σ i ≠ j) : A i j = 0 := by
      by_contra h
      exact hbad i hi j hj ⟨Or.inl h,fun x => (hn x).elim⟩
    by_cases hs : 1 < S.card
    · by_cases ht : 1 < T.card
      · by_cases hs3 : 2 < S.card
        · obtain ⟨j,hj,j',hj',hjj⟩ := one_lt_card.mp ht
          obtain ⟨i,hi,hij,hij'⟩ := outside_pair S hs3 (σ.symm j) (σ.symm j')
          obtain ⟨i',hi',hii',hi'j⟩ := outside_pair S hs3 i (σ.symm j)
          have hne : σ i ≠ j := fun h => hij (σ.eq_symm_apply.mpr h)
          have hne' : σ i ≠ j' := fun h => hij' (σ.eq_symm_apply.mpr h)
          have hn'e : σ i' ≠ j := fun h => hi'j (σ.eq_symm_apply.mpr h)
          exact hbad i hi j hj ⟨Or.inr ⟨⟨j',hjj.symm,hz i hi j' hj' hne'⟩,
            ⟨i',hii',hz i' hi' j hj hn'e⟩⟩,fun h => (hne h).elim⟩
        · have ht3 : 2 < T.card := by omega
          obtain ⟨i,hi,i',hi',hii⟩ := one_lt_card.mp hs
          obtain ⟨j,hj,hji,hji'⟩ := outside_pair T ht3 (σ i) (σ i')
          obtain ⟨j',hj',hjj',hj'i⟩ := outside_pair T ht3 j (σ i)
          exact hbad i hi j hj ⟨Or.inr ⟨⟨j',hjj',hz i hi j' hj' hj'i.symm⟩,
            ⟨i',hii.symm,hz i' hi' j hj hji'.symm⟩⟩,fun h => (hji h.symm).elim⟩
      · have hsall : S = univ := by
          apply eq_of_subset_of_card_le (subset_univ S)
          simp only [card_univ, Fintype.card_fin]
          omega
        obtain ⟨j,hj⟩ : T.Nonempty := card_pos.mp (by omega)
        have he (i : Fin 4) : A i j = if i = σ.symm j then A (σ.symm j) j else 0 := by
          by_cases h : i = σ.symm j
          · simp [h]
          · exact (hz i (by simp [hsall]) j hj (fun h' => h (σ.eq_symm_apply.mpr h'))).trans
              (if_neg h).symm
        have hh : A (σ.symm j) j = 1 := by
          calc
            _ = ∑ i : Fin 4, (if i = σ.symm j then A (σ.symm j) j else 0) := by simp
            _ = ∑ i, A i j := (sum_congr rfl (fun i _ => he i)).symm
            _ = 1 := hc j
        exact hbad (σ.symm j) (by simp [hsall]) j hj
          ⟨Or.inl (by rw [hh]; decide), fun _ => by rw [hh]; decide⟩
    · have htall : T = univ := by
        apply eq_of_subset_of_card_le (subset_univ T)
        simp only [card_univ, Fintype.card_fin]
        omega
      obtain ⟨i,hi⟩ : S.Nonempty := card_pos.mp (by omega)
      have he (j : Fin 4) : A i j = if j = σ i then A i (σ i) else 0 := by
        by_cases h : j = σ i
        · simp [h]
        · exact (hz i hi j (by simp [htall]) (Ne.symm h)).trans (if_neg h).symm
      have hh : A i (σ i) = 1 := by
        calc
          _ = ∑ j : Fin 4, (if j = σ i then A i (σ i) else 0) := by simp
          _ = ∑ j, A i j := (sum_congr rfl (fun j _ => he j)).symm
          _ = 1 := hr i
      exact hbad i hi (σ i) (by simp [htall])
        ⟨Or.inl (by rw [hh]; decide), fun _ => by rw [hh]; decide⟩
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hhall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (hs i)).2⟩

theorem zero_tag_choice {α : Type*} [DecidableEq α] (A : α → α → ZMod 3)
    (σ : Equiv.Perm α) (hσ : ∀ i, GoodPosition A i (σ i)) (i j : α)
    (h0 : A i j = 0) (h1 : permEntry σ i j ≠ 0) :
    (∃ k, k ≠ j ∧ A i k = 0) ∧ (∃ k, k ≠ i ∧ A k j = 0) := by
  have hs : σ i = j := by
    by_contra h
    exact h1 (by simp [permEntry,h])
  have hg := hσ i
  rw [hs] at hg
  exact hg.resolve_left (by simpa using h0)

theorem line_four_negative (a : Fin 4 → ZMod 3) (x : Fin 4 → ℤ)
    (hx : ∀ j, x j = 0 ∨ x j = 1)
    (hm : 3 * ∑ j, x j = (∑ j, ((a j).val : ℤ)) + 2)
    (hzero : (∑ j, (if a j = 0 then x j else 0)) ≤ 1)
    (hmore : ∀ j, a j = 0 → x j = 1 → ∃ k, k ≠ j ∧ a k = 0) :
    ∑ j, (-( ((a j).val : ℤ) - 3 * x j)).toNat ≤ 4 := by
  let d (v : ZMod 3) := ∑ j : Fin 4, (if a j = v then 1 else 0 : ℤ)
  let k (v : ZMod 3) := ∑ j : Fin 4, (if a j = v then x j else 0 : ℤ)
  have hd (v : ZMod 3) : 0 ≤ d v := by
    apply sum_nonneg
    intro j _
    split <;> omega
  have hk (v : ZMod 3) : 0 ≤ k v := by
    apply sum_nonneg
    intro j _
    have h := hx j
    split <;> omega
  have hkd (v : ZMod 3) : k v ≤ d v := by
    apply sum_le_sum
    intro j _
    have h := hx j
    split <;> omega
  have hds : d 0 + d 1 + d 2 = 4 := by
    dsimp [d]
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ j : Fin 4, (1 : ℤ) := by
        apply sum_congr rfl
        intro j _
        rcases zmod3_cases (a j) with h|h|h <;> rw [h] <;> decide
      _ = _ := by simp
  have hks : k 0 + k 1 + k 2 = ∑ j, x j := by
    dsimp [k]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases zmod3_cases (a j) with h|h|h <;> rw [h] <;>
      simp only [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
        if_true, if_false, zero_add, add_zero]
  have hval : (∑ j, ((a j).val : ℤ)) = d 1 + 2*d 2 := by
    dsimp [d]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases zmod3_cases (a j) with h|h|h <;> rw [h] <;> decide
  have hsumneg : ((∑ j, (-( ((a j).val : ℤ) - 3*x j)).toNat : ℕ) : ℤ) =
      3*k 0 + 2*k 1 + k 2 := by
    dsimp [k]
    rw [Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases zmod3_cases (a j) with h|h|h <;> rcases hx j with h'|h' <;>
      rw [h,h'] <;> decide
  have hz (h : 0 < k 0) : 2 ≤ d 0 := by
    have hex : ∃ j, a j = 0 ∧ x j = 1 := by
      by_contra! hn
      have hh (j : Fin 4) : (if a j = 0 then x j else 0) = 0 := by
        by_cases hj : a j = 0
        · simp only [hj, if_true]
          rcases hx j with ht|ht
          · exact ht
          · exact (hn j hj ht).elim
        · simp [hj]
      simp [k,hh] at h
    obtain ⟨j,hj,hjx⟩ := hex
    obtain ⟨j',hne,hj'⟩ := hmore j hj hjx
    calc
      (2 : ℤ) = ∑ l ∈ ({j',j} : Finset (Fin 4)), (if a l = 0 then 1 else 0 : ℤ) := by
        have hno : j' ∉ ({j} : Finset (Fin 4)) := by simpa using hne
        rw [sum_insert hno, sum_singleton, if_pos hj, if_pos hj']
        decide
      _ ≤ d 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro l _ _
        split <;> omega)
  have hz' : k 0 ≤ 1 := hzero
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hk0 := hk 0
  have hk1 := hk 1
  have hk2 := hk 2
  have hkd1 := hkd 1
  have hkd2 := hkd 2
  rw [← hks,hval] at hm
  by_cases h : 0 < k 0
  · have := hz h
    omega
  · omega

theorem short_four_analytic (A : Fin 4 → Fin 4 → ZMod 3)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) : Short A 6 := by
  have hx (u : Fin 4 → ZMod 3) (hu : ∑ i, u i = 1) : ∃ i, u i ≠ 0 := by
    by_contra! hz
    simp [hz] at hu
  obtain ⟨σ,hσ⟩ := avoid_isolated_zeros A (fun i => hx _ (hr i)) (fun j => hx _ (hc j))
  obtain ⟨τ,hτ⟩ := second_matching A σ hr hc
  let e (i j : Fin 4) : ℤ := (permEntry σ i j : ℤ) + (permEntry τ i j : ℤ)
  let M (i j : Fin 4) : ℤ := ((A i j).val : ℤ) + e i j
  have her (i : Fin 4) : ∑ j, e i j = 2 := by
    simp only [e, sum_add_distrib, ← Nat.cast_sum, permEntry_row, Nat.cast_one]
    decide
  have hec (j : Fin 4) : ∑ i, e i j = 2 := by
    simp only [e, sum_add_distrib, ← Nat.cast_sum, permEntry_col, Nat.cast_one]
    decide
  have hd (a : Fin 4 → ZMod 3) (b : Fin 4 → ℤ)
      (ha : ∑ j, a j = 1) (hb : ∑ j, b j = 2) :
      3 ∣ ∑ j, (((a j).val : ℤ) + b j) := by
    change ((3 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3]
    simp only [sum_add_distrib, Int.cast_add, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val, ha]
    rw [← Int.cast_sum, hb]
    decide
  have he0 (i j : Fin 4) : 0 ≤ e i j := by dsimp [e]; positivity
  have hm (i j : Fin 4) : 0 ≤ M i j ∧ M i j ≤ 3 := by
    constructor
    · dsimp [M]
      have := he0 i j
      positivity
    · have ha := ZMod.val_lt (A i j)
      have hσ₂ (h1 : σ i = j) (h2 : τ i = j) : A i j ≠ 2 := by
        have h := (hτ i).2 (h1.trans h2.symm)
        simpa [h2] using h
      by_cases h1 : σ i = j <;> by_cases h2 : τ i = j <;>
        simp only [M,e,permEntry,h1,h2,if_true,if_false,Nat.cast_zero,Nat.cast_one] <;> try omega
      have h3 := hσ₂ h1 h2
      rcases zmod3_cases (A i j) with h|h|h
      · rw [h]; decide
      · rw [h]; decide
      · exact (h3 h).elim
  obtain ⟨x,hb,hxr,hxc,htr,htc⟩ := round_matrix (fun i j => decide (A i j = 0)) M
    (fun i => hd (A i) (e i) (hr i) (her i))
    (fun j => hd (fun i => A i j) (fun i => e i j) (hc j) (hec j))
  simp only [decide_eq_true_eq] at htr htc
  have hx01 (i j : Fin 4) : x i j = 0 ∨ x i j = 1 := by
    have hh := abs_le.mp (hb i j)
    have ht := hm i j
    omega
  have hzpos (i j : Fin 4) (h0 : A i j = 0) (h1 : x i j = 1) :
      (∃ k, k ≠ j ∧ A i k = 0) ∧ (∃ k, k ≠ i ∧ A k j = 0) := by
    have hp := abs_le.mp (hb i j)
    simp only [M,h0, ZMod.val_zero, Nat.cast_zero, zero_add,h1] at hp
    have hq : permEntry σ i j ≠ 0 ∨ permEntry τ i j ≠ 0 := by
      by_contra! h
      simp [e,h.1,h.2] at hp
    rcases hq with h|h
    · exact zero_tag_choice A σ hσ i j h0 h
    · exact zero_tag_choice A τ (fun i => (hτ i).1) i j h0 h
  have htag (a : Fin 4 → ZMod 3) (e' : Fin 4 → ℤ) (x' : Fin 4 → ℤ)
      (hb' : ∀ j, 0 ≤ e' j) (hs : ∑ j, e' j = 2)
      (hx' : |3 * (∑ j, if a j = 0 then x' j else 0) -
        ∑ j, (if a j = 0 then (((a j).val : ℤ) + e' j) else 0)| ≤ 2) :
      (∑ j, (if a j = 0 then x' j else 0)) ≤ 1 := by
    have heq (j : Fin 4) : (if a j = 0 then (((a j).val : ℤ) + e' j) else 0) =
        if a j = 0 then e' j else 0 := by
      by_cases h : a j = 0 <;> simp only [h, if_true, if_false, ZMod.val_zero, Nat.cast_zero, zero_add]
    simp only [heq, abs_le] at hx'
    have hle : (∑ j, (if a j = 0 then e' j else 0)) ≤ 2 := by
      rw [← hs]
      apply sum_le_sum
      intro j _
      have := hb' j
      split <;> omega
    omega
  let D (i j : Fin 4) := ((A i j).val : ℤ) - 3*x i j
  have hsumr (i : Fin 4) : 3 * ∑ j, x i j = (∑ j, ((A i j).val : ℤ)) + 2 := by
    simpa [M,sum_add_distrib,her] using hxr i
  have hsumc (j : Fin 4) : 3 * ∑ i, x i j = (∑ i, ((A i j).val : ℤ)) + 2 := by
    simpa [M,sum_add_distrib,hec] using hxc j
  have dr (i : Fin 4) : ∑ j, D i j = -2 := by
    have := hsumr i
    simp only [D,sum_sub_distrib,← mul_sum]
    omega
  have dc (j : Fin 4) : ∑ i, D i j = -2 := by
    have := hsumc j
    simp only [D,sum_sub_distrib,← mul_sum]
    omega
  have hn (i : Fin 4) : ∑ j, (-D i j).toNat ≤ 4 :=
    line_four_negative (A i) (x i) (hx01 i) (hsumr i)
      (htag (A i) (e i) (x i) (he0 i) (her i) (htr i))
      (fun j h0 h1 => (hzpos i j h0 h1).1)
  have hl (j : Fin 4) : ∑ i, (-D i j).toNat ≤ 4 :=
    line_four_negative (fun i => A i j) (fun i => x i j) (fun i => hx01 i j) (hsumc j)
      (htag (fun i => A i j) (fun i => e i j) (fun i => x i j)
        (fun i => he0 i j) (hec j) (htc j))
      (fun i h0 h1 => (hzpos i j h0 h1).2)
  have hD : (fun i j => (D i j : ZMod 3)) = A := by
    funext i j
    have h3 : (3 : ZMod 3) = 0 := by decide
    simp [D,h3]
  rw [← hD]
  exact signed_lift D 2 4 dr dc hn hl

/-! ## The exact statement -/

theorem short_mono {α : Type*} [DecidableEq α] {A : α → α → ZMod 3} {k l : ℕ}
    (h : Short A k) (hkl : k ≤ l) : Short A l := by
  obtain ⟨L,hL,hA⟩ := h
  exact ⟨L, hL.trans hkl, hA⟩

theorem short_neg {α : Type*} [DecidableEq α] {A : α → α → ZMod 3} {k : ℕ}
    (h : Short A k) : Short (fun i j => -A i j) k := by
  obtain ⟨L,hL,hA⟩ := h
  refine ⟨L.map fun x => (-x.1,x.2), by simpa using hL, fun i j => ?_⟩
  change -A i j = _
  rw [hA i j, List.map_map]
  clear hA hL
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at *
    simp only [Function.comp_def, neg_mul, neg_add] at *
    rw [← ih]

theorem short_zero (A : Fin 0 → Fin 0 → ZMod 3) : Short A 0 := by
  exact ⟨[], Nat.le_refl _, fun i => Fin.elim0 i⟩

theorem short_one (A : Fin 1 → Fin 1 → ZMod 3) : Short A 2 := by
  refine ⟨[(A 0 0,Equiv.refl _)], by simp, fun i j => ?_⟩
  fin_cases i; fin_cases j; simp [permEntry]

theorem short_two (A : Fin 2 → Fin 2 → ZMod 3) (s : ZMod 3)
    (hr : ∀ i, ∑ j, A i j = s) (hc : ∀ j, ∑ i, A i j = s) : Short A 3 := by
  have h00 := hr 0
  have h10 := hr 1
  have h01 := hc 0
  simp only [Fin.sum_univ_two] at h00 h10 h01
  have hne : A 1 0 = A 0 1 := by
    apply add_left_cancel (a := A 0 0)
    rw [h00, h01]
  have he : A 1 1 = A 0 0 := by
    apply add_right_cancel (b := A 0 1)
    rw [h00]
    simpa [hne, add_comm] using h10
  refine ⟨[(A 0 0,Equiv.refl _),(A 0 1,Equiv.swap 0 1)], by simp, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [permEntry, hne, he, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem short_positive (n : ℕ) (hn : 3 ≤ n) (A : Fin n → Fin n → ZMod 3)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    Short A ((3*n+1)/2) := by
  by_cases h : n = 4
  · subst n
    exact short_four_analytic A hr hc
  · have hb := short_main A 1 (by decide) (by simpa using hr) (by simpa using hc)
    simp only [Fintype.card_fin] at hb
    exact short_mono hb (by omega)

theorem short_all (n : ℕ) (A : Fin n → Fin n → ZMod 3) (s : ZMod 3)
    (hr : ∀ i, ∑ j, A i j = s) (hc : ∀ j, ∑ i, A i j = s) :
    Short A ((3*n+1)/2) := by
  by_cases hn : 3 ≤ n
  · rcases zmod3_cases s with rfl | rfl | rfl
    · have hb := short_main A 0 (by decide) (by simpa using hr) (by simpa using hc)
      simp only [Fintype.card_fin] at hb
      exact short_mono hb (by omega)
    · exact short_positive n hn A hr hc
    · have h : -(2 : ZMod 3) = 1 := by decide
      have hb := short_positive n hn (fun i j => -A i j)
        (fun i => by rw [sum_neg_distrib,hr,h])
        (fun j => by rw [sum_neg_distrib,hc,h])
      simpa using short_neg hb
  · interval_cases n
    · exact short_zero A
    · exact short_one A
    · exact short_two A s hr hc

theorem distinct_decomposition {α : Type*} [DecidableEq α] (A : α → α → ZMod 3) (k : ℕ)
    (h : Short A k) :
    ∃ S : Finset (Equiv.Perm α), S.card ≤ k ∧
      ∃ c : Equiv.Perm α → ZMod 3, ∀ i j, A i j = ∑ σ ∈ S, c σ * permEntry σ i j := by
  classical
  obtain ⟨L,hL,hA⟩ := h
  let f (i : Fin L.length) := L[i].2
  let S : Finset (Equiv.Perm α) := univ.image f
  let c (σ : Equiv.Perm α) := ∑ i ∈ univ.filter (fun i : Fin L.length => f i = σ), L[i].1
  have hS : S.card ≤ k := by
    have hh := card_image_le (s := (univ : Finset (Fin L.length))) (f := f)
    simpa [S] using hh.trans (by simpa using hL)
  refine ⟨S,hS,c,fun i j => ?_⟩
  rw [hA i j]
  have hgroup (σ : Equiv.Perm α) :
      ∑ a ∈ (univ.filter fun a : Fin L.length => f a = σ),
        L[a].1 * (permEntry (f a) i j : ZMod 3) =
      c σ * (permEntry σ i j : ZMod 3) := by
    dsimp only [c]
    rw [sum_mul]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
  simp_rw [← hgroup]
  rw [sum_fiberwise_of_maps_to (s := (univ : Finset (Fin L.length))) (t := S) (g := f)
    (fun a ha => mem_image.mpr ⟨a,ha,rfl⟩)]
  conv_lhs => rw [← List.ofFn_get L, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Myerson's third semi-magic-square question in MathOverflow answer 499014.
The integer expression (3*n+1)/2 is the ceiling of 3*n/2. -/
theorem semi_magic_mod_three (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 3))
    (h : ∃ s : ZMod 3, (∀ i, ∑ j, A i j = s) ∧ (∀ j, ∑ i, A i j = s)) :
    ∃ S : Finset (Equiv.Perm (Fin n)), S.card ≤ (3*n+1)/2 ∧
      ∃ c : Equiv.Perm (Fin n) → ZMod 3,
        ∀ i j, A i j = ∑ σ ∈ S, c σ * σ.permMatrix (ZMod 3) i j := by
  obtain ⟨s,hr,hc⟩ := h
  obtain ⟨S,hS,c,he⟩ := distinct_decomposition A _ (short_all n A s hr hc)
  have hp (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
      (permEntry σ i j : ZMod 3) = σ.permMatrix (ZMod 3) i j := by
    by_cases hij : σ i = j <;> simp [permEntry, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hij]
  exact ⟨S,hS,c,fun i j => by simpa only [hp] using he i j⟩

end Myerson
