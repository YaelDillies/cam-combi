/-
Copyright (c) 2025, 2026 Yahel Manor, Jing Guo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yahel Manor, Jing Guo
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Positivity

/-!
# Upper bound on `l`-intersecting families

This file proves an upper bound on `l`-intersecting families.

A family of sets is called `l`-intersecting if the size of the intersection of
any two sets in the family is at least `l`.

## Main results

* `IsIntersectingFamily.card_le_of_sized`: If `𝒜` is a family of `r`-subsets of a finite type
  `α`, and `𝒜` is `l`-intersecting, then `Nat.card 𝒜 ≤ ((card α) - l).choose (r - l)`.

## References

* Theorem 1.17 in the [lecture note](https://github.com/YaelDillies/maths-notes/blob/master/combinatorics.pdf)
-/

public section

open Fintype
open Finset

variable {α : Type*} [DecidableEq α]

private lemma Nat.choose_sub_le_choose_sub {n r a b : ℕ} (hab : a ≤ b) (hbr : b ≤ r) (hrn : r ≤ n) :
    (n - b).choose (r - b) ≤ (n - a).choose (r - a) := by
  rw [← Nat.choose_symm (by lia : r - b ≤ n - b), ← Nat.choose_symm (by lia : r - a ≤ n - a),
    show n - b - (r - b) = n - a - (r - a) by lia]
  exact Nat.choose_le_choose _ (by lia)

omit [DecidableEq α] in
/-- If every set of an `r`-uniform family `𝒜` contains `s`, then `𝒜` has at most
`(card α - #s).choose (r - #s)` elements, since `A ↦ A \ s` is injective on `𝒜`. -/
lemma Finset.card_le_choose_of_forall_subset [Fintype α] {r : ℕ} {𝒜 : Finset (Finset α)}
    {s : Finset α} (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (hs : ∀ A ∈ 𝒜, s ⊆ A) :
    #𝒜 ≤ (Fintype.card α - #s).choose (r - #s) := by
  classical
  rw [← card_univ_sdiff, ← card_powersetCard]
  refine card_le_card_of_injOn (· \ s) (fun A hA ↦ ?_) fun A hA B hB hAB ↦ ?_
  · simp [mem_powersetCard, card_sdiff_of_subset (hs A hA), h𝒜 hA, sdiff_subset_sdiff]
  · rw [← sdiff_union_of_subset (hs A hA), ← sdiff_union_of_subset (hs B hB)]
    exact congr($hAB ∪ s)

namespace IsIntersectingFamily

/--
If `𝒜` is a `k`-intersecting family of sets, and every set in `𝒜` has size `r`,
for `r ≥ k`, then for any `A, B ∈ 𝒜`, we have `k ≤ #(A ∩ B)`.
-/
theorem le_card_inter_of_sized {k r : ℕ} {𝒜 : Set (Finset α)}
    (sized : 𝒜.Sized r) (k_le_r : k ≤ r) (inter : (Set.Ici k).IsIntersectingOf 𝒜)
    {A B : Finset α} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) : k ≤ #(A ∩ B) := by
  rcases eq_or_ne A B with rfl | hab
  · simpa [sized hA] using k_le_r
  · exact inter hA hB hab

/-- An `r`-uniform `l`-intersecting family with `r ≤ l` has at most one element. -/
theorem card_le_one_of_le {l r : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (inter : (Set.Ici l).IsIntersectingOf (𝒜 : Set (Finset α)))
    (hrl : r ≤ l) : #𝒜 ≤ 1 := by
  refine card_le_one.2 fun A hA B hB ↦ ?_
  by_contra hAB
  have : r ≤ #(A ∩ B) := hrl.trans (inter hA hB hAB)
  refine hAB <| eq_of_subset_of_card_le (inter_eq_left.1 ?_) (by rw [h𝒜 hA, h𝒜 hB])
  exact eq_of_subset_of_card_le inter_subset_left (by rwa [h𝒜 hA])

variable [Fintype α]

/-- Upper bound for `l`-intersecting families

Let `α` be finite and `𝒜` a family of `r`-element subsets of `α`.
If `𝒜` is `l`-intersecting and `card α` is sufficiently large,
then `Nat.card 𝒜 ≤ ((card α) - l).choose (r - l)`. -/
theorem card_le_of_sized {l r : ℕ} {𝒜 : Set (Finset α)} (sized𝒜 : 𝒜.Sized r)
    (inter : (Set.Ici l).IsIntersectingOf 𝒜) (h_card_alpha_large : 2 ^ (3 * r) * r ≤ card α) :
    Nat.card 𝒜 ≤ ((card α) - l).choose (r - l) := by
  lift 𝒜 to Finset (Finset α) using 𝒜.toFinite
  rw [Nat.card_eq_card_toFinset, Finset.toFinset_coe]
  have r_le_card_α : r ≤ card α := by
    grw [← h_card_alpha_large]; exact Nat.le_mul_of_pos_left _ (by positivity)
  -- If `r ≤ l`, then `𝒜` has at most one element.
  obtain r_le_l | l_le_r := le_total r l
  · simpa [Nat.sub_eq_zero_of_le r_le_l] using card_le_one_of_le sized𝒜 inter r_le_l
  -- Else, we do downward induction on `l`, starting from `l = r`.
  induction l_le_r using Nat.decreasingInduction with
  | self => simpa using card_le_one_of_le sized𝒜 inter le_rfl
  | of_succ k k_lt_r ih =>
  have inter' {A B} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) : k ≤ #(A ∩ B) :=
    le_card_inter_of_sized sized𝒜 k_lt_r.le inter hA hB
  -- If `𝒜` is `(k + 1)`-intersecting, we conclude by induction.
  by_cases inter_succ : (Set.Ici (k + 1)).IsIntersectingOf (𝒜 : Set (Finset α))
  · exact (ih inter_succ).trans <| Nat.choose_sub_le_choose_sub k.le_succ k_lt_r r_le_card_α
  -- Else, there are `A₁ ≠ A₂ ∈ 𝒜` with `#(A₁ ∩ A₂) = k`.
  obtain ⟨A₁, hA₁, A₂, hA₂, -, hA₁₂⟩ : ∃ A₁ ∈ 𝒜, ∃ A₂ ∈ 𝒜, A₁ ≠ A₂ ∧ #(A₁ ∩ A₂) ≤ k := by
    simpa [Set.IsIntersectingOf, Set.Pairwise, Nat.succ_le_iff] using inter_succ
  replace hA₁₂ : #(A₁ ∩ A₂) = k := hA₁₂.antisymm (inter' hA₁ hA₂)
  -- If every `A ∈ 𝒜` contains `A₁ ∩ A₂`, then we conclude by removing `A₁ ∩ A₂` from every set.
  by_cases! h : ∀ A ∈ 𝒜, A₁ ∩ A₂ ⊆ A
  · simpa [hA₁₂] using card_le_choose_of_forall_subset sized𝒜 h
  -- Else, there is `A₃ ∈ 𝒜` not containing `A₁ ∩ A₂`.
  obtain ⟨A₃, hA₃, hA₁₂₃⟩ := h
  -- Let `U := A₁ ∪ A₂ ∪ A₃`. Then `#U ≤ 3r`.
  set U := A₁ ∪ A₂ ∪ A₃
  have hU₁ : A₁ ⊆ U := subset_union_left.trans subset_union_left
  have hU₂ : A₂ ⊆ U := subset_union_right.trans subset_union_left
  have hU₃ : A₃ ⊆ U := subset_union_right
  have card_U : #U ≤ 3 * r := by
    grw [card_union_le, card_union_le, sized𝒜 hA₁, sized𝒜 hA₂, sized𝒜 hA₃]; lia
  -- Every `A ∈ 𝒜` intersects `U` in at least `k + 1` elements. Indeed, if `#(A ∩ U) ≤ k`, then
  -- `A ∩ U = A ∩ Aᵢ` for `i = 1, 2, 3` since `k ≤ #(A ∩ Aᵢ)`, so that
  -- `k ≤ #(A ∩ U) ≤ #(A₁ ∩ A₂ ∩ A₃) < #(A₁ ∩ A₂) = k`.
  have succ_le_card_inter_U A (hA : A ∈ 𝒜) : k + 1 ≤ #(A ∩ U) := by
    by_contra! hAU
    have key {B} (hB : B ∈ 𝒜) (hBU : B ⊆ U) : A ∩ U ⊆ B := by
      have := eq_of_subset_of_card_le (s := A ∩ B) (t := A ∩ U) (by gcongr)
        (by have := inter' hA hB; lia)
      exact this ▸ inter_subset_right
    have h₁₂₃ : #(A₁ ∩ A₂ ∩ A₃) < #(A₁ ∩ A₂) := by
      gcongr; exact Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, mt inter_eq_left.1 hA₁₂₃⟩
    have := card_le_card <| subset_inter (subset_inter (key hA₁ hU₁) (key hA₂ hU₂)) (key hA₃ hU₃)
    have := inter' hA hA₁
    have : #(A ∩ A₁) ≤ #(A ∩ U) := by gcongr
    lia
  -- Hence every `A ∈ 𝒜` contains some `(k + 1)`-subset `T` of `U`. There are at most `2 ^ #U`
  -- such `T` and, given `T`, at most `(card α - (k + 1)).choose (r - (k + 1))` such `A`.
  calc
    #𝒜 ≤ #((U.powersetCard (k + 1)).biUnion fun T ↦ {A ∈ 𝒜 | T ⊆ A}) := by
      refine card_le_card fun A hA ↦ ?_
      obtain ⟨T, hT, card_T⟩ := exists_subset_card_eq (succ_le_card_inter_U A hA)
      simp only [mem_biUnion, mem_powersetCard, mem_filter]
      exact ⟨T, ⟨hT.trans inter_subset_right, card_T⟩, hA, hT.trans inter_subset_left⟩
    _ ≤ #(U.powersetCard (k + 1)) * (card α - (k + 1)).choose (r - (k + 1)) := by
      refine card_biUnion_le_card_mul _ _ _ fun T hT ↦ ?_
      rw [← (mem_powersetCard.1 hT).2]
      exact card_le_choose_of_forall_subset (fun A hA ↦ sized𝒜 (mem_filter.1 hA).1)
        fun A hA ↦ (mem_filter.1 hA).2
    _ ≤ 2 ^ (3 * r) * (card α - (k + 1)).choose (r - (k + 1)) := by
      grw [card_powersetCard, Nat.choose_le_two_pow, card_U]
    _ ≤ (card α - k).choose (r - k) := Nat.le_of_mul_le_mul_right ?_ (by lia : 0 < r - k)
  -- We conclude using `(card α - k) * (card α - (k + 1)).choose (r - (k + 1))
  -- = (card α - k).choose (r - k) * (r - k)` and that `card α` is large.
  have choose_eq := Nat.add_one_mul_choose_eq (card α - (k + 1)) (r - (k + 1))
  rw [show card α - (k + 1) + 1 = card α - k by lia, show r - (k + 1) + 1 = r - k by lia]
    at choose_eq
  have : 2 ^ (3 * r) * (r - k) + 2 ^ (3 * r) * k = 2 ^ (3 * r) * r := by rw [← mul_add]; congr; lia
  have : k ≤ 2 ^ (3 * r) * k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  calc
    2 ^ (3 * r) * (card α - (k + 1)).choose (r - (k + 1)) * (r - k)
      = (card α - (k + 1)).choose (r - (k + 1)) * (2 ^ (3 * r) * (r - k)) := by
        rw [mul_comm (2 ^ _), mul_assoc]
    _ ≤ (card α - (k + 1)).choose (r - (k + 1)) * (card α - k) := by gcongr; lia
    _ = (card α - k).choose (r - k) * (r - k) := by rw [mul_comm, choose_eq]

end IsIntersectingFamily
