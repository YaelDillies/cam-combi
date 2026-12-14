/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Order.Partition.Finpartition

/-!
# The Littlewood-Offord problem
-/

public section

open scoped BigOperators

namespace Finset
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒜 : Finset (Finset ι)}
  {s : Finset ι} {f : ι → E} {r : ℝ}

/-- Expected number of chains of cardinality `m` in a symmetric chain decomposition of a Boolean
lattice of dimension `n`. -/
private def chainCount : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, 1 => 1
  | 0, _ + 2 => 0
  | n + 1, m + 1 => chainCount n m + chainCount n (m + 2)

private lemma chainCount_zero_of_gt : ∀ {n m : ℕ}, n + 1 < m → chainCount n m = 0
  | 0, 0, h => by omega
  | 0, 1, h => by omega
  | 0, _ + 2, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, m + 1, h => by
    rw [chainCount, chainCount_zero_of_gt (by omega), chainCount_zero_of_gt (by omega)]

private lemma chainCount_zero_of_even : ∀ {n m : ℕ}, (n + m) % 2 = 0 → chainCount n m = 0
  | n, 0, _ => by cases n <;> rfl
  | 0, 1, h => by omega
  | 0, _ + 2, _ => rfl
  | n + 1, m + 1, h => by
    rw [chainCount, chainCount_zero_of_even (by omega), chainCount_zero_of_even (by omega)]

private lemma chainCount_eq_choose_sub (n : ℕ) :
    ∀ k, 2 * k ≤ n →
      (chainCount n (n + 1 - 2 * k) : ℤ) =
        (n.choose k : ℤ) - if k = 0 then 0 else (n.choose (k - 1) : ℤ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [chainCount]
  | succ n ih =>
    intro k hk
    have hsub : n + 1 + 1 - 2 * k = (n + 1 - 2 * k) + 1 := by omega
    rw [hsub, chainCount, Nat.cast_add]
    rcases k with _ | j
    · simp only [Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, ↓reduceIte, sub_zero]
      have hgt : chainCount n (n + 1 + 2) = 0 := chainCount_zero_of_gt (by omega)
      rw [hgt, Nat.cast_zero, add_zero]
      have h0 := ih 0 (by omega)
      simpa using h0
    · by_cases htop : 2 * (j + 1) = n + 1
      · have h2 : n + 1 - 2 * (j + 1) + 2 = n + 1 - 2 * j := by omega
        have hzero : n + 1 - 2 * (j + 1) = 0 := by omega
        rw [h2, hzero, show chainCount n 0 = 0 by cases n <;> rfl, Nat.cast_zero, zero_add]
        rw [ih j (by omega)]
        have hsymm : n.choose (j + 1) = n.choose j := by
          have := Nat.choose_symm (n := n) (k := j) (by omega)
          have heq : n - j = j + 1 := by omega
          rw [heq] at this
          exact this
        rcases j with _ | m
        · simp [Nat.choose_succ_succ, hsymm]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
          push_cast [hsymm]
          ring
      · have hle : 2 * (j + 1) ≤ n := by omega
        have h2 : n + 1 - 2 * (j + 1) + 2 = n + 1 - 2 * j := by omega
        rw [h2, ih (j + 1) hle, ih j (by omega)]
        rcases j with _ | m
        · simp [Nat.choose_succ_succ]
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
          ring

private lemma sum_choose_sub_int (n : ℕ) :
    ∀ d, ∑ k ∈ range (d + 1),
      ((n.choose k : ℤ) - if k = 0 then 0 else (n.choose (k - 1) : ℤ)) = n.choose d
  | 0 => by simp
  | d + 1 => by
    rw [sum_range_succ, sum_choose_sub_int n d]
    simp

private lemma sum_chainCount (n : ℕ) :
    ∑ m ∈ range (n + 2), chainCount n m = n.choose (n / 2) := by
  let S : Finset ℕ := (range (n / 2 + 1)).image (fun k ↦ n + 1 - 2 * k)
  have hsub : S ⊆ range (n + 2) := by
    intro m hm
    rcases mem_image.1 hm with ⟨k, hk, rfl⟩
    rw [mem_range] at hk ⊢
    omega
  have hzero : ∀ m ∈ range (n + 2), m ∉ S → chainCount n m = 0 := by
    intro m hm hnot
    rw [mem_range] at hm
    by_cases hm0 : m = 0
    · subst hm0; cases n <;> rfl
    · by_cases heven : (n + m) % 2 = 0
      · exact chainCount_zero_of_even heven
      · exfalso
        apply hnot
        exact mem_image.2 ⟨(n + 1 - m) / 2, mem_range.2 (by omega), by omega⟩
  have hsum : ∑ m ∈ range (n + 2), chainCount n m =
      ∑ k ∈ range (n / 2 + 1), chainCount n (n + 1 - 2 * k) := by
    rw [← sum_subset hsub hzero, sum_image]
    intro a ha b hb hab
    simp only [mem_coe, mem_range] at ha hb
    dsimp only at hab
    omega
  rw [hsum]
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_sum]
  rw [sum_congr rfl fun k hk ↦ chainCount_eq_choose_sub n k (by rw [mem_range] at hk; omega)]
  exact sum_choose_sub_int n (n / 2)

private lemma exists_littlewood_offord_partition_aux [DecidableEq ι] (hr : 0 < r)
    (hf : ∀ i ∈ s, r ≤ ‖f i‖) :
    ∃ P : Finpartition s.powerset,
      (∀ m, #{𝒜 ∈ P.parts | #𝒜 = m} = chainCount #s m) ∧
      ∀ 𝒜 ∈ P.parts,
        (𝒜 : Set (Finset ι)).Pairwise fun u v ↦ r ≤ dist (∑ i ∈ u, f i) (∑ i ∈ v, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨.indiscrete (a := {∅}) <| by simp, fun m ↦ ?_, by simp⟩
    rcases m with _ | _ | m
    · simp [chainCount]
    · rw [Finpartition.indiscrete_parts]
      simp [chainCount, filter_singleton]
    · simp [chainCount]
  | insert i s hi ih =>
    obtain ⟨P, hcard, hPr⟩ := ih fun j hj ↦ hf _ <| mem_insert_of_mem hj
    clear ih
    obtain ⟨g, hg, hgf⟩ :=
      exists_dual_vector ℝ (f i) (hr.trans_le <| hf _ <| mem_insert_self _ _).ne'
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hgf
    choose! t ht using fun 𝒜 (h𝒜 : 𝒜 ∈ P.parts) ↦
      Finset.exists_max_image _ (fun u ↦ g (∑ j ∈ u, f j)) (P.nonempty_of_mem_parts h𝒜)
    have hnotmem : ∀ 𝒜 ∈ P.parts, ∀ u ∈ 𝒜, i ∉ u := fun 𝒜 h𝒜 u hu hiu ↦
      hi (mem_powerset.1 (P.le h𝒜 hu) hiu)
    let pos : Finset (Finset ι) → Finset (Finset ι) := fun 𝒜 ↦ insert (insert i (t 𝒜)) 𝒜
    let neg : Finset (Finset ι) → Finset (Finset ι) := fun 𝒜 ↦ (𝒜.erase (t 𝒜)).image (insert i)
    have hpos_card : ∀ 𝒜 ∈ P.parts, #(pos 𝒜) = #𝒜 + 1 := fun 𝒜 h𝒜 ↦
      card_insert_of_notMem fun hmem ↦ hnotmem 𝒜 h𝒜 _ hmem (mem_insert_self i _)
    have hneg_card : ∀ 𝒜 ∈ P.parts, #(neg 𝒜) = #𝒜 - 1 := fun 𝒜 h𝒜 ↦ by
      rw [card_image_of_injOn, card_erase_of_mem (ht 𝒜 h𝒜).1]
      intro u hu v hv huv
      have hiu : i ∉ u := hnotmem 𝒜 h𝒜 u (mem_of_mem_erase hu)
      have hiv : i ∉ v := hnotmem 𝒜 h𝒜 v (mem_of_mem_erase hv)
      simpa [erase_insert hiu, erase_insert hiv] using congrArg (·.erase i) huv
    have hdisj_pp : ∀ 𝒜 ∈ P.parts, ∀ ℬ ∈ P.parts, 𝒜 ≠ ℬ → Disjoint (pos 𝒜) (pos ℬ) := by
      intro 𝒜 h𝒜 ℬ hℬ hne
      rw [disjoint_left]
      intro x hxA hxB
      rcases mem_insert.1 hxA with rfl | hxA'
      · rcases mem_insert.1 hxB with hEq | hxB'
        · have htEq : t 𝒜 = t ℬ := by
            simpa [erase_insert (hnotmem 𝒜 h𝒜 _ (ht 𝒜 h𝒜).1),
              erase_insert (hnotmem ℬ hℬ _ (ht ℬ hℬ).1)] using congrArg (·.erase i) hEq
          exact disjoint_left.1 (P.disjoint h𝒜 hℬ hne) (ht 𝒜 h𝒜).1 (htEq ▸ (ht ℬ hℬ).1)
        · exact hnotmem ℬ hℬ _ hxB' (mem_insert_self i _)
      · rcases mem_insert.1 hxB with hEq | hxB'
        · exact hnotmem 𝒜 h𝒜 _ hxA' (hEq ▸ mem_insert_self i _)
        · exact disjoint_left.1 (P.disjoint h𝒜 hℬ hne) hxA' hxB'
    have hdisj_pn : ∀ 𝒜 ∈ P.parts, ∀ ℬ ∈ P.parts, Disjoint (pos 𝒜) (neg ℬ) := by
      intro 𝒜 h𝒜 ℬ hℬ
      rw [disjoint_left]
      intro x hxA hxB
      rcases mem_image.1 hxB with ⟨v, hv, rfl⟩
      have hvB : v ∈ ℬ := mem_of_mem_erase hv
      rcases mem_insert.1 hxA with hEq | hxA'
      · have hvEq : v = t 𝒜 := by
          simpa [erase_insert (hnotmem ℬ hℬ v hvB),
            erase_insert (hnotmem 𝒜 h𝒜 _ (ht 𝒜 h𝒜).1)] using congrArg (·.erase i) hEq
        have hAB : 𝒜 = ℬ := by
          by_contra hne
          exact disjoint_left.1 (P.disjoint h𝒜 hℬ hne) (ht 𝒜 h𝒜).1 (hvEq ▸ hvB)
        subst hAB
        exact (mem_erase.1 hv).1 hvEq
      · exact hnotmem 𝒜 h𝒜 _ hxA' (mem_insert_self i _)
    have hdisj_nn : ∀ 𝒜 ∈ P.parts, ∀ ℬ ∈ P.parts, 𝒜 ≠ ℬ → Disjoint (neg 𝒜) (neg ℬ) := by
      intro 𝒜 h𝒜 ℬ hℬ hne
      rw [disjoint_left]
      intro x hxA hxB
      rcases mem_image.1 hxA with ⟨u, hu, rfl⟩
      rcases mem_image.1 hxB with ⟨v, hv, hEq⟩
      have huA : u ∈ 𝒜 := mem_of_mem_erase hu
      have hvB : v ∈ ℬ := mem_of_mem_erase hv
      have huv : v = u := by
        simpa [erase_insert (hnotmem ℬ hℬ v hvB),
          erase_insert (hnotmem 𝒜 h𝒜 u huA)] using congrArg (·.erase i) hEq
      exact disjoint_left.1 (P.disjoint h𝒜 hℬ hne) huA (huv ▸ hvB)
    let Pgt : Finset (Finset (Finset ι)) := P.parts.filter (1 < #·)
    let parts' : Finset (Finset (Finset ι)) := P.parts.image pos ∪ Pgt.image neg
    have hpos_ne : ∀ 𝒜 ∈ P.parts, (pos 𝒜).Nonempty := fun 𝒜 _ ↦ insert_nonempty _ _
    have hneg_ne : ∀ 𝒜 ∈ Pgt, (neg 𝒜).Nonempty := by
      intro 𝒜 h𝒜
      have h𝒜P : 𝒜 ∈ P.parts := (mem_filter.1 h𝒜).1
      have hgt : 1 < #𝒜 := (mem_filter.1 h𝒜).2
      rw [← card_pos, hneg_card 𝒜 h𝒜P]
      omega
    have hdisj_imgs : Disjoint (P.parts.image pos) (Pgt.image neg) := by
      rw [disjoint_left]
      intro x hx1 hx2
      rcases mem_image.1 hx1 with ⟨𝒜, h𝒜, rfl⟩
      rcases mem_image.1 hx2 with ⟨ℬ, hℬ, hEq⟩
      have hℬP : ℬ ∈ P.parts := (mem_filter.1 hℬ).1
      obtain ⟨u, hu⟩ := hpos_ne 𝒜 h𝒜
      exact disjoint_left.1 (hdisj_pn 𝒜 h𝒜 ℬ hℬP) hu (hEq ▸ hu)
    have hpos_inj : (P.parts : Set (Finset (Finset ι))).InjOn pos := by
      intro 𝒜 h𝒜 ℬ hℬ hEq
      by_contra hne
      obtain ⟨u, hu⟩ := hpos_ne 𝒜 h𝒜
      exact disjoint_left.1 (hdisj_pp 𝒜 h𝒜 ℬ hℬ hne) hu (hEq ▸ hu)
    have hneg_inj : (Pgt : Set (Finset (Finset ι))).InjOn neg := by
      intro 𝒜 h𝒜 ℬ hℬ hEq
      by_contra hne
      obtain ⟨u, hu⟩ := hneg_ne 𝒜 h𝒜
      exact disjoint_left.1 (hdisj_nn 𝒜 (mem_filter.1 h𝒜).1 ℬ (mem_filter.1 hℬ).1 hne) hu
        (hEq ▸ hu)
    let P' : Finpartition (insert i s).powerset :=
      { parts := parts'
        supIndep := by
          rw [supIndep_iff_pairwiseDisjoint]
          intro X hX Y hY hXY
          rcases mem_union.1 hX with hX1 | hX2 <;> rcases mem_union.1 hY with hY1 | hY2
          · rcases mem_image.1 hX1 with ⟨𝒜, h𝒜, rfl⟩
            rcases mem_image.1 hY1 with ⟨ℬ, hℬ, rfl⟩
            exact hdisj_pp 𝒜 h𝒜 ℬ hℬ fun h ↦ hXY (congrArg pos h)
          · rcases mem_image.1 hX1 with ⟨𝒜, h𝒜, rfl⟩
            rcases mem_image.1 hY2 with ⟨ℬ, hℬ, rfl⟩
            exact hdisj_pn 𝒜 h𝒜 ℬ (mem_filter.1 hℬ).1
          · rcases mem_image.1 hX2 with ⟨𝒜, h𝒜, rfl⟩
            rcases mem_image.1 hY1 with ⟨ℬ, hℬ, rfl⟩
            exact (hdisj_pn ℬ hℬ 𝒜 (mem_filter.1 h𝒜).1).symm
          · rcases mem_image.1 hX2 with ⟨𝒜, h𝒜, rfl⟩
            rcases mem_image.1 hY2 with ⟨ℬ, hℬ, rfl⟩
            exact hdisj_nn 𝒜 (mem_filter.1 h𝒜).1 ℬ (mem_filter.1 hℬ).1
              fun h ↦ hXY (congrArg neg h)
        sup_parts := by
          ext x
          simp only [id_eq, mem_sup, mem_powerset]
          constructor
          · rintro ⟨X, hX, hxX⟩
            rcases mem_union.1 hX with hX1 | hX2
            · rcases mem_image.1 hX1 with ⟨𝒜, h𝒜, rfl⟩
              rcases mem_insert.1 hxX with rfl | hxA
              · exact insert_subset_insert i (mem_powerset.1 (P.le h𝒜 (ht 𝒜 h𝒜).1))
              · exact (mem_powerset.1 (P.le h𝒜 hxA)).trans (subset_insert i s)
            · rcases mem_image.1 hX2 with ⟨𝒜, h𝒜, rfl⟩
              rcases mem_image.1 hxX with ⟨u, hu, rfl⟩
              exact insert_subset_insert i
                (mem_powerset.1 (P.le (mem_filter.1 h𝒜).1 (mem_of_mem_erase hu)))
          · intro hx
            by_cases hix : i ∈ x
            · have hsub : x.erase i ⊆ s := by
                intro j hj
                rcases mem_insert.1 (hx (mem_of_mem_erase hj)) with hji | hjs
                · exact absurd (hji ▸ hj) (notMem_erase i x)
                · exact hjs
              obtain ⟨𝒜, h𝒜, huA⟩ := P.exists_mem (mem_powerset.2 hsub)
              by_cases hEq : x.erase i = t 𝒜
              · refine ⟨pos 𝒜, mem_union_left _ (mem_image_of_mem pos h𝒜), ?_⟩
                dsimp only [pos]
                rw [← hEq, insert_erase hix]
                exact mem_insert_self _ _
              · have hgt : 1 < #𝒜 :=
                  one_lt_card.2 ⟨x.erase i, huA, t 𝒜, (ht 𝒜 h𝒜).1, hEq⟩
                refine ⟨neg 𝒜, mem_union_right _
                  (mem_image_of_mem neg (mem_filter.2 ⟨h𝒜, hgt⟩)), ?_⟩
                exact mem_image.2 ⟨x.erase i, mem_erase.2 ⟨hEq, huA⟩, insert_erase hix⟩
            · have hsub : x ⊆ s := fun j hj ↦ by
                rcases mem_insert.1 (hx hj) with rfl | hjs
                · exact absurd hj hix
                · exact hjs
              obtain ⟨𝒜, h𝒜, hxA⟩ := P.exists_mem (mem_powerset.2 hsub)
              exact ⟨pos 𝒜, mem_union_left _ (mem_image_of_mem pos h𝒜), mem_insert_of_mem hxA⟩
        bot_notMem := by
          intro hbot
          rcases mem_union.1 hbot with h1 | h2
          · rcases mem_image.1 h1 with ⟨𝒜, h𝒜, hEq⟩
            exact (hpos_ne 𝒜 h𝒜).ne_empty hEq
          · rcases mem_image.1 h2 with ⟨𝒜, h𝒜, hEq⟩
            exact (hneg_ne 𝒜 h𝒜).ne_empty hEq }
    refine ⟨P', fun m ↦ ?_, fun X hX ↦ ?_⟩
    · rw [card_insert_of_notMem hi]
      rcases m with _ | m
      · rw [chainCount, card_eq_zero, filter_eq_empty_iff]
        intro X hX hcard0
        exact P'.bot_notMem (by rwa [bot_eq_empty, ← card_eq_zero.1 hcard0])
      · rw [chainCount]
        have hfilt : P'.parts.filter (fun X ↦ #X = m + 1) =
            (P.parts.image pos).filter (fun X ↦ #X = m + 1) ∪
              (Pgt.image neg).filter (fun X ↦ #X = m + 1) := by
          simp [P', parts', filter_union]
        rw [hfilt, card_union_of_disjoint (hdisj_imgs.mono (filter_subset _ _) (filter_subset _ _))]
        have h1 : #((P.parts.image pos).filter (fun X ↦ #X = m + 1)) =
            #{𝒜 ∈ P.parts | #𝒜 = m} := by
          have : (P.parts.image pos).filter (fun X ↦ #X = m + 1) =
              (P.parts.filter (fun 𝒜 ↦ #𝒜 = m)).image pos := by
            ext X
            simp only [mem_filter, mem_image]
            constructor
            · rintro ⟨⟨𝒜, h𝒜, rfl⟩, hX⟩
              exact ⟨𝒜, ⟨h𝒜, by have := hpos_card 𝒜 h𝒜; omega⟩, rfl⟩
            · rintro ⟨𝒜, ⟨h𝒜, hA⟩, rfl⟩
              exact ⟨⟨𝒜, h𝒜, rfl⟩, by have := hpos_card 𝒜 h𝒜; omega⟩
          rw [this, card_image_of_injOn (hpos_inj.mono (by intro 𝒜 h𝒜; exact (mem_filter.1 h𝒜).1))]
        have h2 : #((Pgt.image neg).filter (fun X ↦ #X = m + 1)) =
            #{𝒜 ∈ P.parts | #𝒜 = m + 2} := by
          have : (Pgt.image neg).filter (fun X ↦ #X = m + 1) =
              (P.parts.filter (fun 𝒜 ↦ #𝒜 = m + 2)).image neg := by
            ext X
            simp only [mem_filter, mem_image, Pgt]
            constructor
            · rintro ⟨⟨𝒜, ⟨h𝒜, hgt⟩, rfl⟩, hX⟩
              exact ⟨𝒜, ⟨h𝒜, by have := hneg_card 𝒜 h𝒜; omega⟩, rfl⟩
            · rintro ⟨𝒜, ⟨h𝒜, hA⟩, rfl⟩
              exact ⟨⟨𝒜, ⟨h𝒜, by omega⟩, rfl⟩, by have := hneg_card 𝒜 h𝒜; omega⟩
          rw [this, card_image_of_injOn (hneg_inj.mono (by
            intro 𝒜 h𝒜
            rcases mem_filter.1 h𝒜 with ⟨h𝒜P, hA⟩
            exact mem_filter.2 ⟨h𝒜P, by omega⟩))]
        rw [h1, h2, hcard m, hcard (m + 2)]
    · rcases mem_union.1 hX with hX1 | hX2
      · rcases mem_image.1 hX1 with ⟨𝒜, h𝒜, rfl⟩
        have hsep : ∀ u ∈ 𝒜, r ≤ dist (∑ j ∈ insert i (t 𝒜), f j) (∑ j ∈ u, f j) := by
          intro u hu
          have hti : i ∉ t 𝒜 := hnotmem 𝒜 h𝒜 _ (ht 𝒜 h𝒜).1
          have hmax : g (∑ j ∈ u, f j) ≤ g (∑ j ∈ t 𝒜, f j) := (ht 𝒜 h𝒜).2 u hu
          have hfi : r ≤ ‖f i‖ := hf i (mem_insert_self i s)
          have hdiff : g (∑ j ∈ insert i (t 𝒜), f j - ∑ j ∈ u, f j) =
              ‖f i‖ + (g (∑ j ∈ t 𝒜, f j) - g (∑ j ∈ u, f j)) := by
            rw [sum_insert hti, map_sub, map_add, hgf]
            ring
          calc r ≤ ‖f i‖ + (g (∑ j ∈ t 𝒜, f j) - g (∑ j ∈ u, f j)) := by linarith
            _ = g (∑ j ∈ insert i (t 𝒜), f j - ∑ j ∈ u, f j) := hdiff.symm
            _ ≤ ‖g (∑ j ∈ insert i (t 𝒜), f j - ∑ j ∈ u, f j)‖ := le_abs_self _
            _ ≤ ‖g‖ * ‖∑ j ∈ insert i (t 𝒜), f j - ∑ j ∈ u, f j‖ := g.le_opNorm _
            _ = dist (∑ j ∈ insert i (t 𝒜), f j) (∑ j ∈ u, f j) := by
              rw [hg, one_mul, dist_eq_norm]
        intro u hu v hv huv
        simp only [mem_coe, pos, mem_insert] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact absurd rfl huv
        · exact hsep v hv
        · rw [dist_comm]
          exact hsep u hu
        · exact hPr 𝒜 h𝒜 hu hv huv
      · rcases mem_image.1 hX2 with ⟨𝒜, h𝒜, rfl⟩
        have h𝒜P : 𝒜 ∈ P.parts := (mem_filter.1 h𝒜).1
        intro u hu v hv huv
        simp only [mem_coe, mem_image, neg] at hu hv
        rcases hu with ⟨u', hu', rfl⟩
        rcases hv with ⟨v', hv', rfl⟩
        have hu'A : u' ∈ 𝒜 := mem_of_mem_erase hu'
        have hv'A : v' ∈ 𝒜 := mem_of_mem_erase hv'
        have hne' : u' ≠ v' := fun h ↦ huv (congrArg (insert i) h)
        rw [sum_insert (hnotmem 𝒜 h𝒜P u' hu'A), sum_insert (hnotmem 𝒜 h𝒜P v' hv'A),
          dist_add_left]
        exact hPr 𝒜 h𝒜P hu'A hv'A hne'

set_option backward.isDefEq.respectTransparency false in
lemma exists_littlewood_offord_partition [DecidableEq ι] (hr : 0 < r) (hf : ∀ i ∈ s, r ≤ ‖f i‖) :
    ∃ P : Finpartition s.powerset,
      #P.parts = (#s).choose (#s / 2) ∧ (∀ 𝒜 ∈ P.parts, ∀ t ∈ 𝒜, t ⊆ s) ∧ ∀ 𝒜 ∈ P.parts,
        (𝒜 : Set (Finset ι)).Pairwise fun u v ↦ r ≤ dist (∑ i ∈ u, f i) (∑ i ∈ v, f i) := by
  classical
  obtain ⟨P, hcard, hPr⟩ := exists_littlewood_offord_partition_aux hr hf
  refine ⟨P, ?_, fun 𝒜 h𝒜 t ht ↦ mem_powerset.1 (P.le h𝒜 ht), hPr⟩
  have hmaps : ∀ 𝒜 ∈ P.parts, #𝒜 ∈ range (#s + 2) := by
    intro 𝒜 h𝒜
    rw [mem_range]
    by_contra hlt
    have hpos : 0 < #{ℬ ∈ P.parts | #ℬ = #𝒜} :=
      card_pos.2 ⟨𝒜, mem_filter.2 ⟨h𝒜, rfl⟩⟩
    rw [hcard #𝒜, chainCount_zero_of_gt (by omega)] at hpos
    exact lt_irrefl 0 hpos
  rw [card_eq_sum_card_fiberwise hmaps]
  simpa only [hcard] using sum_chainCount #s

/-- **Kleitman's lemma** -/
lemma card_le_of_forall_dist_sum_le (hr : 0 < r) (h𝒜 : ∀ t ∈ 𝒜, t ⊆ s) (hf : ∀ i ∈ s, r ≤ ‖f i‖)
    (h𝒜r : ∀ u, u ∈ 𝒜 → ∀ v, v ∈ 𝒜 → dist (∑ i ∈ u, f i) (∑ i ∈ v, f i) < r) :
    #𝒜 ≤ (#s).choose (#s / 2) := by
  classical
  obtain ⟨P, hP, _hs, hr⟩ := exists_littlewood_offord_partition hr hf
  rw [← hP]
  refine card_le_card_of_forall_subsingleton (· ∈ ·) (fun t ht ↦ ?_) fun ℬ hℬ t ht u hu ↦
    (hr _ hℬ).eq ht.2 hu.2 (h𝒜r _ ht.1 _ hu.1).not_ge
  simpa only [exists_prop] using P.exists_mem (mem_powerset.2 <| h𝒜 _ ht)

end Finset
