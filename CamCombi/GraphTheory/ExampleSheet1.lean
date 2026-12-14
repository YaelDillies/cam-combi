/-
Copyright (c) 2022 Yaël Dillies, Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Kexing Ying
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Graph Theory, example sheet 1

Here are the statements (and hopefully soon proofs!) of the questions from the first example sheet
of the Cambridge Part II course Graph Theory.

If you solve a question in Lean, feel free to open a Pull Request on Github!
-/

public section

open Fintype (card)
open Function SimpleGraph
open scoped Cardinal SetRel

namespace GraphTheory
namespace ES1
variable {ι α β γ : Type*}

/-!
### Question 1

Show that a graph $$G$$ which contains an odd circuit, contains an odd cycle.
-/


lemma q1 (G : SimpleGraph α) (a : α) (w : G.Walk a a) (hw : Odd w.length) :
    ∃ (b : _) (p : G.Path b b), Odd (p : G.Walk b b).length :=
  sorry

/-!
### Question 2

Show there are infinitely many planar graphs for which $$e(G) = 3(|G| − 2)$$. Can you give a nice
description of all graphs that satisfy this equality?
-/

-- Planarity is hard

/-!
### Question 3

Show that every graph $$G$$, with $$|G| > 2$$, has two vertices of the same degree.
-/

lemma q3 [Fintype α] [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ a b, a ≠ b ∧ G.degree a = G.degree b := by
  suffices ¬Injective (fun v ↦ G.degree v) by
    obtain ⟨a, b, hab, hne⟩ :=
      (Function.not_injective_iff (f := fun v ↦ G.degree v)).mp this
    exact ⟨a, b, hne, hab⟩
  intro hdegree
  let degreeFin : α → Fin (card α) := fun v ↦ ⟨G.degree v, G.degree_lt_card_verts v⟩
  have hdegreeFin : Injective degreeFin := fun _ _ h ↦ hdegree <| congrArg Fin.val h
  have hdegreeFin_bijective : Bijective degreeFin :=
    (Fintype.bijective_iff_injective_and_card degreeFin).2 ⟨hdegreeFin, by simp⟩
  obtain ⟨a, ha⟩ := hdegreeFin_bijective.surjective ⟨0, Fintype.card_pos⟩
  obtain ⟨b, hb⟩ := hdegreeFin_bijective.surjective
    ⟨card α - 1, Nat.sub_lt Fintype.card_pos (by simp)⟩
  have ha_isolated : G.IsIsolated a := (G.degree_eq_zero a).mp <| congrArg Fin.val ha
  have hb_universal : G.IsUniversal b :=
    (G.degree_eq_card_sub_one b).mp <| congrArg Fin.val hb
  exact hb_universal.not_isIsolated a ha_isolated

/-!
### Question 4

Show that in every connected graph with $$|G| ≥ 2$$ there exists a vertex $$v$$ so that $$G − v$$ is
connected.
-/

-- This looks a bit painful as a translation. Probably better stated using connectivity on a set.
lemma q4 [Finite α] [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected) :
    ∃ a, ((⊤ : G.Subgraph).deleteVerts {a}).coe.Connected := by
  cases nonempty_fintype α
  sorry

/-!
### Question 5

Show that if $$G$$ is acyclic and $$|G| ≥ 1$$, then $$e(G) ≤ n − 1$$.
-/

-- Note: The statement is true without `nonempty α` due to nat subtraction.
lemma q5 [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ card α - 1 := by
  cases isEmpty_or_nonempty α
  · simp [Subsingleton.elim G ⊥]
  · classical
    obtain ⟨T, hGT, -, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hG
    have h1 := Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hGT)
    have h2 := hT.card_edgeFinset
    lia

/-!
### Question 6

The degree sequence of a graph $$G = ({x_1, . . . , x_n}, E)$$ is the sequence
$$d(x_1), . . . , d(x_n)$$.
For $$n ≥ 2$$, let $$1 ≤ d_1 ≤ d_2 ≤ \dots ≤ d_n$$ be integers. Show that $$(d_i)_{i = 1}^n$$ is a
degree sequence of a tree if and only if $$\sum_{i=1}^n d_i = 2n − 2$$.
-/

/-- The finset of degrees of a finite graph. -/
def degreeSequence [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun a ↦ G.degree a

lemma q6 [Fintype α] (s : Multiset ℕ) (hs : Multiset.card s = card α) (h₀ : 0 ∉ s) :
    s.sum = 2 * card α - 2 ↔
      ∃ (G : SimpleGraph α) (_ : DecidableRel G.Adj), degreeSequence G = s :=
  sorry

/-!
### Question 7

Let $$T_1, \dots, T_k$$ be subtrees of a tree $$T$$. Show that if $$V(T_i) ∩ V(T_j) ≠ ∅$$ for all
$$i, j ∈ [k]$$ then $$V(T_1) ∩ \dots ∩ V(T_k) ≠ ∅$$.
-/

lemma q7 (G : SimpleGraph α) (hG : G.IsAcyclic) (s : Finset ι) (f : ι → G.Subgraph)
    (hf : ∀ i ∈ s, (f i).coe.IsAcyclic) (h : ∀ i ∈ s, ∀ j ∈ s, f i ⊓ f j ≠ ⊥) :
    s.inf f ≠ ⊥ :=
  sorry

/-!
### Question 8

The average degree of a graph $$G = (V, E)$$ is $$n^{-1} \sum_{x ∈ V} d(x)$$. Show that if the
average degree of $$G$$ is $$d$$ then $$G$$ contains a subgraph with minimum degree $≥ d/2$$.
-/

/-- The average degree of a simple graph is the average of its degrees. -/
def averageDegree [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  ∑ a, G.degree a / card α

lemma q8 [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ (H : Subgraph G) (_ : DecidableRel H.Adj), ∀ a, averageDegree G / 2 ≤ H.degree a :=
  sorry

/-!
### Question 9

Say that a graph $$G = (V, E)$$ can be decomposed into cycles if $$E$$ can be partitioned
$$E = E_1 ∪ \dots ∪ E_k$$, where each $$E_i$$ is the edge set of a cycle. Show that $$G$$ can be
decomposed into cycles if and only if all degrees of $$G$$ are even.
-/

-- This looks painful as a translation. It will likely get better once we have Kyle's eulerian paths
lemma q9 [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    (∃ 𝒜 : Finset (Σ a, G.Path a a),
        (∀ p q : Σ a, G.Path a a,
            (p.2 : G.Walk p.1 p.1).edges.Disjoint (q.2 : G.Walk q.1 q.1).edges) ∧
          ∀ e, ∃ p : Σ a, G.Path a a, p ∈ 𝒜 ∧ e ∈ (p.2 : G.Walk p.1 p.1).edges) ↔
      ∀ a, Even (G.degree a) :=
  sorry

/-!
### Question 10

The clique number of a graph $$G$$ is the largest $$t$$ so that $$G$$ contains a complete graph on
$$t$$ vertices.
Show that the possible clique numbers for a regular graph on $$n$$ vertices are
$$1, 2, \dots, n/2$$ and $$n$$.
-/

lemma q10 [Fintype α] (n : ℕ) :
    (∃ (G : SimpleGraph α) (_ : DecidableRel G.Adj) (k : _),
        G.IsRegularOfDegree k ∧ cliqueNum G = n) ↔
      n ≤ card α / 2 ∨ n = card α :=
  sorry

/-!
### Question 11

Show that the Petersen graph is non-planar.
-/


/-!
### Question 12

Let $$G = (V, E)$$ be a graph. Show that there is a partition $$V = A ∪ B$$ so all the vertices in
the graphs $$G[A]$$ and $$G[B]$$ are of even degree.
-/

-- Note: This is a bit more general than the statement, because we allow partitioning any set of
-- vertices
lemma q12 [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] (s : Finset α) :
    ∃ u v, Disjoint u v ∧ u ∪ v = s ∧
      (∀ a ∈ u, Even #{b ∈ u | G.Adj a b}) ∧ ∀ a ∈ v, Even #{b ∈ v | G.Adj a b} := by
  have heven_of_card : ∀ t : Finset α, Even t.card → Even #t := by
    rintro t ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [Cardinal.mk_coe_finset]
    exact_mod_cast hm
  suffices ∀ n (G : SimpleGraph α) [DecidableRel G.Adj] (s : Finset α), s.card = n →
      ∃ u v, Disjoint u v ∧ u ∪ v = s ∧
        (∀ a ∈ u, Even ({b ∈ u | G.Adj a b}).card) ∧
        ∀ a ∈ v, Even ({b ∈ v | G.Adj a b}).card by
    obtain ⟨u, v, hdisj, hunion, hu, hv⟩ := this s.card G s rfl
    exact ⟨u, v, hdisj, hunion, fun a ha ↦ heven_of_card _ (hu a ha),
      fun a ha ↦ heven_of_card _ (hv a ha)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ s hs
    by_cases heven : ∀ a ∈ s, Even ({b ∈ s | G.Adj a b}).card
    · exact ⟨s, ∅, Finset.disjoint_empty_right s, Finset.union_empty s, heven, by simp⟩
    push Not at heven
    obtain ⟨x, hx, hodd⟩ := heven
    let N : Finset α := {b ∈ s | G.Adj x b}
    have hN_sub : N ⊆ s := Finset.filter_subset _ _
    have hx_not_N : x ∉ N := by simp [N]
    let s' : Finset α := s.erase x
    have hs'_card : s'.card < n := by
      rw [← hs]
      exact Finset.card_erase_lt_of_mem hx
    have hN_sub' : N ⊆ s' := Finset.subset_erase.mpr ⟨hN_sub, hx_not_N⟩
    let G' : SimpleGraph α :=
      { Adj a b := a ≠ b ∧ if a ∈ N ∧ b ∈ N then ¬G.Adj a b else G.Adj a b
        symm := ⟨fun a b hab ↦ by
          refine ⟨hab.1.symm, ?_⟩
          by_cases h : a ∈ N ∧ b ∈ N
          · have h' : b ∈ N ∧ a ∈ N := ⟨h.2, h.1⟩
            simp only [h] at hab
            simp only [h']
            exact fun hba ↦ hab.2 hba.symm
          · have h' : ¬(b ∈ N ∧ a ∈ N) := fun ⟨hb, ha⟩ ↦ h ⟨ha, hb⟩
            simp only [h, ↓reduceIte] at hab
            simp only [h', ↓reduceIte]
            exact hab.2.symm⟩
        loopless := ⟨fun a h ↦ h.1 rfl⟩ }
    let _ : DecidableRel G'.Adj := fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ _))
    obtain ⟨u', v', hdisj', hunion', hu', hv'⟩ := ih s'.card hs'_card G' s' rfl
    have hN_split : N.card = (u' ∩ N).card + (v' ∩ N).card := by
      rw [← Finset.card_union_of_disjoint
        (hdisj'.mono Finset.inter_subset_left Finset.inter_subset_left)]
      congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro ha
        have ha' : a ∈ u' ∪ v' := hunion'.symm ▸ hN_sub' ha
        rcases Finset.mem_union.mp ha' with hau | hav
        · exact Or.inl ⟨hau, ha⟩
        · exact Or.inr ⟨hav, ha⟩
      · rintro (⟨_, ha⟩ | ⟨_, ha⟩) <;> exact ha
    have hdeg_rel : ∀ (w : Finset α) (a : α), a ∈ w →
        (a ∉ N → ({b ∈ w | G.Adj a b}).card = ({b ∈ w | G'.Adj a b}).card) ∧
        (a ∈ N → ({b ∈ w | G.Adj a b}).card + ({b ∈ w | G'.Adj a b}).card =
          2 * ({b ∈ w \ N | G.Adj a b}).card + ((w ∩ N).card - 1)) := by
      intro w a haw
      constructor
      · intro haN
        congr 1
        ext b
        simp only [Finset.mem_filter, G', haN, false_and, ↓reduceIte]
        exact ⟨fun ⟨hb, hab⟩ ↦ ⟨hb, G.ne_of_adj hab, hab⟩, fun ⟨hb, _, hab⟩ ↦ ⟨hb, hab⟩⟩
      · intro haN
        have hpart : ∀ (p : α → Prop) [DecidablePred p],
            (∀ b, p b → b ≠ a) →
            ({b ∈ w | p b}).card = ({b ∈ w \ N | p b}).card +
              ({b ∈ (w ∩ N).erase a | p b}).card := by
          intro p _ hne
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext b
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase,
              Finset.mem_inter]
            constructor
            · intro ⟨hbw, hpb⟩
              by_cases hbN : b ∈ N
              · exact Or.inr ⟨⟨hne b hpb, hbw, hbN⟩, hpb⟩
              · exact Or.inl ⟨⟨hbw, hbN⟩, hpb⟩
            · rintro (⟨⟨hbw, _⟩, hpb⟩ | ⟨⟨_, hbw, _⟩, hpb⟩)
              · exact ⟨hbw, hpb⟩
              · exact ⟨hbw, hpb⟩
          · rw [Finset.disjoint_left]
            intro b hb₁ hb₂
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter]
              at hb₁ hb₂
            exact hb₁.1.2 hb₂.1.2.2
        have hG := hpart (G.Adj a) (fun b hab ↦ (G.ne_of_adj hab).symm)
        have hG' := hpart (G'.Adj a) (fun b hab ↦ hab.1.symm)
        have hsdiff : {b ∈ w \ N | G'.Adj a b} = {b ∈ w \ N | G.Adj a b} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_sdiff, G']
          constructor
          · rintro ⟨⟨hbw, hbN⟩, _, hab⟩
            simp only [hbN, and_false, ↓reduceIte] at hab
            exact ⟨⟨hbw, hbN⟩, hab⟩
          · rintro ⟨⟨hbw, hbN⟩, hab⟩
            refine ⟨⟨hbw, hbN⟩, G.ne_of_adj hab, ?_⟩
            simp only [hbN, and_false, ↓reduceIte]
            exact hab
        have hinter : {b ∈ (w ∩ N).erase a | G'.Adj a b} =
            {b ∈ (w ∩ N).erase a | ¬G.Adj a b} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, G']
          constructor
          · rintro ⟨⟨hba, hbw, hbN⟩, _, hab⟩
            simp only [haN, hbN, and_self, ↓reduceIte] at hab
            exact ⟨⟨hba, hbw, hbN⟩, hab⟩
          · rintro ⟨⟨hba, hbw, hbN⟩, hab⟩
            refine ⟨⟨hba, hbw, hbN⟩, hba.symm, ?_⟩
            simp only [haN, hbN, and_self, ↓reduceIte]
            exact hab
        rw [hG, hG', hsdiff, hinter]
        have hsum : ({b ∈ (w ∩ N).erase a | G.Adj a b}).card +
            ({b ∈ (w ∩ N).erase a | ¬G.Adj a b}).card = ((w ∩ N).erase a).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext b
            simp only [Finset.mem_union, Finset.mem_filter]
            tauto
          · rw [Finset.disjoint_left]
            intro b hb₁ hb₂
            exact (Finset.mem_filter.mp hb₂).2 (Finset.mem_filter.mp hb₁).2
        have herase : ((w ∩ N).erase a).card = (w ∩ N).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨haw, haN⟩)
        omega
    have hstep : ∀ (w₁ w₂ : Finset α),
        Disjoint w₁ w₂ → w₁ ∪ w₂ = s' →
        (∀ a ∈ w₁, Even ({b ∈ w₁ | G'.Adj a b}).card) →
        (∀ a ∈ w₂, Even ({b ∈ w₂ | G'.Adj a b}).card) →
        Even (w₁ ∩ N).card → Odd (w₂ ∩ N).card →
        ∃ u v, Disjoint u v ∧ u ∪ v = s ∧
          (∀ a ∈ u, Even ({b ∈ u | G.Adj a b}).card) ∧
          ∀ a ∈ v, Even ({b ∈ v | G.Adj a b}).card := by
      intro w₁ w₂ hdw hwu hw₁ hw₂ hw₁N hw₂N
      have hx_not_s' : x ∉ s' := Finset.notMem_erase x s
      have hx_not_w₁ : x ∉ w₁ := fun h ↦ hx_not_s' (hwu ▸ Finset.mem_union_left w₂ h)
      have hx_not_w₂ : x ∉ w₂ := fun h ↦ hx_not_s' (hwu ▸ Finset.mem_union_right w₁ h)
      have hw₁_sub : w₁ ⊆ s :=
        (Finset.subset_union_left.trans hwu.subset).trans (Finset.erase_subset x s)
      refine ⟨insert x w₁, w₂, Finset.disjoint_insert_left.mpr ⟨hx_not_w₂, hdw⟩, ?_, ?_, ?_⟩
      · rw [Finset.insert_union, hwu, Finset.insert_erase hx]
      · intro a ha
        rcases Finset.mem_insert.mp ha with hax | haw₁
        · rw [hax]
          have heq : {b ∈ insert x w₁ | G.Adj x b} = w₁ ∩ N := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_inter, N]
            constructor
            · rintro ⟨hbx | hbw₁, hxb⟩
              · rw [hbx] at hxb
                exact absurd hxb (G.loopless.irrefl x)
              · exact ⟨hbw₁, hw₁_sub hbw₁, hxb⟩
            · rintro ⟨hbw₁, _, hxb⟩
              exact ⟨Or.inr hbw₁, hxb⟩
          rw [heq]
          exact hw₁N
        · by_cases haN : a ∈ N
          · have hax : G.Adj a x := (Finset.mem_filter.mp haN).2.symm
            have heq : {b ∈ insert x w₁ | G.Adj a b} = insert x {b ∈ w₁ | G.Adj a b} := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hbw₁, hab⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hbw₁, hab⟩
              · rintro (rfl | ⟨hbw₁, hab⟩)
                · exact ⟨Or.inl rfl, hax⟩
                · exact ⟨Or.inr hbw₁, hab⟩
            have hx_not_f : x ∉ {b ∈ w₁ | G.Adj a b} := fun h ↦
              hx_not_w₁ (Finset.mem_filter.mp h).1
            rw [heq, Finset.card_insert_of_notMem hx_not_f]
            have hrel := (hdeg_rel w₁ a haw₁).2 haN
            have hpos : 1 ≤ (w₁ ∩ N).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haw₁, haN⟩⟩
            obtain ⟨k₁, hk₁⟩ := hw₁ a haw₁
            obtain ⟨k₂, hk₂⟩ := hw₁N
            refine ⟨({b ∈ w₁ \ N | G.Adj a b}).card + k₂ - k₁, ?_⟩
            omega
          · have hnax : ¬G.Adj a x := fun h ↦
              haN (Finset.mem_filter.mpr ⟨hw₁_sub haw₁, h.symm⟩)
            have heq : {b ∈ insert x w₁ | G.Adj a b} = {b ∈ w₁ | G.Adj a b} := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hbw₁, hab⟩
                · exact absurd hab hnax
                · exact ⟨hbw₁, hab⟩
              · rintro ⟨hbw₁, hab⟩
                exact ⟨Or.inr hbw₁, hab⟩
            rw [heq, (hdeg_rel w₁ a haw₁).1 haN]
            exact hw₁ a haw₁
      · intro a haw₂
        by_cases haN : a ∈ N
        · have hrel := (hdeg_rel w₂ a haw₂).2 haN
          obtain ⟨k₁, hk₁⟩ := hw₂ a haw₂
          obtain ⟨k₂, hk₂⟩ := hw₂N
          refine ⟨({b ∈ w₂ \ N | G.Adj a b}).card + k₂ - k₁, ?_⟩
          omega
        · rw [(hdeg_rel w₂ a haw₂).1 haN]
          exact hw₂ a haw₂
    rcases Nat.even_or_odd (u' ∩ N).card with huN | huN
    · have hvN : Odd (v' ∩ N).card := by
        rw [hN_split] at hodd
        obtain ⟨k₁, hk₁⟩ := huN
        obtain ⟨k₂, hk₂⟩ := hodd
        exact ⟨k₂ - k₁, by omega⟩
      exact hstep u' v' hdisj' hunion' hu' hv' huN hvN
    · have hvN : Even (v' ∩ N).card := by
        rw [hN_split] at hodd
        obtain ⟨k₁, hk₁⟩ := huN
        obtain ⟨k₂, hk₂⟩ := hodd
        exact ⟨k₂ - k₁, by omega⟩
      exact hstep v' u' hdisj'.symm (Finset.union_comm u' v' ▸ hunion') hv' hu' hvN huN

/-!
### Question 13

A $$m × n$$ Latin rectangle is a $$m × n$$ matrix, with each entry from $${1, . . . , n}$$, such
that no two entries in the same row or column are the same. Prove that every $$m × n$$ Latin
rectangle may be extended to a $$n × n$$ Latin square.
-/

/-- A Latin rectangle is a binary function whose transversals are all injective. -/
def IsLatin (f : α → β → γ) : Prop :=
  (∀ a, Injective (f a)) ∧ ∀ b, Injective fun a ↦ f a b

lemma q13 [Finite α] (g : β ↪ α) (f : β → α → α) (hf : IsLatin f) :
    ∃ f', f' ∘ g = f ∧ IsLatin f :=
  sorry

/-!
### Question 14

Let $$G = (X ∪ Y, E)$$ be a countably infinite bipartite graph with the property that
$$|N(A)| ≥ |A|$$ for all $$A ⊆ X$$. Give an example to show that $$G$$ need not contain a matching
from $$X$$ to $$Y$$ . On the other hand, show that if all of the degrees of $$G$$ are finite then
$$G$$ does contain a matching from $$X$$ to $$Y$$. Does this remain true if $$G$$ is uncountable and
all degrees of $$X$$ are finite (while degrees in $$Y$$ have no restriction)?
-/

-- This translation looks slightly painful because of the `cardinal`.
lemma q14_part1 :
    ∃ r : SetRel ℕ ℕ,
      (∀ A : Finset ℕ, (A.card : Cardinal) ≤ #(r.image A)) ∧
        ∀ f : ℕ → ℕ, Injective f → ∃ n, ¬ n ~[r] f n :=
  sorry

lemma q14_part2 [DecidableEq β] [Countable α] [Countable β] (r : SetRel α β)
    [∀ a, Fintype (r.image {a})] (hr : ∀ A : Finset α, A.card ≤ card (r.image A)) :
    ∃ f : α → β, Injective f ∧ ∀ a, a ~[r] f a :=
  sorry

lemma q14_part3 [DecidableEq β] (r : SetRel α β) [∀ a, Fintype (r.image {a})]
    (hr : ∀ A : Finset α, A.card ≤ card (r.image A)) :
    ∃ f : α → β, Injective f ∧ ∀ a, a ~[r] f a :=
  sorry

/-!
### Question 15

Let $$(X, d_X)$$ be a metric space. We say that a function $$f : X → ℝ^2$$ has distortion
$$≤ D$$ if there exists an $$r > 0$$ so that
$$rd_X(x, y) ≤ ‖f(x) − f(y)‖_2 ≤ Drd_X(x, y)$$.
Show that there is some constant $$c > 0$$ such that for all $$n$$ there is a metric space
$$M = ({x_1, \dots, x_n}, d_M)$$ on $$n$$ points so that every function $$f : M → ℝ^2$$ has
distortion $$> cn^{1/2}$$. Does there exist some constant $$c > 0$$ such that for all $$n$$ there is
a metric space $$M = ({x_1, \dots, x_n}, d_M)$$ on $$n$$ points so that every function
$$f : M → ℝ^2$$ has distortion $$> cn$$?
-/

/-- The distortion of a function `f` between metric spaces is the ratio between the maximum and
minimum of `dist (f a) (f b) / dist a b`. -/
noncomputable def distortion [PseudoMetricSpace α] [PseudoMetricSpace β] (f : α → β) : ℝ :=
  (⨆ (a) (b), dist (f a) (f b) / dist a b) / ⨅ (a) (b), dist (f a) (f b) / dist a b

lemma q15_part1 :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (α) [Fintype α],
      ∃ _ : MetricSpace α, ∀ f : α → ℝ × ℝ, ε * Real.sqrt (card α) ≤ distortion f :=
  sorry

lemma q15_part2 :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (α) [Fintype α],
      ∃ _ : MetricSpace α, ∀ f : α → ℝ × ℝ, ε * card α ≤ distortion f :=
  sorry

end ES1
end GraphTheory
