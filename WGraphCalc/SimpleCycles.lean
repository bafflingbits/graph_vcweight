import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import WGraphCalc.PerfectMatching

/-!
# Simple Cycles Toolkit

Toolkit for the permutation representation of perfect matchings,
ZMod-based cyclic distance and betweenness tools, and
Hamiltonian cycle construction via the doubleJump orbit engine.

## Overview

This module provides:
- `IsPerfectMatchingOn` / `IsPerfectMatching`: set-theoretic perfect matching definitions
- Raw `Sym2` API helpers for edge manipulation
- Matching cardinality tools (`edgeToFinset`, `card_eq_two_mul_card_matching`)
- Matching stitchers (`IsPerfectMatchingOn_union`, `IsPerfectMatching_of_compl`)
- `matchingPartner` / `matchingEquiv`: permutation representation of a perfect matching
- `doubleJump`: the M₂ ∘ M₁ combined permutation
- `isHamiltonian`: predicate for a single-orbit decomposition
- ZMod cyclic distance (`zmodDist`), `Between`, `Crosses`
- `HamiltonianZModEquiv`: the bijection V ≃ ZMod (2*m) witnessing a Hamiltonian cycle
- `InternalVertices`, `IsMatchableArc`, and partition lemmas for arc analysis
-/

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-!
================================================================================
0. PERFECT MATCHING DEFINITIONS
================================================================================
-/

-- IsPerfectMatchingOn and IsPerfectMatching are now imported from WGraphCalc.PerfectMatching

/-!
================================================================================
1b. RAW SYM2 API (The Graph Firewall)
Isolate raw Sym2 properties into simple helpers to prevent `Quotient.out` leaks.
================================================================================
-/

omit [Fintype V] [DecidableEq V] in
/-- Helper: extracts the other endpoint of an edge. -/
lemma exists_endpoint_eq (e : Sym2 V) (v : V) (hv : v ∈ e) :
    ∃ w, e = Sym2.mk (v, w) := by
  revert hv
  refine Sym2.ind (fun x y => ?_) e
  intro hv
  rw [Sym2.mem_iff] at hv
  cases hv with
  | inl h1 =>
    subst h1
    exact ⟨y, rfl⟩
  | inr h2 =>
    subst h2
    use x
    change Quotient.mk (Sym2.Rel.setoid V) (x, v) = Quotient.mk (Sym2.Rel.setoid V) (v, x)
    exact Quotient.sound (Sym2.Rel.swap x v)

omit [Fintype V] [DecidableEq V] in
/-- Flip the geometric representation of an edge to match inverted cyclic orders. -/
lemma sym2_flip_eq {u v : V} (e : Sym2 V) (h : e = Sym2.mk (u, v)) :
    e = Sym2.mk (v, u) := by
  rw [h]
  -- Expose the underlying quotient structure so Quotient.sound can see the setoid
  change Quotient.mk (Sym2.Rel.setoid V) (u, v) = Quotient.mk (Sym2.Rel.setoid V) (v, u)
  exact Quotient.sound (Sym2.Rel.swap u v)

omit [Fintype V] [DecidableEq V] in
lemma mem_mk_left_sym2 (x y : V) : x ∈ Sym2.mk (x, y) := by
  rw [Sym2.mem_iff]
  exact Or.inl rfl

omit [Fintype V] [DecidableEq V] in
lemma mem_mk_right_sym2 (x y : V) : y ∈ Sym2.mk (x, y) := by
  rw [Sym2.mem_iff]
  exact Or.inr rfl

omit [Fintype V] [DecidableEq V] in
/-- Helper: equality of unordered edges means endpoints match or are exactly swapped. -/
lemma mk_eq_mk_iff_sym2 (x y a b : V) :
    Sym2.mk (x, y) = Sym2.mk (a, b) ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have h_quot : Quotient.mk (Sym2.Rel.setoid V) (x, y) = Quotient.mk (Sym2.Rel.setoid V) (a, b) := h
    have hrel := Quotient.exact h_quot
    cases hrel with
    | refl => exact Or.inl ⟨rfl, rfl⟩
    | swap => exact Or.inr ⟨rfl, rfl⟩
  · intro h
    cases h with
    | inl h1 =>
      rcases h1 with ⟨rfl, rfl⟩
      rfl
    | inr h2 =>
      rcases h2 with ⟨rfl, rfl⟩
      change Quotient.mk (Sym2.Rel.setoid V) (x, y) = Quotient.mk (Sym2.Rel.setoid V) (y, x)
      exact Quotient.sound (Sym2.Rel.swap x y)
/-!
================================================================================
1c. MATCHING CARDINALITY API
Proves that a perfect matching maps exactly 2 vertices to every 1 edge.
================================================================================
-/

/-- Helper: Converts a Sym2 edge into a strict Finset of its endpoints. -/
noncomputable def edgeToFinset (e : Sym2 V) : Finset V :=
  {e.out.1, e.out.2}

omit [Fintype V] in
lemma mem_edgeToFinset_iff (e : Sym2 V) (v : V) :
    v ∈ edgeToFinset e ↔ v ∈ e := by
  -- 1. Unfold edgeToFinset to expose the underlying {x, y} Finset
  unfold edgeToFinset

  -- 2. Extract the mathematical guarantee that rebuilding an edge from
  --    its `.out` tuple gives you the exact same edge back.
  have h_out : e = Sym2.mk (e.out.1, e.out.2) := by
    let e_quot : Quotient (Sym2.Rel.setoid V) := e
    exact (Quotient.out_eq e_quot).symm

  constructor
  · -- Forward: v ∈ {x, y} → v ∈ e
    intro h
    -- Expand Finset membership into `v = e.out.1 ∨ v = e.out.2`
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    -- Rebuild e into Sym2.mk and use Sym2's native membership expansion
    rw [h_out, Sym2.mem_iff]
    exact h

  · -- Backward: v ∈ e → v ∈ {x, y}
    intro h
    -- Expand Sym2 membership into `v = e.out.1 ∨ v = e.out.2`
    rw [h_out, Sym2.mem_iff] at h
    -- Collapse the OR statement back into Finset membership
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact h

/-- An edge in a perfect matching always contains exactly 2 distinct vertices. -/
lemma edgeToFinset_card_of_mem {M : Finset (Sym2 V)} (hM : IsPerfectMatching M)
    (e : Sym2 V) (he : e ∈ M) : (edgeToFinset e).card = 2 := by

  -- 1. Prove the two endpoints are mathematically distinct
  have h_neq : e.out.1 ≠ e.out.2 := by
    intro h_eq
    have h_out : e = Sym2.mk (e.out.1, e.out.2) := by
      let e_quot : Quotient (Sym2.Rel.setoid V) := e
      exact (Quotient.out_eq e_quot).symm
    rw [h_eq] at h_out
    have h_loop : Sym2.mk (e.out.2, e.out.2) ∈ M := by rwa [← h_out]
    exact hM.2.2 _ h_loop (Sym2.mk_isDiag_iff.mpr rfl)

  -- 2. Convert this distinctness into a Finset non-membership fact
  have h_not_mem : e.out.1 ∉ ({e.out.2} : Finset V) := by
    -- Finset.mem_singleton handles {x} membership, simp easily resolves this
    simp [h_neq]

  -- 3. Unfold edgeToFinset and let simp natively resolve the addition
  --    without needing any specific lemma names!
  unfold edgeToFinset
  simp [h_not_mem]

/-- Any two distinct edges in a perfect matching are completely disjoint. -/
lemma edgeToFinset_disjoint_of_ne {M : Finset (Sym2 V)} (hM : IsPerfectMatching M)
    {e1 e2 : Sym2 V} (he1 : e1 ∈ M) (he2 : e2 ∈ M) (hne : e1 ≠ e2) :
    Disjoint (edgeToFinset e1) (edgeToFinset e2) := by

  -- 1. Translate disjointness into element-wise logic:
  -- If v is in e1, it implies v is NOT in e2.
  apply Finset.disjoint_left.mpr
  intro v hv1 hv2

  -- 2. Pass through our API firewall to turn Finset membership back into Sym2 membership
  rw [mem_edgeToFinset_iff] at hv1 hv2

  -- 3. Extract the "Exists Unique" guarantee for this specific vertex
  have h_uniq := hM.1 v (Finset.mem_univ v)

  -- Unpack the ExistsUnique (∃!) statement safely into its parts.
  -- It provides a witness (e_match), the property, and the uniqueness function.
  rcases h_uniq with ⟨e_match, _, he_unique⟩

  -- 4. Apply the uniqueness function to both e1 and e2.
  -- Because both edges are in M and contain v, they must both equal e_match.
  have he1_eq : e1 = e_match := he_unique e1 ⟨he1, hv1⟩
  have he2_eq : e2 = e_match := he_unique e2 ⟨he2, hv2⟩

  -- 5. If they both equal e_match, they equal each other.
  have h_eq : e1 = e2 := by rw [he1_eq, he2_eq]

  -- 6. This perfectly contradicts our hypothesis that e1 ≠ e2.
  exact hne h_eq

/-- The union of all vertices in the matching exactly covers the universe of vertices. -/
lemma biUnion_edgeToFinset_eq_univ {M : Finset (Sym2 V)} (hM : IsPerfectMatching M) :
    M.biUnion edgeToFinset = Finset.univ := by

  -- 1. To prove a set is universal, prove every vertex belongs to it.
  apply Finset.eq_univ_of_forall
  intro v

  -- 2. Extract the unique edge that perfectly matches this vertex.
  have h_uniq := hM.1 v (Finset.mem_univ v)
  rcases h_uniq with ⟨e, he_prop, _⟩

  -- 3. Push the vertex into the biUnion using the extracted edge.
  apply Finset.mem_biUnion.mpr
  use e

  -- 4. Provide the two required proofs: e is in M, and v is in the Finset of e.
  refine ⟨he_prop.1, ?_⟩

  -- 5. Use our API firewall to translate Sym2 membership to Finset membership.
  rw [mem_edgeToFinset_iff]
  exact he_prop.2

omit [DecidableEq V] in
/-- A perfect matching maps exactly 2 vertices to every 1 edge. -/
lemma card_eq_two_mul_card_matching {M : Finset (Sym2 V)} (hM : IsPerfectMatching M) :
    Fintype.card V = 2 * M.card := by

  -- 1. Start by linking the size of V to the biUnion of the matching
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = (M.biUnion edgeToFinset).card := by rw [biUnion_edgeToFinset_eq_univ hM]

    -- 2. Use the disjointness lemma to convert the union's size into a sum
    _ = ∑ e ∈ M, (edgeToFinset e).card := by
      apply Finset.card_biUnion
      -- Plug in edgeToFinset_disjoint_of_ne here
      intro e1 he1 e2 he2 hne
      exact edgeToFinset_disjoint_of_ne hM he1 he2 hne

    -- 3. Substitute the size of every edge with 2
    _ = ∑ e ∈ M, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      exact edgeToFinset_card_of_mem hM e he

    -- 4. A sum of a constant (2) over a set M evaluates to 2 * |M|
    _ = 2 * M.card := by
      rw [Finset.sum_const]
      change M.card * 2 = 2 * M.card
      omega

omit [DecidableEq V] in
/-- Extract the exact integer 'm' (half the vertices) from the matching. -/
def m_val_of_matching (M1 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) :
    { m : ℕ // Fintype.card V = 2 * m } :=
  ⟨M1.card, card_eq_two_mul_card_matching hM1⟩
/-- If a finite set can be perfectly partitioned into a set of distinct pairs,
    the total size of the set is guaranteed to be Even. -/
lemma even_card_of_paired_subset {α : Type*} [DecidableEq α]
    (S : Finset α) (pairs : Finset (Finset α))
    (h_card : ∀ p ∈ pairs, p.card = 2)
    (h_partition : ∀ x ∈ S, ∃! p ∈ pairs, x ∈ p)
    (h_closed : ∀ p ∈ pairs, p ⊆ S) :
    Even S.card := by

  -- 1. Prove the set is exactly the union of all the pairs
  have h_eq : S = pairs.biUnion (fun x => x) := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      rcases h_partition x hx with ⟨p, hp, _⟩
      exact ⟨p, hp.1, hp.2⟩
    · rintro ⟨p, hp_in, hx_in⟩
      exact h_closed p hp_in hx_in

  -- 2. Prove that because every vertex belongs to a UNIQUE pair, the pairs are disjoint
  have h_disj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, p1 ≠ p2 → Disjoint p1 p2 := by
    intro p1 hp1 p2 hp2 h_neq
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    have h_in_S : x ∈ S := h_closed p1 hp1 hx1
    rcases h_partition x h_in_S with ⟨_, _, h_uniq⟩
    have h1 := h_uniq p1 ⟨hp1, hx1⟩
    have h2 := h_uniq p2 ⟨hp2, hx2⟩
    exact h_neq (h1.trans h2.symm)

  -- 3. Smash the sizes together!
  have h_sum : ∑ p ∈ pairs, p.card = ∑ p ∈ pairs, 2 := by
    apply Finset.sum_congr rfl
    intro p hp
    exact h_card p hp

  rw [h_eq, Finset.card_biUnion h_disj, h_sum]

  -- We now have `Even (∑ p ∈ pairs, 2)`. Unfold the definition of Even!
  unfold Even
  use pairs.card

  -- Use `simp` to safely evaluate the sum into pure multiplication
  simp only [Finset.sum_const, smul_eq_mul]

  -- Lean's `ring` tactic natively handles basic algebra like x * 2 = 2 * x
  ring
/-!
================================================================================
1d. MATCHING SURGERY API
Tools for cutting, gluing, and comparing partial matchings.
================================================================================
-/

omit [Fintype V] in
/-- Matching Stitcher: Two valid partial matchings on disjoint vertex sets
    form a valid partial matching on the union of those sets. -/
lemma IsPerfectMatchingOn_union {U1 U2 : Finset V} {S1 S2 : Finset (Sym2 V)}
    (h_disj_U : Disjoint U1 U2)
    (h1 : IsPerfectMatchingOn U1 S1)
    (h2 : IsPerfectMatchingOn U2 S2) :
    IsPerfectMatchingOn (U1 ∪ U2) (S1 ∪ S2) := by

  -- 1. Unfold the definition into its 3 core properties
  unfold IsPerfectMatchingOn at h1 h2 ⊢
  rcases h1 with ⟨h1_uniq, h1_closed, h1_noloop⟩
  rcases h2 with ⟨h2_uniq, h2_closed, h2_noloop⟩

  refine ⟨?_, ?_, ?_⟩

  · -- Property 1: Every vertex has exactly one incident edge
    intro v hv
    rw [Finset.mem_union] at hv

    -- Branch on which vertex set v belongs to
    rcases hv with hv1 | hv2

    · -- Case 1: v ∈ U1
      rcases h1_uniq v hv1 with ⟨e, he_prop, he_uniq⟩
      use e
      -- Prove e is in S1 U S2, and v is in e
      refine ⟨⟨Finset.mem_union_left S2 he_prop.1, he_prop.2⟩, ?_⟩

      -- Prove uniqueness: no other edge in S1 U S2 touches v
      intro e' he'_prop
      rcases he'_prop with ⟨he'_mem, he'_v⟩
      rw [Finset.mem_union] at he'_mem
      rcases he'_mem with he'1 | he'2
      · -- If e' is in S1, it must be exactly e (by S1's uniqueness)
        exact he_uniq e' ⟨he'1, he'_v⟩
      · -- If e' is in S2, its endpoints must be in U2. This contradicts U1 ∩ U2 = ∅.
        have hv2_contra : v ∈ U2 := h2_closed e' he'2 v he'_v
        have h_notin : v ∉ U2 := Finset.disjoint_left.mp h_disj_U hv1
        exact False.elim (h_notin hv2_contra)

    · -- Case 2: v ∈ U2 (Symmetrical to Case 1)
      rcases h2_uniq v hv2 with ⟨e, he_prop, he_uniq⟩
      use e
      refine ⟨⟨Finset.mem_union_right S1 he_prop.1, he_prop.2⟩, ?_⟩
      intro e' he'_prop
      rcases he'_prop with ⟨he'_mem, he'_v⟩
      rw [Finset.mem_union] at he'_mem
      rcases he'_mem with he'1 | he'2
      · have hv1_contra : v ∈ U1 := h1_closed e' he'1 v he'_v
        have h_notin : v ∉ U1 := Finset.disjoint_right.mp h_disj_U hv2
        exact False.elim (h_notin hv1_contra)
      · exact he_uniq e' ⟨he'2, he'_v⟩

  · -- Property 2: Edges are closed under the vertex set
    intro e he v hv
    rw [Finset.mem_union] at he
    rcases he with he1 | he2
    · -- Edge is from S1, so its vertices are in U1
      exact Finset.mem_union_left U2 (h1_closed e he1 v hv)
    · -- Edge is from S2, so its vertices are in U2
      exact Finset.mem_union_right U1 (h2_closed e he2 v hv)

  · -- Property 3: No self loops
    intro e he hdiag
    rw [Finset.mem_union] at he
    rcases he with hl1 | hl2
    · exact h1_noloop e hl1 hdiag
    · exact h2_noloop e hl2 hdiag

omit [Fintype V] in
/-- A single edge perfectly matches its two distinct endpoints. -/
lemma isPerfectMatchingOn_edge (e : Sym2 V) (u v : V) (h_eq : e = Sym2.mk (u, v)) (h_neq : u ≠ v) :
    IsPerfectMatchingOn {u, v} {e} := by
  unfold IsPerfectMatchingOn
  refine ⟨?_, ?_, ?_⟩

  · -- 1. Every vertex in {u, v} is incident to exactly one edge in {e}
    intro x hx
    use e
    -- Split into the property and uniqueness proofs
    refine ⟨⟨Finset.mem_singleton.mpr rfl, ?_⟩, ?_⟩

    · -- Property: x ∈ e
      rw [h_eq, Sym2.mem_iff]
      -- Expand x ∈ {u, v} into x = u ∨ x = v
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx

    · -- Uniqueness: Any edge matching x in {e} must be e
      rintro e' ⟨he'_in, _⟩
      exact Finset.mem_singleton.mp he'_in

  · -- 2. Every edge in {e} only contains vertices from {u, v}
    intro e' he' x hx
    -- Force e' to be e
    have h_e'_eq : e' = e := Finset.mem_singleton.mp he'
    -- Expose x ∈ Sym2.mk (u, v)
    rw [h_e'_eq, h_eq, Sym2.mem_iff] at hx
    -- Fold x = u ∨ x = v back into Finset membership
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hx

  · -- 3. There are no self loops in {e}
    intro e' he' hdiag
    have h_eq' : e' = e := Finset.mem_singleton.mp he'
    rw [h_eq', h_eq, Sym2.mk_isDiag_iff] at hdiag
    exact h_neq hdiag
omit [Fintype V] in
/-- Two disjoint edges perfectly match their four endpoints. -/
lemma isPerfectMatchingOn_two_edges (e1 e2 : Sym2 V)
    (h_disj : Disjoint (edgeToFinset e1) (edgeToFinset e2))
    (h_loop1 : ¬ e1.IsDiag)
    (h_loop2 : ¬ e2.IsDiag) :
    IsPerfectMatchingOn (edgeToFinset e1 ∪ edgeToFinset e2) {e1, e2} := by

  unfold IsPerfectMatchingOn
  refine ⟨?_, ?_, ?_⟩

  · -- 1. Every vertex has exactly one incident edge
    intro v hv
    rw [Finset.mem_union] at hv

    rcases hv with hv1 | hv2
    · -- Case A: v is in e1
      use e1
      refine ⟨⟨Finset.mem_insert_self e1 {e2}, ?_⟩, ?_⟩
      · -- Prove v ∈ e1 using your API firewall
        rw [← mem_edgeToFinset_iff]
        exact hv1
      · -- Prove Uniqueness
        intro e' he'
        rcases he' with ⟨he'_mem, he'_v⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at he'_mem
        rcases he'_mem with h_eq1 | h_eq2
        · exact h_eq1
        · -- Contradiction: e' is e2, meaning v is in e2, breaking disjointness
          rw [h_eq2] at he'_v
          have hv2_contra : v ∈ edgeToFinset e2 := (mem_edgeToFinset_iff e2 v).mpr he'_v
          have h_notin : v ∉ edgeToFinset e2 := Finset.disjoint_left.mp h_disj hv1
          exact False.elim (h_notin hv2_contra)

    · -- Case B: v is in e2
      use e2
      refine ⟨⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self e2), ?_⟩, ?_⟩
      · rw [← mem_edgeToFinset_iff]
        exact hv2
      · intro e' he'
        rcases he' with ⟨he'_mem, he'_v⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at he'_mem
        rcases he'_mem with h_eq1 | h_eq2
        · -- Contradiction: e' is e1, meaning v is in e1, breaking disjointness
          rw [h_eq1] at he'_v
          have hv1_contra : v ∈ edgeToFinset e1 := (mem_edgeToFinset_iff e1 v).mpr he'_v
          have h_notin : v ∉ edgeToFinset e1 := Finset.disjoint_right.mp h_disj hv2
          exact False.elim (h_notin hv1_contra)
        · exact h_eq2

  · -- 2. Edges are closed under the vertex set
    intro e he v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_union]
    rcases he with rfl | rfl
    · left
      rw [mem_edgeToFinset_iff]
      exact hv
    · right
      rw [mem_edgeToFinset_iff]
      exact hv

  · -- 3. No self loops
    intro e he hdiag
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h_loop1 hdiag
    · exact h_loop2 hdiag

/-- Matching Stitcher (Complement): If a set and its complement are perfectly matched,
    the whole universe is perfectly matched by their union. -/
lemma IsPerfectMatching_of_compl {U : Finset V} {S1 S2 : Finset (Sym2 V)}
    (h1 : IsPerfectMatchingOn U S1)
    (h2 : IsPerfectMatchingOn (Finset.univ \ U) S2) :
    IsPerfectMatching (S1 ∪ S2) := by

  -- 1. Unfold IsPerfectMatching (only exists in the goal)
  unfold IsPerfectMatching

  -- 2. Now unfold IsPerfectMatchingOn everywhere
  unfold IsPerfectMatchingOn at h1 h2 ⊢

  rcases h1 with ⟨h1_uniq, h1_closed, h1_noloop⟩
  rcases h2 with ⟨h2_uniq, h2_closed, h2_noloop⟩

  refine ⟨?_, ?_, ?_⟩

  · -- 1. Every vertex is matched exactly once
    intro v _

    -- Branch on whether the vertex lives in U or in the complement
    by_cases hv : v ∈ U

    · -- Case A: v is in U (so it must be matched by S1)
      rcases h1_uniq v hv with ⟨e, ⟨he_in, he_v⟩, he_uniq⟩
      use e
      refine ⟨⟨Finset.mem_union.mpr (Or.inl he_in), he_v⟩, ?_⟩
      intro e' ⟨he'_in, he'_v⟩
      rw [Finset.mem_union] at he'_in
      rcases he'_in with h_S1 | h_S2
      · -- If e' is in S1, the uniqueness from S1 forces e' = e
        exact he_uniq e' ⟨h_S1, he'_v⟩
      · -- Contradiction: e' is in S2, meaning its vertices must be outside U
        have hv_comp : v ∈ Finset.univ \ U := h2_closed e' h_S2 v he'_v
        have h_notin : v ∉ U := (Finset.mem_sdiff.mp hv_comp).2
        exact False.elim (h_notin hv)

    · -- Case B: v is NOT in U (so it must be matched by S2)
      have hv_comp : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rcases h2_uniq v hv_comp with ⟨e, ⟨he_in, he_v⟩, he_uniq⟩
      use e
      refine ⟨⟨Finset.mem_union.mpr (Or.inr he_in), he_v⟩, ?_⟩
      intro e' ⟨he'_in, he'_v⟩
      rw [Finset.mem_union] at he'_in
      rcases he'_in with h_S1 | h_S2
      · -- Contradiction: e' is in S1, meaning its vertices must be inside U
        have hv_U : v ∈ U := h1_closed e' h_S1 v he'_v
        exact False.elim (hv hv_U)
      · -- If e' is in S2, the uniqueness from S2 forces e' = e
        exact he_uniq e' ⟨h_S2, he'_v⟩

  · -- 2. Edges only contain vertices in the universe
    intro e _ v _
    -- This is trivially true because Finset.univ contains everything
    exact Finset.mem_univ v

  · -- 3. No self loops
    intro e he hdiag
    rw [Finset.mem_union] at he
    rcases he with h_S1 | h_S2
    · exact h1_noloop e h_S1 hdiag
    · exact h2_noloop e h_S2 hdiag
/-!
================================================================================
2. Generic Permutation Cycle Helpers
================================================================================
-/

omit [Fintype V] in
omit [DecidableEq V] in
/-- Helper 1: If a permutation collides, the difference in steps is a period. -/
lemma perm_period_base (f : Equiv.Perm V) (v0 : V) (i j : ℕ) (h_lt : i < j)
    (h_eq : (f ^ (i : ℤ)) v0 = (f ^ (j : ℤ)) v0) :
    (f ^ ((j - i : ℕ) : ℤ)) v0 = v0 := by
  let P : ℤ := (j - i : ℕ)
  have h_P_def : P = (j : ℤ) - (i : ℤ) := by omega
  have h_rearrange1 : (j : ℤ) - (i : ℤ) = -(i : ℤ) + (j : ℤ) := by omega
  have h_rearrange2 : -(i : ℤ) + (i : ℤ) = 0 := by omega

  calc
    (f ^ P) v0 = (f ^ ((j : ℤ) - (i : ℤ))) v0 := by rw [h_P_def]
    _ = (f ^ (-(i : ℤ) + (j : ℤ))) v0 := by rw [h_rearrange1]
    _ = (f ^ (-(i : ℤ)) * f ^ (j : ℤ)) v0 := by rw [zpow_add]
    _ = (f ^ (-(i : ℤ))) ((f ^ (j : ℤ)) v0) := by rw [Equiv.Perm.mul_apply]
    _ = (f ^ (-(i : ℤ))) ((f ^ (i : ℤ)) v0) := by rw [← h_eq]
    _ = (f ^ (-(i : ℤ)) * f ^ (i : ℤ)) v0 := by rw [← Equiv.Perm.mul_apply]
    _ = (f ^ (-(i : ℤ) + (i : ℤ))) v0 := by rw [← zpow_add]
    _ = (f ^ (0 : ℤ)) v0 := by rw [h_rearrange2]
    _ = v0 := rfl

omit [Fintype V] in
omit [DecidableEq V] in
/-- Helper 2: Any multiple of a period is also a fixed point. -/
lemma perm_period_mul (f : Equiv.Perm V) (v0 : V) (P : ℕ)
    (h_P : (f ^ (P : ℤ)) v0 = v0) (q : ℤ) :
    (f ^ (q * (P : ℤ))) v0 = v0 := by
  have h_fix_nat : ∀ n : ℕ, (f ^ ((n : ℤ) * (P : ℤ))) v0 = v0 := by
    intro n
    induction n with
    | zero =>
      have h_zero : ((0 : ℕ) : ℤ) * (P : ℤ) = 0 := by omega
      rw [h_zero, zpow_zero]
      rfl
    | succ n ih =>
      have h_eq : ((n + 1 : ℕ) : ℤ) * (P : ℤ) = (n : ℤ) * (P : ℤ) + (P : ℤ) := by push_cast; ring
      rw [h_eq, zpow_add, Equiv.Perm.mul_apply, h_P, ih]

  let q_nat := q.natAbs
  have h_pos_eval : (f ^ ((q_nat : ℤ) * (P : ℤ))) v0 = v0 := h_fix_nat q_nat

  by_cases h_nonneg : 0 ≤ q
  · have h_q_eq : q = (q_nat : ℤ) := by omega
    rw [h_q_eq]
    exact h_pos_eval
  · have h_q_eq : q = -(q_nat : ℤ) := by omega
    have h_mul_eq : q * (P : ℤ) = -((q_nat : ℤ) * (P : ℤ)) := by rw [h_q_eq, neg_mul]
    rw [h_mul_eq]
    let N := (q_nat : ℤ) * (P : ℤ)
    have h_N_eval : (f ^ N) v0 = v0 := h_pos_eval
    have h_arith : -N + N = 0 := by omega
    calc
      (f ^ (-N)) v0 = (f ^ (-N)) ((f ^ N) v0) := by rw [h_N_eval]
      _ = (f ^ (-N) * f ^ N) v0 := by rw [← Equiv.Perm.mul_apply]
      _ = (f ^ (-N + N)) v0 := by rw [← zpow_add]
      _ = (f ^ (0 : ℤ)) v0 := by rw [h_arith]
      _ = v0 := rfl

omit [Fintype V] in
omit [DecidableEq V] in
/-- Helper 3: Exponents wrap perfectly modulo the period. -/
lemma perm_period_mod (f : Equiv.Perm V) (v0 : V) (P : ℕ)
    (h_mul : ∀ q : ℤ, (f ^ (q * (P : ℤ))) v0 = v0) (k : ℤ) :
    (f ^ k) v0 = (f ^ (k % (P : ℤ))) v0 := by
  let P_int : ℤ := P
  have h_div : k = k % P_int + (k / P_int) * P_int := by
    have h_emod := (Int.emod_add_mul_ediv k P_int).symm
    have h_comm : P_int * (k / P_int) = (k / P_int) * P_int := mul_comm P_int (k / P_int)
    rw [h_comm] at h_emod
    exact h_emod
  calc
    (f ^ k) v0 = (f ^ (k % P_int + (k / P_int) * P_int)) v0 := congrArg (fun x => (f ^ x) v0) h_div
    _ = (f ^ (k % P_int) * f ^ ((k / P_int) * P_int)) v0 := by rw [zpow_add]
    _ = (f ^ (k % P_int)) ((f ^ ((k / P_int) * P_int)) v0) := by rw [Equiv.Perm.mul_apply]
    _ = (f ^ (k % P_int)) v0 := by rw [h_mul (k / P_int)]

/-!
================================================================================
3. PERMUTATION ENGINE (PHASE 0)
Purpose: Extract cycles globally. Strictly bounded to orbit counting.
================================================================================
-/

/-- Noncomputably extracts the unique partner of a vertex in a perfect matching. -/
noncomputable def matchingPartner (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) : V :=
  let e := Classical.choose (hM.1 v (Finset.mem_univ v))
  let hv : v ∈ e := (Classical.choose_spec (hM.1 v (Finset.mem_univ v))).1.2
  Classical.choose (exists_endpoint_eq e v hv)

omit [DecidableEq V] in
/-- The partner strictly forms an edge in M. -/
lemma matchingPartner_is_edge_lem (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) :
    Sym2.mk (v, matchingPartner M hM v) ∈ M := by
  unfold matchingPartner
  have heq := Classical.choose_spec (exists_endpoint_eq
    (Classical.choose (hM.1 v (Finset.mem_univ v)))
    v
    (Classical.choose_spec (hM.1 v (Finset.mem_univ v))).1.2)
  rw [← heq]
  exact (Classical.choose_spec (hM.1 v (Finset.mem_univ v))).1.1

omit [DecidableEq V] in
/-- The partner function is an involution: traversing a matching edge twice returns to the start. -/
lemma matchingPartner_involution_lem (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) :
    matchingPartner M hM (matchingPartner M hM v) = v := by
  let w := matchingPartner M hM v
  let u := matchingPartner M hM w

  have h1 : Sym2.mk (v, w) ∈ M := matchingPartner_is_edge_lem M hM v
  have h2 : Sym2.mk (w, u) ∈ M := matchingPartner_is_edge_lem M hM w

  have h_spec := Classical.choose_spec (hM.1 w (Finset.mem_univ w))
  have he1 : Sym2.mk (v, w) = Classical.choose (hM.1 w (Finset.mem_univ w)) :=
    h_spec.2 (Sym2.mk (v, w)) ⟨h1, mem_mk_right_sym2 v w⟩
  have he2 : Sym2.mk (w, u) = Classical.choose (hM.1 w (Finset.mem_univ w)) :=
    h_spec.2 (Sym2.mk (w, u)) ⟨h2, mem_mk_left_sym2 w u⟩

  have heq : Sym2.mk (v, w) = Sym2.mk (w, u) := by rw [he1, he2]

  have h_cases := (mk_eq_mk_iff_sym2 v w w u).mp heq
  cases h_cases with
  | inl h_match =>
    have h_wv : w = v := h_match.1.symm
    have h_loop : Sym2.mk (v, v) ∈ M := by rwa [h_wv] at h1
    exact False.elim (hM.2.2 _ h_loop (Sym2.mk_isDiag_iff.mpr rfl))
  | inr h_swap =>
    exact h_swap.1.symm

/-- Converts a perfect matching into a bijective permutation on V. -/
noncomputable def matchingEquiv (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) : Equiv.Perm V :=
  Equiv.mk
    (matchingPartner M hM)
    (matchingPartner M hM)
    (matchingPartner_involution_lem M hM)
    (matchingPartner_involution_lem M hM)

omit [DecidableEq V] in
/-- The core bridge property: the permutation strictly follows edges in M. -/
lemma matchingEquiv_is_edge (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) :
    Sym2.mk (v, matchingEquiv M hM v) ∈ M := by
  exact matchingPartner_is_edge_lem M hM v

omit [DecidableEq V] in
/-- The permutation is an involution: traversing a matching edge twice returns to the start. -/
lemma matchingEquiv_involution (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) :
    matchingEquiv M hM (matchingEquiv M hM v) = v := by
  exact matchingPartner_involution_lem M hM v

/-- The combined permutation M2 ∘ M1. -/
noncomputable def doubleJump (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2) : Equiv.Perm V :=
  matchingEquiv M2 hM2 * matchingEquiv M1 hM1

omit [DecidableEq V] in
/-- Helper: Applying M1 swaps a vertex to the opposite geometric half. -/
lemma doubleJump_m1_swap (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (a b : V) (h_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle a b) :
    (doubleJump M1 M2 hM1 hM2).SameCycle (matchingEquiv M1 hM1 a) (matchingEquiv M1 hM1 b) := by
  let M1' := matchingEquiv M1 hM1
  let M2' := matchingEquiv M2 hM2
  let f := doubleJump M1 M2 hM1 hM2

  rcases h_cycle with ⟨k, hk⟩
  use -k

  have h_sq1 : M1' * M1' = 1 := by ext x; exact matchingEquiv_involution M1 hM1 x
  have h_sq2 : M2' * M2' = 1 := by ext x; exact matchingEquiv_involution M2 hM2 x
  have h_inv1 : M1' = M1'⁻¹ := eq_inv_of_mul_eq_one_left h_sq1
  have h_inv2 : M2' = M2'⁻¹ := eq_inv_of_mul_eq_one_left h_sq2

  have h_semi : SemiconjBy M1' f f⁻¹ := by
    change M1' * (M2' * M1') = (M2' * M1')⁻¹ * M1'
    rw [mul_inv_rev, ← h_inv1, ← h_inv2, mul_assoc]

  have h_semi_k := SemiconjBy.zpow_right h_semi k
  have h_eq : M1' * (f ^ k) = (f⁻¹ ^ k) * M1' := h_semi_k.eq

  calc
    (f ^ (-k)) (M1' a) = (f⁻¹ ^ k) (M1' a) := by simp only [zpow_neg, inv_zpow]
    _ = ((f⁻¹ ^ k) * M1') a := rfl
    _ = (M1' * (f ^ k)) a := by rw [← h_eq]
    _ = M1' ((f ^ k) a) := rfl
    _ = M1' b := by rw [hk]

omit [DecidableEq V] in
/-- Helper: Applying M2 ALSO swaps a vertex to the opposite geometric half. -/
lemma doubleJump_m2_swap (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (a b : V) (h_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle a b) :
    (doubleJump M1 M2 hM1 hM2).SameCycle (matchingEquiv M1 hM1 a) (matchingEquiv M2 hM2 b) := by
  let M1' := matchingEquiv M1 hM1
  let M2' := matchingEquiv M2 hM2
  let f := doubleJump M1 M2 hM1 hM2

  have h_m1_cycle := doubleJump_m1_swap M1 M2 hM1 hM2 a b h_cycle
  rcases h_m1_cycle with ⟨k, hk⟩

  use k + 1
  calc
    (f ^ (k + 1)) (M1' a) = f ((f ^ k) (M1' a)) := by rw [add_comm k 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    _ = f (M1' b) := by rw [hk]
    _ = M2' (M1' (M1' b)) := rfl
    _ = M2' b := by rw [matchingEquiv_involution M1 hM1 b]

/-- Predicate: Does the graph decompose into exactly one geometric cycle? -/
def isHamiltonian (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2) : Prop :=
  ∀ a b : V, (doubleJump M1 M2 hM1 hM2).SameCycle a b ∨
             (doubleJump M1 M2 hM1 hM2).SameCycle (matchingEquiv M1 hM1 a) b

/-- Extracts the base set of vertices in the double-jump orbit of v (the "half-orbit"). -/
noncomputable def JumpOrbit (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2) (v : V) : Finset V :=
  Finset.univ.filter (fun w => (doubleJump M1 M2 hM1 hM2).SameCycle v w)

/-- Helper: The two half-orbits have the exact same size. -/
lemma jump_orbits_same_size (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2) (v0 : V) :
    (JumpOrbit M1 M2 hM1 hM2 v0).card = (JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 v0)).card := by
  let M1' := matchingEquiv M1 hM1
  let S := JumpOrbit M1 M2 hM1 hM2 v0
  let T := JumpOrbit M1 M2 hM1 hM2 (M1' v0)

  -- Prove that T is exactly the image of S under the permutation M1'
  have h_image : S.image M1' = T := by
    ext b
    rw [Finset.mem_image]
    constructor
    · -- Forward: if a is in S, M1' a is in T
      rintro ⟨a, ha_in_S, rfl⟩
      -- Unpack `a ∈ S` to get the raw SameCycle property
      have ha_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle v0 a := (Finset.mem_filter.mp ha_in_S).2

      -- Apply the swap lemma
      have h_swap := doubleJump_m1_swap M1 M2 hM1 hM2 v0 a ha_cycle

      -- Pack it back into `M1' a ∈ T`
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ (M1' a), h_swap⟩

    · -- Backward: if b is in T, its preimage M1' b is in S
      intro hb_in_T
      -- Unpack `b ∈ T` to get the raw SameCycle property
      have hb_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle (M1' v0) b := (Finset.mem_filter.mp hb_in_T).2

      use M1' b
      constructor
      · -- Goal 1: Show M1' b is in S
        have h_swap_b := doubleJump_m1_swap M1 M2 hM1 hM2 (M1' v0) b hb_cycle
        have h_inv_v0 : M1' (M1' v0) = v0 := matchingEquiv_involution M1 hM1 v0

        -- M1' (M1' v0) collapses back to v0
        rw [h_inv_v0] at h_swap_b

        -- Pack it back into `M1' b ∈ S`
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ (M1' b), h_swap_b⟩

      · -- Goal 2: M1' (M1' b) = b
        exact matchingEquiv_involution M1 hM1 b

  -- Because M1' is an Equivalence/Permutation, it is strictly injective
  have h_inj : Function.Injective M1' := Equiv.injective M1'

  -- The size of an image under an injective function is identical to the original
  calc
    (JumpOrbit M1 M2 hM1 hM2 v0).card = S.card := rfl
    _ = (S.image M1').card := (Finset.card_image_of_injective S h_inj).symm
    _ = T.card := by rw [h_image]
    _ = (JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 v0)).card := rfl

/-- If a vertex is in the cycle U, its M1 partner is also in U. -/
lemma orbit_union_closed_m1 (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (start : V) (v : V)
    (h_in : v ∈ JumpOrbit M1 M2 hM1 hM2 start ∪ JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 start)) :
    matchingEquiv M1 hM1 v ∈ JumpOrbit M1 M2 hM1 hM2 start ∪ JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 start) := by

  let M1' := matchingEquiv M1 hM1
  rw [Finset.mem_union] at h_in ⊢

  rcases h_in with h_left | h_right

  · -- Case 1: v is in JumpOrbit(start). Its partner will be in JumpOrbit(M1' start).
    right
    have h_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle start v := (Finset.mem_filter.mp h_left).2
    have h_swap := doubleJump_m1_swap M1 M2 hM1 hM2 start v h_cycle
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, h_swap⟩

  · -- Case 2: v is in JumpOrbit(M1' start). Its partner will loop back to JumpOrbit(start).
    left
    have h_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle (M1' start) v := (Finset.mem_filter.mp h_right).2
    have h_swap := doubleJump_m1_swap M1 M2 hM1 hM2 (M1' start) v h_cycle

    -- h_swap gives `SameCycle (M1' (M1' start)) (M1' v)`. We collapse the double application.
    have h_inv : M1' (M1' start) = start := matchingEquiv_involution M1 hM1 start
    rw [h_inv] at h_swap

    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, h_swap⟩

/-- If a vertex is in the cycle U, its M2 partner is also in U. -/
lemma orbit_union_closed_m2 (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (start : V) (v : V)
    (h_in : v ∈ JumpOrbit M1 M2 hM1 hM2 start ∪ JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 start)) :
    matchingEquiv M2 hM2 v ∈ JumpOrbit M1 M2 hM1 hM2 start ∪ JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 start) := by

  let M1' := matchingEquiv M1 hM1
  let M2' := matchingEquiv M2 hM2
  rw [Finset.mem_union] at h_in ⊢

  rcases h_in with h_left | h_right

  · -- Case 1: v is in JumpOrbit(start). Its M2 partner will be in JumpOrbit(M1' start).
    right
    have h_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle start v := (Finset.mem_filter.mp h_left).2
    have h_swap := doubleJump_m2_swap M1 M2 hM1 hM2 start v h_cycle
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, h_swap⟩

  · -- Case 2: v is in JumpOrbit(M1' start). Its M2 partner will loop back to JumpOrbit(start).
    left
    have h_cycle : (doubleJump M1 M2 hM1 hM2).SameCycle (M1' start) v := (Finset.mem_filter.mp h_right).2
    have h_swap := doubleJump_m2_swap M1 M2 hM1 hM2 (M1' start) v h_cycle

    -- h_swap gives `SameCycle (M1' (M1' start)) (M2' v)`. We collapse the double application of M1.
    have h_inv : M1' (M1' start) = start := matchingEquiv_involution M1 hM1 start
    rw [h_inv] at h_swap

    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, h_swap⟩

/-- Generic Tool: If a subset U is closed under a matching's partner function,
    then the edges fully contained in U form a perfect matching exactly on U. -/
lemma isPerfectMatchingOn_of_closed (M : Finset (Sym2 V)) (hM : IsPerfectMatching M)
    (U : Finset V)
    (h_closed : ∀ v ∈ U, matchingEquiv M hM v ∈ U) :
    IsPerfectMatchingOn U (M.filter (fun e => edgeToFinset e ⊆ U)) := by
  unfold IsPerfectMatchingOn
  refine ⟨?_, ?_, ?_⟩

  · -- 1. Every vertex in U is incident to exactly one edge in the filtered matching
    intro v hv
    let partner := matchingEquiv M hM v
    let e_v := Sym2.mk (v, partner)

    -- We know the edge exists in the global matching M
    have he_in_M : e_v ∈ M := matchingEquiv_is_edge M hM v

    -- Prove both endpoints are safely in U
    have he_sub : edgeToFinset e_v ⊆ U := by
      intro x hx
      rw [mem_edgeToFinset_iff] at hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact h_closed v hv

    -- Therefore, the edge survives the filter
    have he_in_S : e_v ∈ M.filter (fun e => edgeToFinset e ⊆ U) := by
      rw [Finset.mem_filter]
      exact ⟨he_in_M, he_sub⟩

    use e_v
    refine ⟨⟨he_in_S, mem_mk_left_sym2 v partner⟩, ?_⟩

    -- Uniqueness: Any edge touching v in the filtered matching is the same global edge
    intro e' he'
    rcases he' with ⟨he'_in_S, hv_in_e'⟩
    rw [Finset.mem_filter] at he'_in_S
    have he'_in_M := he'_in_S.1

    -- Extract global uniqueness for v
    rcases hM.1 v (Finset.mem_univ v) with ⟨e_match, _, he_uniq⟩
    have h1 : e_v = e_match := he_uniq e_v ⟨he_in_M, mem_mk_left_sym2 v partner⟩
    have h2 : e' = e_match := he_uniq e' ⟨he'_in_M, hv_in_e'⟩

    -- Link them together
    exact h2.trans h1.symm

  · -- 2. Edges are closed under the vertex set
    intro e he x hx
    rw [Finset.mem_filter] at he
    have he_sub := he.2

    -- firewall translation: x ∈ e → x ∈ edgeToFinset e
    exact he_sub ((mem_edgeToFinset_iff e x).mpr hx)

  · -- 3. No self loops
    intro e he hdiag
    rw [Finset.mem_filter] at he

    -- If it was a loop in the filtered set, it would be a loop in M.
    exact hM.2.2 e he.1 hdiag

omit [DecidableEq V] in
/-- Helper: An alternating walk of odd length cannot be a closed loop. -/
lemma odd_alternating_walk_impossible (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (v : V) (k : ℤ) :
    (doubleJump M1 M2 hM1 hM2 ^ k) v ≠ matchingEquiv M1 hM1 v := by
  let M1' := matchingEquiv M1 hM1
  let M2' := matchingEquiv M2 hM2
  let f := doubleJump M1 M2 hM1 hM2
  intro h_eq

  -- 1. Extract the algebraic involutions and semiconjugation
  have h_sq1 : M1' * M1' = 1 := by ext x; exact matchingEquiv_involution M1 hM1 x
  have h_sq2 : M2' * M2' = 1 := by ext x; exact matchingEquiv_involution M2 hM2 x
  have h_inv1 : M1' = M1'⁻¹ := eq_inv_of_mul_eq_one_left h_sq1
  have h_inv2 : M2' = M2'⁻¹ := eq_inv_of_mul_eq_one_left h_sq2

  have h_semi : SemiconjBy M1' f f⁻¹ := by
    change M1' * (M2' * M1') = (M2' * M1')⁻¹ * M1'
    rw [mul_inv_rev, ← h_inv1, ← h_inv2, mul_assoc]

  -- 2. Branch on the parity of k using modular arithmetic
  have h_mod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  cases h_mod with

  | inl h_even =>
    -- Case A: k is even. k = 2j.
    have h_exists_j : ∃ j : ℤ, k = 2 * j := ⟨k / 2, by omega⟩
    obtain ⟨j, hj⟩ := h_exists_j
    let x := (f ^ j) v

    -- ISOLATE THE ALGEBRA: Prove the permutation identity completely detached from 'v'
    have h_group_even : f ^ (-j) * f ^ k = f ^ j := by
      have h_exp : -j + k = j := by omega
      calc
        f ^ (-j) * f ^ k = f ^ (-j + k) := by rw [← zpow_add]
        _ = f ^ j := by rw [h_exp]

    -- Prove M1' maps x to itself using pure rewrites
    have h_fix : M1' x = x := by
      calc
        M1' x = M1' ((f ^ j) v) := rfl
        _ = (M1' * (f ^ j)) v := rfl
        _ = ((f⁻¹ ^ j) * M1') v := by rw [(SemiconjBy.zpow_right h_semi j).eq]
        _ = (f⁻¹ ^ j) (M1' v) := rfl
        _ = (f ^ (-j)) (M1' v) := by simp only [inv_zpow, zpow_neg]
        _ = (f ^ (-j)) ((f ^ k) v) := by rw [← h_eq]
        _ = (f ^ (-j) * f ^ k) v := rfl
        _ = (f ^ j) v := by rw [h_group_even]
        _ = x := rfl

    -- Trigger the M1 no-self-loop contradiction
    have h_loop : Sym2.mk (x, x) ∈ M1 := by
      have h_edge := matchingEquiv_is_edge M1 hM1 x
      rwa [h_fix] at h_edge
    exact hM1.2.2 _ h_loop (Sym2.mk_isDiag_iff.mpr rfl)

  | inr h_odd =>
    -- Case B: k is odd. k = 2j + 1.
    have h_exists_j : ∃ j : ℤ, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    obtain ⟨j, hj⟩ := h_exists_j
    let y := j + 1
    let x := (f ^ y) v

    -- ISOLATE THE ALGEBRA: Prove the permutation identity completely detached from 'v'
    have h_group_odd : f * f ^ (-y + k) = f ^ y := by
      have h_exp : (1 : ℤ) + (-y + k) = y := by omega
      calc
        f * f ^ (-y + k) = f ^ (1 : ℤ) * f ^ (-y + k) := by congr 1
        _ = f ^ ((1 : ℤ) + (-y + k)) := by rw [← zpow_add]
        _ = f ^ y := by rw [h_exp]

    -- Isolate the M2' identity
    have h_M2_eq : M2' = f * M1' := by
      calc
        M2' = M2' * 1 := by rw [mul_one]
        _ = M2' * (M1' * M1') := by rw [h_sq1]
        _ = (M2' * M1') * M1' := by rw [← mul_assoc]
        _ = f * M1' := rfl

    -- Prove M2' maps x to itself using pure rewrites
    have h_fix : M2' x = x := by
      calc
        M2' x = (f * M1') ((f ^ y) v) := by rw [h_M2_eq]
        _ = f ((M1' * (f ^ y)) v) := rfl
        _ = f (((f⁻¹ ^ y) * M1') v) := by rw [(SemiconjBy.zpow_right h_semi y).eq]
        _ = f ((f⁻¹ ^ y) (M1' v)) := rfl
        _ = f ((f ^ (-y)) (M1' v)) := by simp only [inv_zpow, zpow_neg]
        _ = f ((f ^ (-y)) ((f ^ k) v)) := by rw [← h_eq]
        _ = f ((f ^ (-y) * f ^ k) v) := rfl
        _ = f ((f ^ (-y + k)) v) := by rw [← zpow_add]
        _ = (f * f ^ (-y + k)) v := rfl
        _ = (f ^ y) v := by rw [h_group_odd]
        _ = x := rfl

    -- Trigger the M2 no-self-loop contradiction
    have h_loop : Sym2.mk (x, x) ∈ M2 := by
      have h_edge := matchingEquiv_is_edge M2 hM2 x
      rwa [h_fix] at h_edge
    exact hM2.2.2 _ h_loop (Sym2.mk_isDiag_iff.mpr rfl)

/-- Helper: In a bipartite alternating cycle, the Even and Odd half-orbits are strictly disjoint. -/
lemma jump_orbits_disjoint (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2) (v0 : V) :
    Disjoint (JumpOrbit M1 M2 hM1 hM2 v0) (JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 v0)) := by
  let M1' := matchingEquiv M1 hM1
  let f := doubleJump M1 M2 hM1 hM2

  -- Use the elemental definition of disjoint sets (if x is in S, it's not in T)
  apply Finset.disjoint_left.mpr
  intro x hx_S hx_T

  -- Unpack the SameCycle definitions into their integer powers
  have ⟨k, hk⟩ : ∃ k : ℤ, (f ^ k) v0 = x := (Finset.mem_filter.mp hx_S).2
  have ⟨j, hj⟩ : ∃ j : ℤ, (f ^ j) (M1' v0) = x := (Finset.mem_filter.mp hx_T).2

  -- Equate the two paths to x
  have h_eq : (f ^ k) v0 = (f ^ j) (M1' v0) := by rw [hk, hj]

  -- We systematically shift f^j to the other side by multiplying by f^{-j}
  have h_shift : (f ^ (k - j)) v0 = M1' v0 := by
    -- Isolate the pure integer arithmetic so omega can natively solve it
    have h_exp1 : k - j = -j + k := by omega
    have h_exp2 : -j + j = 0 := by omega

    calc
      (f ^ (k - j)) v0 = (f ^ (-j + k)) v0 := by rw [h_exp1]
      _ = (f ^ (-j) * f ^ k) v0 := by rw [zpow_add]
      _ = (f ^ (-j)) ((f ^ k) v0) := rfl
      _ = (f ^ (-j)) ((f ^ j) (M1' v0)) := by rw [h_eq]
      _ = (f ^ (-j) * f ^ j) (M1' v0) := rfl
      _ = (f ^ (-j + j)) (M1' v0) := by rw [← zpow_add]
      _ = (f ^ (0 : ℤ)) (M1' v0) := by rw [h_exp2]
      _ = M1' v0 := rfl

  -- Apply our parity helper to trigger the contradiction, completing the proof
  exact odd_alternating_walk_impossible M1 M2 hM1 hM2 v0 (k - j) h_shift

/-- The Bridge: If the graph is Hamiltonian, the size of the JumpOrbit is exactly m. -/
lemma orbit_size_of_hamiltonian (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (v0 : V) (m : ℕ)
    (hV_size : Fintype.card V = 2 * m) :
    (JumpOrbit M1 M2 hM1 hM2 v0).card = m := by
  let M1' := matchingEquiv M1 hM1
  let S := JumpOrbit M1 M2 hM1 hM2 v0
  let T := JumpOrbit M1 M2 hM1 hM2 (M1' v0)

  -- 1. Prove V is exactly the union of S and T
  have h_univ : Finset.univ = S ∪ T := by
    ext x
    -- Unfold the union into a logical OR
    rw [Finset.mem_union]
    constructor
    · -- Forward: x is in univ -> x is in S or T
      intro _
      -- Branch on the Hamiltonian property
      cases h_ham v0 x with
      | inl h_left =>
        left
        -- Pack it into the JumpOrbit (S) filter definition
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h_left⟩
      | inr h_right =>
        right
        -- Pack it into the JumpOrbit (T) filter definition
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h_right⟩
    · -- Backward: x is in S or T -> x is in univ
      intro _
      exact Finset.mem_univ x

  -- 2. Extract topological facts from our Permutation Engine helpers
  have h_disj := jump_orbits_disjoint M1 M2 hM1 hM2 v0
  have h_same_size := jump_orbits_same_size M1 M2 hM1 hM2 v0

  -- 3. Calculate the total size
  have h_card : Fintype.card V = (S ∪ T).card := by
    rw [← Finset.card_univ, h_univ]

  -- 4. Apply the disjoint union math and solve
  rw [Finset.card_union_of_disjoint h_disj] at h_card
  rw [h_same_size] at h_card
  rw [hV_size] at h_card

  -- We now have strictly: 2 * m = S.card + S.card
  omega

omit [DecidableEq V] in
/-- Translates the `isHamiltonian` property into a strict permutation period. -/
lemma doubleJump_orbit_period (M1 M2 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (v0 : V) (m : ℕ)
    (hV_size : Fintype.card V = 2 * m) :
    (doubleJump M1 M2 hM1 hM2 ^ (m : ℤ)) v0 = v0 := by

  -- 1. Use our new bridge to extract the exact integer size of the orbit
  have h_size : (JumpOrbit M1 M2 hM1 hM2 v0).card = m :=
    orbit_size_of_hamiltonian M1 M2 hM1 hM2 h_ham v0 m hV_size

  -- 2. Setup the group theory variables (Ported from old.lean)
  let f := doubleJump M1 M2 hM1 hM2
  let S := JumpOrbit M1 M2 hM1 hM2 v0
  let F : ℕ → V := fun i => (f ^ (i : ℤ)) v0
  let I := Finset.range (m + 1)

  -- 3. Map the interval [0, m] into the Orbit
  have h_map : ∀ i ∈ I, F i ∈ S := by
    intro i _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ (F i), ?_⟩
    use i

  -- 4. Pigeonhole Principle setup
  have h_image_card : (I.image F).card ≤ S.card := by
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, h_eq⟩
    rw [← h_eq]
    exact h_map i hi

  have h_not_inj : ¬ (∀ i ∈ I, ∀ j ∈ I, F i = F j → i = j) := by
    intro h_inj
    have h_inj_set : Set.InjOn F I := fun i hi j hj h_eq => h_inj i hi j hj h_eq
    have h_eq : (I.image F).card = I.card := Finset.card_image_of_injOn h_inj_set
    have h_I_card : I.card = m + 1 := Finset.card_range (m + 1)
    rw [h_eq, h_I_card, h_size] at h_image_card
    omega

  -- 5. Extract the collision indices i < j to form the cycle
  have h_exists : ∃ i ∈ I, ∃ j ∈ I, i < j ∧ F i = F j := by
    push_neg at h_not_inj
    rcases h_not_inj with ⟨i, hi, j, hj, hF_eq, h_neq⟩
    rcases Nat.lt_trichotomy i j with h_lt | h_eq | h_gt
    · exact ⟨i, hi, j, hj, h_lt, hF_eq⟩
    · exact False.elim (h_neq h_eq)
    · exact ⟨j, hj, i, hi, h_gt, hF_eq.symm⟩

  rcases h_exists with ⟨i, hi, j, hj, h_lt, hF_eq⟩

  -- 6. Extract the period
  let P_nat := j - i
  let P : ℤ := P_nat

  have hP_pos : 0 < P := by omega
  have hP_le_m : P_nat ≤ m := by
    have hj_val : j < m + 1 := Finset.mem_range.mp hj
    omega

  -- 7. Apply the isolated permutation helpers to 'f'
  have h_f_P : (f ^ P) v0 = v0 := perm_period_base f v0 i j h_lt hF_eq
  have h_fix_int : ∀ q : ℤ, (f ^ (q * P)) v0 = v0 := perm_period_mul f v0 P_nat h_f_P
  have h_mod : ∀ k : ℤ, (f ^ k) v0 = (f ^ (k % P)) v0 := perm_period_mod f v0 P_nat h_fix_int

  -- 8. Bound the orbit size into the strictly positive interval [0, P)
  have h_S_sub : S ⊆ (Finset.Ico 0 P_nat).image (fun (r : ℕ) => (f ^ (r : ℤ)) v0) := by
    intro x hx
    have ⟨k, hk⟩ : ∃ k : ℤ, (f ^ k) v0 = x := (Finset.mem_filter.mp hx).2
    rw [← hk]
    apply Finset.mem_image.mpr
    let r := (k % P).toNat
    use r
    have h_mod_nonneg : 0 ≤ k % P := Int.emod_nonneg k (by omega)
    have hr_cast : (r : ℤ) = k % P := Int.toNat_of_nonneg h_mod_nonneg
    constructor
    · apply Finset.mem_Ico.mpr
      have h_lt : k % P < P := Int.emod_lt_of_pos k (by omega)
      omega
    · rw [hr_cast]
      exact (h_mod k).symm

  -- 9. Complete the Pigeonhole sandwich
  have h_S_card : S.card ≤ P_nat := by
    have h_card_Ico : (Finset.Ico 0 P_nat).card = P_nat := by simp
    calc
      S.card ≤ ((Finset.Ico 0 P_nat).image (fun (r : ℕ) => (f ^ (r : ℤ)) v0)).card := Finset.card_le_card h_S_sub
      _ ≤ (Finset.Ico 0 P_nat).card := Finset.card_image_le
      _ = P_nat := h_card_Ico

  have h_P_eq_m : P_nat = m := by
    have h1 : S.card = m := h_size
    omega

  -- 10. Conclude
  calc
    (f ^ (m : ℤ)) v0 = (f ^ P) v0 := by rw [← h_P_eq_m]
    _ = v0 := h_f_P

/-!
================================================================================
4. PURE ZMOD TOPOLOGY API (PHASE 1)
Purpose: Abstract all "betweenness" and "crossing" logic into pure number theory.
NO `Sym2`, NO `V`, NO Permutations allowed in this section.
================================================================================
-/

/-- Clockwise distance around a ZMod circle. -/
def zmodDist {n : ℕ} (a b : ZMod n) : ℕ := (b - a).val

/-- The Ultimate Weapon against ZMod cyclic inequalities.
    Unrolls circular distance into a pure linear if-then-else integer boundary. -/
lemma zmodDist_val_eq {n : ℕ} (h_n_pos : 0 < n) (a b : ZMod n) :
    zmodDist a b = if a.val ≤ b.val then b.val - a.val else b.val + n - a.val := by
  unfold zmodDist
  haveI : NeZero n := ⟨by omega⟩
  split_ifs with h
  · exact ZMod.val_sub h
  · push_neg at h
    let k := b.val + n - a.val
    have h_k_lt : k < n := by
      have h_a_lt : a.val < n := ZMod.val_lt a
      omega
    have h_cast : (k : ZMod n) = b - a := by
      have h_a_lt : a.val < n := ZMod.val_lt a
      have h_sub_le : a.val ≤ b.val + n := by omega
      have hk_eq : k = b.val + n - a.val := rfl
      rw [hk_eq, Nat.cast_sub h_sub_le]
      push_cast
      calc
        (b.val : ZMod n) + (n : ZMod n) - (a.val : ZMod n)
          = b + 0 - a := by simp
        _ = b - a := by ring
    calc
      (b - a).val = (k : ZMod n).val := by rw [← h_cast]
      _ = k % n := ZMod.val_natCast n k
      _ = k := Nat.mod_eq_of_lt h_k_lt

/-!
---
### ZMOD STEP ARITHMETIC TOOLBOX
Translates circular +1 / -1 steps into pure integer addition/subtraction.
---
-/

/-- Adding 1 to an Even ZMod integer strictly increments its raw value without wrapping. -/
lemma val_add_one_of_even {m : ℕ} [NeZero (2 * m)] (x : ZMod (2 * m)) (hx_even : x.val % 2 = 0) :
    (x + 1).val = x.val + 1 := by
  have h_lt : x.val + 1 < 2 * m := by
    -- The maximum possible value is 2m - 1 (which is odd).
    -- Since x is even, it cannot be the maximum value, so x + 1 cannot wrap.
    have := ZMod.val_lt x
    omega

  -- 1. Safely extract the definition of ZMod addition
  have h_add := ZMod.val_add x (1 : ZMod (2 * m))

  -- 2. Prove that "1" in ZMod (2*m) is just the integer 1
  have h_fact : 1 < 2 * m := by omega
  haveI : Fact (1 < 2 * m) := ⟨h_fact⟩
  have h_one : (1 : ZMod (2 * m)).val = 1 := by rw [ZMod.val_one]

  -- 3. Substitute the 1 into the addition formula
  rw [h_one] at h_add

  -- 4. The definition of ZMod addition includes a modulo.
  --    Since x.val + 1 < 2m, the modulo does nothing.
  calc
    (x + 1).val = (x.val + 1) % (2 * m) := h_add
    _ = x.val + 1 := Nat.mod_eq_of_lt h_lt

/-- Subtracting 1 from an Odd ZMod integer strictly decrements its raw value without wrapping. -/
lemma val_sub_one_of_odd {m : ℕ} [NeZero (2 * m)] (x : ZMod (2 * m)) (hx_odd : x.val % 2 = 1) :
    (x - 1).val = x.val - 1 := by
  have h_pos : 1 ≤ x.val := by
    -- Since x is odd, it cannot be 0. Therefore, subtracting 1 cannot underflow.
    omega
  have h_lt : x.val - 1 < 2 * m := by
    have := ZMod.val_lt x
    omega
  let k := x.val - 1
  have h_cast : (k : ZMod (2 * m)) = x - 1 := by
    have h_add : k + 1 = x.val := by omega

    -- Prove ↑k + 1 = x by showing their integer values match
    have h_eq : (k : ZMod (2 * m)) + 1 = x := by
      apply ZMod.val_injective
      have h_lt2 : k + 1 < 2 * m := by
        rw [h_add]
        exact ZMod.val_lt x

      -- Push the cast onto the addition to expose it to modulo arithmetic
      have h_cast_add : ((k + 1 : ℕ) : ZMod (2 * m)) = (k : ZMod (2 * m)) + 1 := by push_cast; rfl

      rw [← h_cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_lt2]
      exact h_add

    -- Use basic algebra to move the +1 over as a -1
    calc
      (k : ZMod (2 * m)) = (k : ZMod (2 * m)) + 1 - 1 := by ring
      _ = x - 1 := by rw [h_eq]
  calc
    (x - 1).val = (k : ZMod (2 * m)).val := by rw [← h_cast]
    _ = k % (2 * m) := ZMod.val_natCast (2 * m) k
    _ = x.val - 1 := Nat.mod_eq_of_lt h_lt

/-- Steps forward from an Odd index. Handles the wrap-around from 2m-1 to 0. -/
lemma val_add_one_of_odd {m : ℕ} [NeZero (2 * m)] (k : ZMod (2 * m)) (hk_odd : k.val % 2 = 1) :
    (k + 1).val % 2 = 0 ∧ (k + 1).val / 2 = (k.val + 1) / 2 % m := by

  -- 1. Establish the basic bounds for m and k
  have hm_pos : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    have : 2 * m = 0 := by omega
    exact NeZero.ne (2 * m) this

  -- Feed the "no degenerate ZMod 1" fact to the typeclass search
  have h_one_lt : 1 < 2 * m := by omega
  haveI : Fact (1 < 2 * m) := ⟨h_one_lt⟩

  have hk_lt := ZMod.val_lt k

  -- 2. Extract the native modulo addition rule from ZMod
  have h_add : (k + 1).val = (k.val + 1) % (2 * m) := by
    rw [ZMod.val_add, ZMod.val_one]

  -- 3. Case split on whether we are exactly at the 2m - 1 wrap-around boundary
  by_cases h_edge : k.val = 2 * m - 1

  · -- WRAP-AROUND CASE: k is exactly 2m - 1
    have h_val : (k + 1).val = 0 := by
      rw [h_add, h_edge]
      have : 2 * m - 1 + 1 = 2 * m := by omega
      rw [this, Nat.mod_self]

    constructor
    · -- Parity is Even
      rw [h_val]
    · -- Division wraps modulo m exactly to 0
      rw [h_val, h_edge]
      have h_zero : 0 / 2 = 0 := rfl
      rw [h_zero]
      have h_div : (2 * m - 1 + 1) / 2 = m := by omega
      rw [h_div, Nat.mod_self]

  · -- NORMAL CASE: k is safely below the boundary
    have h_val : (k + 1).val = k.val + 1 := by
      rw [h_add]
      have : k.val + 1 < 2 * m := by omega
      exact Nat.mod_eq_of_lt this

    constructor
    · -- Parity is Even (since k is Odd)
      rw [h_val]; omega
    · -- Division step is bounded strictly below m
      rw [h_val]
      have h_div_lt : (k.val + 1) / 2 < m := by omega
      exact (Nat.mod_eq_of_lt h_div_lt).symm

/-- Steps backward from an Even index. Handles the wrap-around from 0 to 2m-1. -/
lemma val_sub_one_of_even {m : ℕ} [NeZero (2 * m)] (k : ZMod (2 * m)) (hk_even : k.val % 2 = 0) :
    (k - 1).val % 2 = 1 := by

  -- 1. Establish the basic bounds for m
  have hm_pos : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    have : 2 * m = 0 := by omega
    exact NeZero.ne (2 * m) this

  -- Feed the "no degenerate ZMod 1" fact to the typeclass search
  have h_one_lt : 1 < 2 * m := by omega
  haveI : Fact (1 < 2 * m) := ⟨h_one_lt⟩

  -- 2. The Golden Trick: Relate (k - 1) to k using strictly positive addition
  have h_add : ((k - 1) + 1).val = ((k - 1).val + 1) % (2 * m) := by
    rw [ZMod.val_add, ZMod.val_one]

  have h_cancel : (k - 1) + 1 = k := by ring
  rw [h_cancel] at h_add

  -- h_add is now perfectly inverted: k.val = ((k - 1).val + 1) % (2 * m)
  have h_lt := ZMod.val_lt (k - 1)

  -- 3. Case split on the boundary
  by_cases h_edge : (k - 1).val = 2 * m - 1

  · -- WRAP-AROUND CASE: k - 1 is exactly 2m - 1
    rw [h_edge]
    omega

  · -- NORMAL CASE: k - 1 is safely below the boundary
    have h_mod : ((k - 1).val + 1) % (2 * m) = (k - 1).val + 1 := by
      have : (k - 1).val + 1 < 2 * m := by omega
      exact Nat.mod_eq_of_lt this

    rw [h_mod] at h_add
    -- We now have k.val = (k - 1).val + 1, and we know k.val is Even.
    -- Omega trivially finishes the parity parity calculation.
    omega

/-- Moving one step clockwise increases distance by 1, unless we wrap onto the start. -/
lemma zmodDist_add_one {m : ℕ} [NeZero (2 * m)] (a x : ZMod (2 * m)) (h_neq : x + 1 ≠ a) :
    zmodDist a (x + 1) = zmodDist a x + 1 := by
  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have h_ax := zmodDist_val_eq h_n_pos a x
  have h_ax1 := zmodDist_val_eq h_n_pos a (x + 1)

  have val_a := ZMod.val_lt a
  have val_x := ZMod.val_lt x
  have h_neq_val : (x + 1).val ≠ a.val := fun h => h_neq (ZMod.val_injective (2 * m) h)

  -- Explicitly link (x + 1).val to x.val for omega
  have h_add := ZMod.val_add x (1 : ZMod (2 * m))
  have h_fact : 1 < 2 * m := by omega
  haveI : Fact (1 < 2 * m) := ⟨h_fact⟩
  have h1 : (1 : ZMod (2 * m)).val = 1 := by rw [ZMod.val_one]
  rw [h1] at h_add

  -- Branch on whether the addition wraps around the circle
  by_cases h_wrap : x.val + 1 = 2 * m
  · -- Case 1: Wrap around to 0
    have h_x1_val : (x + 1).val = 0 := by rw [h_add, h_wrap, Nat.mod_self]
    rw [h_x1_val] at h_ax1 h_neq_val

    -- Inject the if/else logic into the goal, clear the clutter, and let omega feast
    rw [h_ax, h_ax1]
    clear h_ax h_ax1
    split_ifs <;> omega

  · -- Case 2: No wrap around
    have h_lt : x.val + 1 < 2 * m := by omega
    have h_x1_val : (x + 1).val = x.val + 1 := by rw [h_add, Nat.mod_eq_of_lt h_lt]
    rw [h_x1_val] at h_ax1 h_neq_val

    rw [h_ax, h_ax1]
    clear h_ax h_ax1
    split_ifs <;> omega


/-- Moving one step counter-clockwise decreases distance by 1, unless we start exactly at 'a'. -/
lemma zmodDist_sub_one {m : ℕ} [NeZero (2 * m)] (a x : ZMod (2 * m)) (h_neq : x ≠ a) :
    zmodDist a (x - 1) = zmodDist a x - 1 := by
  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have h_ax := zmodDist_val_eq h_n_pos a x
  have h_ax1 := zmodDist_val_eq h_n_pos a (x - 1)

  have val_a := ZMod.val_lt a
  have val_x := ZMod.val_lt x
  have h_neq_val : x.val ≠ a.val := fun h => h_neq (ZMod.val_injective (2 * m) h)

  -- Branch on whether the subtraction underflows below 0
  by_cases h_wrap : x.val = 0
  · -- Case 1: Wrap around to 2m - 1
    have h_x_eq_0 : x = 0 := by
      apply ZMod.val_injective
      -- The goal is now x.val = (0 : ZMod (2 * m)).val
      rw [ZMod.val_zero]
      exact h_wrap

    -- We construct the wrap-around value manually to avoid casting bugs
    let k := 2 * m - 1
    have h_cast : (k : ZMod (2 * m)) = x - 1 := by
      have h_eq : k + 1 = 2 * m := by omega
      have h_cast2 : ((k + 1 : ℕ) : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) := by rw [h_eq]
      rw [ZMod.natCast_self] at h_cast2
      push_cast at h_cast2
      calc
        (k : ZMod (2 * m)) = (k : ZMod (2 * m)) + 1 - 1 := by ring
        _ = 0 - 1 := by rw [h_cast2]
        _ = x - 1 := by rw [← h_x_eq_0]

    have h_lt : k < 2 * m := by omega
    have h_x1_val : (x - 1).val = 2 * m - 1 := by
      calc
        (x - 1).val = (k : ZMod (2 * m)).val := by rw [← h_cast]
        _ = k % (2 * m) := ZMod.val_natCast _ _
        _ = k := Nat.mod_eq_of_lt h_lt

    rw [h_x1_val] at h_ax1
    rw [h_wrap] at h_neq_val h_ax

    -- Inject the if/else logic into the goal, clear the clutter, and let omega feast
    rw [h_ax, h_ax1]
    clear h_ax h_ax1
    split_ifs <;> omega

  · -- Case 2: No wrap around (we can safely use ZMod.val_sub)
    have h_pos : 1 ≤ x.val := by omega
    have h_fact : 1 < 2 * m := by omega
    haveI : Fact (1 < 2 * m) := ⟨h_fact⟩
    have h1 : (1 : ZMod (2 * m)).val = 1 := by rw [ZMod.val_one]

    -- 1. Explicitly prove the inequality that val_sub demands
    have h_le : (1 : ZMod (2 * m)).val ≤ x.val := by
      rw [h1]
      exact h_pos

    -- 2. Hand ONLY the proof to val_sub so Lean infers x and 1 automatically
    have h_sub := ZMod.val_sub h_le
    rw [h1] at h_sub

    rw [h_sub] at h_ax1

    rw [h_ax, h_ax1]
    clear h_ax h_ax1
    split_ifs <;> omega

/-- Two distinct vertices with the same parity must have a cyclic distance > 1. -/
lemma zmodDist_gt_one_of_same_parity {m : ℕ} [NeZero (2 * m)] (a b : ZMod (2 * m))
    (h_same_parity : a.val % 2 = b.val % 2) (h_neq : a ≠ b) :
    1 < zmodDist a b := by
  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have h_dist := zmodDist_val_eq h_n_pos a b

  have val_a := ZMod.val_lt a
  have val_b := ZMod.val_lt b

  -- 1. If distance is 1, a and b must be adjacent, so their parities must differ
  have hd_neq_1 : zmodDist a b ≠ 1 := by
    intro h
    rw [h] at h_dist
    split_ifs at h_dist <;> omega

  -- 2. If distance is 0, a and b must be the exact same vertex
  have hd_neq_0 : zmodDist a b ≠ 0 := by
    intro h
    have h_eq : a.val = b.val := by
      rw [h] at h_dist
      split_ifs at h_dist <;> omega
    -- Use val_injective to turn value equality into ZMod equality
    exact h_neq (ZMod.val_injective _ h_eq)

  -- 3. Since distance cannot be 0 or 1, it must be > 1
  omega

/-- Core Topological Primitive: `x` lies strictly on the clockwise arc from `a` to `b`.
This entirely replaces nested if-then-else statements. -/
def Between {n : ℕ} (a x b : ZMod n) : Prop :=
  0 < zmodDist a x ∧ zmodDist a x < zmodDist a b

/-- Pure Algebraic Crossing: Two arcs strictly intersect. -/
def Crosses {n : ℕ} (a b c d : ZMod n) : Prop :=
  Between a c b ∧ Between b d a ∨
  Between a d b ∧ Between b c a

/-- Extracts the set of vertices strictly between a and b on the ZMod circle. -/
noncomputable def ZMod.Ioo {m : ℕ} [NeZero (2 * m)] (a b : ZMod (2 * m)) : Finset (ZMod (2 * m)) :=
  Finset.univ.filter (fun x => Between a x b)

/-- The Even vertices trapped inside an arc. -/
noncomputable def ZMod.Ioo_Even {m : ℕ} [NeZero (2 * m)] (a b : ZMod (2 * m)) : Finset (ZMod (2 * m)) :=
  (ZMod.Ioo a b).filter (fun x => x.val % 2 = 0)

/-- The Odd vertices trapped inside an arc. -/
noncomputable def ZMod.Ioo_Odd {m : ℕ} [NeZero (2 * m)] (a b : ZMod (2 * m)) : Finset (ZMod (2 * m)) :=
  (ZMod.Ioo a b).filter (fun x => x.val % 2 = 1)

/-- Extracts the globally shortest chord from a perfect matching. -/
lemma exists_global_shortest_chord {m : ℕ} [NeZero (2 * m)]
    (chords : Finset (ZMod (2 * m) × ZMod (2 * m)))
    (h_match : ∀ x : ZMod (2 * m), ∃! c ∈ chords, x = c.1 ∨ x = c.2) :
    ∃ c_min ∈ chords, ∀ c ∈ chords,
      min (zmodDist c_min.1 c_min.2) (zmodDist c_min.2 c_min.1) ≤
      min (zmodDist c.1 c.2) (zmodDist c.2 c.1) := by

  -- We know chords is nonempty because x = 0 must be matched
  rcases h_match 0 with ⟨c_ex, ⟨hc_ex_in, _⟩, _⟩
  have h_nonempty : chords.Nonempty := ⟨c_ex, hc_ex_in⟩

  -- Map to lengths and extract the minimum
  let len := fun (c : ZMod (2 * m) × ZMod (2 * m)) => min (zmodDist c.1 c.2) (zmodDist c.2 c.1)
  let lengths := chords.image len
  have h_lengths_nonempty : lengths.Nonempty := Finset.Nonempty.image h_nonempty len

  have h_min_in : lengths.min' h_lengths_nonempty ∈ lengths := Finset.min'_mem lengths h_lengths_nonempty
  rcases Finset.mem_image.mp h_min_in with ⟨c_min, hc_min_in, hc_min_eq⟩

  use c_min
  refine ⟨hc_min_in, ?_⟩
  intro c hc
  have h_len_in : len c ∈ lengths := Finset.mem_image_of_mem len hc
  have h_le := Finset.min'_le lengths (len c) h_len_in
  rwa [← hc_min_eq] at h_le

/-- Helper 1: If x is trapped in arc a->b, and chord (x,y) is long, y is in b->a -/
lemma between_b_y_a_of_length_ge {m : ℕ} [NeZero (2 * m)] (a b x y : ZMod (2 * m))
    (hx_bet : Between a x b)
    (h_len1 : zmodDist a b ≤ zmodDist x y)
    (h_len2 : zmodDist a b ≤ zmodDist y x) :
    Between b y a := by
  unfold Between at hx_bet ⊢
  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have hab := zmodDist_val_eq h_n_pos a b
  have hba := zmodDist_val_eq h_n_pos b a
  have hax := zmodDist_val_eq h_n_pos a x
  have hby := zmodDist_val_eq h_n_pos b y
  have hxy := zmodDist_val_eq h_n_pos x y
  have hyx := zmodDist_val_eq h_n_pos y x
  have va := ZMod.val_lt a; have vb := ZMod.val_lt b; have vx := ZMod.val_lt x; have vy := ZMod.val_lt y
  simp only [hab, hba, hax, hby, hxy, hyx] at hx_bet h_len1 h_len2 ⊢
  split_ifs at hx_bet h_len1 h_len2 ⊢ <;> omega

/-- Helper 2: Cyclic permutation of Between (Left side) -/
lemma between_y_a_x_of_cross {m : ℕ} [NeZero (2 * m)] (a b x y : ZMod (2 * m))
    (hx : Between a x b) (hy : Between b y a) : Between y a x := by
  unfold Between at hx hy ⊢
  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have hab := zmodDist_val_eq h_n_pos a b
  have hba := zmodDist_val_eq h_n_pos b a
  have hax := zmodDist_val_eq h_n_pos a x
  have hby := zmodDist_val_eq h_n_pos b y
  have hya := zmodDist_val_eq h_n_pos y a
  have hyx := zmodDist_val_eq h_n_pos y x
  have va := ZMod.val_lt a; have vb := ZMod.val_lt b; have vx := ZMod.val_lt x; have vy := ZMod.val_lt y
  simp only [hab, hba, hax, hby, hya, hyx] at hx hy ⊢
  split_ifs at hx hy ⊢ <;> omega

/-- Helper 3: Cyclic permutation of Between (Right side) -/
lemma between_x_b_y_of_cross {m : ℕ} [NeZero (2 * m)] (a b x y : ZMod (2 * m))
    (hx : Between a x b) (hy : Between b y a) : Between x b y := by
  unfold Between at hx hy ⊢
  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have hab := zmodDist_val_eq h_n_pos a b
  have hba := zmodDist_val_eq h_n_pos b a
  have hax := zmodDist_val_eq h_n_pos a x
  have hby := zmodDist_val_eq h_n_pos b y
  have hxb := zmodDist_val_eq h_n_pos x b
  have hxy := zmodDist_val_eq h_n_pos x y
  have va := ZMod.val_lt a; have vb := ZMod.val_lt b; have vx := ZMod.val_lt x; have vy := ZMod.val_lt y
  simp only [hab, hba, hax, hby, hxb, hxy] at hx hy ⊢
  split_ifs at hx hy ⊢ <;> omega

/-- PURE ALGEBRAIC PIGEONHOLE: If no cross-color chords exist, there must exist
    a MonoColor 0 and a MonoColor 1 chord that cross. -/
lemma mono_chords_force_crossing_zmod {m : ℕ} (h_m_ge_3 : m ≥ 3)
    (chords : Finset (ZMod (2 * m) × ZMod (2 * m)))
    (h_no_cross_color : ∀ c ∈ chords, c.1.val % 2 = c.2.val % 2)
    (h_no_loops : ∀ c ∈ chords, c.1 ≠ c.2)
    (h_match : ∀ x : ZMod (2 * m), ∃! c ∈ chords, x = c.1 ∨ x = c.2) :
    ∃ c1 ∈ chords, ∃ c2 ∈ chords,
      (c1.1.val % 2 = 0) ∧ (c2.1.val % 2 = 1) ∧
      Crosses c1.1 c1.2 c2.1 c2.2 := by

  haveI : NeZero (2 * m) := ⟨by omega⟩
  have h_n_pos : 0 < 2 * m := by omega

  -- 1. Assume for contradiction that no cross-color chords cross.
  by_contra h_contra
  push_neg at h_contra

  -- 2. Extract the globally shortest chord in the entire graph.
  obtain ⟨c_min, hc_min_in, hc_min_shortest⟩ :=
    exists_global_shortest_chord chords h_match

  -- 3. Orient c_min to explicitly find the shortest directional arc (a -> b).
  let a := if zmodDist c_min.1 c_min.2 ≤ zmodDist c_min.2 c_min.1 then c_min.1 else c_min.2
  let b := if zmodDist c_min.1 c_min.2 ≤ zmodDist c_min.2 c_min.1 then c_min.2 else c_min.1
  have h_min_dist : zmodDist a b = min (zmodDist c_min.1 c_min.2) (zmodDist c_min.2 c_min.1) := by
    dsimp [a, b]
    split_ifs with h
    · -- Flip min X Y = X to X = min X Y
      exact (min_eq_left h).symm
    · -- The 'if' condition failed, so the reverse inequality must be true
      have h_reverse_le : zmodDist c_min.2 c_min.1 ≤ zmodDist c_min.1 c_min.2 := by omega
      -- Flip min X Y = Y to Y = min X Y
      exact (min_eq_right h_reverse_le).symm

  have h_same_parity : a.val % 2 = b.val % 2 := by
    have h_orig := h_no_cross_color c_min hc_min_in
    dsimp [a, b]; split_ifs <;> omega

  have h_neq : a ≠ b := by
    have h_loop := h_no_loops c_min hc_min_in
    dsimp [a, b]
    split_ifs
    · -- Case 1: condition is true. a is c_min.1, b is c_min.2
      intro h_eq
      exact h_loop h_eq
    · -- Case 2: condition is false. a is c_min.2, b is c_min.1
      intro h_eq
      exact h_loop h_eq.symm

  -- 4. Because they have the same parity, the distance is > 1.
  have h_dist_gt_1 : 1 < zmodDist a b := zmodDist_gt_one_of_same_parity a b h_same_parity h_neq

  -- 5. Therefore, the vertex (a + 1) is strictly trapped inside the arc!
  let x := a + 1
  have h_ax : zmodDist a x = 1 := by
    unfold zmodDist
    have h_sub : x - a = 1 := by
      -- Expose the 'let' binding directly to the algebraic simplifier
      change a + 1 - a = 1
      ring
    -- Satisfy the ZMod.val_one requirement that 1 < 2*m
    haveI : Fact (1 < 2 * m) := ⟨by omega⟩
    rw [h_sub, ZMod.val_one]

  have hx_between : Between a x b := by
    unfold Between
    rw [h_ax]
    exact ⟨by omega, h_dist_gt_1⟩

  -- 6. x must be matched to some vertex y by a chord c_x.
  rcases h_match x with ⟨c_x, ⟨hc_x_in, hc_x_eq⟩, _⟩
  let y := if x = c_x.1 then c_x.2 else c_x.1

  -- 7. Because c_min is the GLOBALLY shortest chord, c_x must be longer.
  have h_cx_min : min (zmodDist x y) (zmodDist y x) = min (zmodDist c_x.1 c_x.2) (zmodDist c_x.2 c_x.1) := by
    dsimp [y]
    split_ifs with h
    · -- Case 1: x = c_x.1 (which means y = c_x.2)
      -- Substitute x with c_x.1 to make the sides identical
      rw [h]
    · -- Case 2: x ≠ c_x.1, so x = c_x.2 (which means y = c_x.1)
      have h2 : x = c_x.2 := by rcases hc_x_eq with h_1 | h_2; contradiction; exact h_2
      -- Substitute x with c_x.2
      rw [h2]
      -- The LHS and RHS are now just flipped. `min_comm` safely closes it.
      exact min_comm _ _

  have h_len_bound : zmodDist a b ≤ zmodDist x y ∧ zmodDist a b ≤ zmodDist y x := by
    have h_le := hc_min_shortest c_x hc_x_in
    rw [← h_min_dist, ← h_cx_min] at h_le
    exact ⟨le_trans h_le (min_le_left _ _), le_trans h_le (min_le_right _ _)⟩

  -- 8. Trigger the Geometric Helper Sledgehammers!
  have hy_between : Between b y a :=
    between_b_y_a_of_length_ge a b x y hx_between h_len_bound.1 h_len_bound.2

  have h_cross_abxy : Crosses a b x y := Or.inl ⟨hx_between, hy_between⟩

  have h_ya_x : Between y a x := between_y_a_x_of_cross a b x y hx_between hy_between
  have h_xb_y : Between x b y := between_x_b_y_of_cross a b x y hx_between hy_between
  have h_cross_xyab : Crosses x y a b := Or.inr ⟨h_xb_y, h_ya_x⟩

  -- 9. Map the crossing logically back to the parent chords.
  have hc_symm1 : ∀ (u v w z : ZMod (2 * m)), Crosses u v w z ↔ Crosses v u w z := by
    intro u v w z; unfold Crosses; tauto
  have hc_symm2 : ∀ (u v w z : ZMod (2 * m)), Crosses u v w z ↔ Crosses u v z w := by
    intro u v w z; unfold Crosses; tauto

  have h_cross_cmin_cx : Crosses c_min.1 c_min.2 c_x.1 c_x.2 := by
    have h1 : Crosses c_min.1 c_min.2 x y := by
      dsimp [a, b] at h_cross_abxy
      split_ifs at h_cross_abxy
      · exact h_cross_abxy
      · exact (hc_symm1 _ _ _ _).mp h_cross_abxy

    -- Split the 'if' condition (x = c_x.1) BEFORE replacing x
    dsimp [y] at h1
    split_ifs at h1 with hx
    · -- Case 1: x = c_x.1
      rw [hx] at h1
      exact h1
    · -- Case 2: x ≠ c_x.1 (which forces x = c_x.2)
      have hx2 : x = c_x.2 := by rcases hc_x_eq with h | h; contradiction; exact h
      rw [hx2] at h1
      exact (hc_symm2 _ _ _ _).mp h1

  have h_cross_cx_cmin : Crosses c_x.1 c_x.2 c_min.1 c_min.2 := by
    have h1 : Crosses x y c_min.1 c_min.2 := by
      dsimp [a, b] at h_cross_xyab
      split_ifs at h_cross_xyab
      · exact h_cross_xyab
      · exact (hc_symm2 _ _ _ _).mp h_cross_xyab

    -- Split the 'if' condition (x = c_x.1) BEFORE replacing x
    dsimp [y] at h1
    split_ifs at h1 with hx
    · -- Case 1: x = c_x.1
      rw [hx] at h1
      exact h1
    · -- Case 2: x ≠ c_x.1 (which forces x = c_x.2)
      have hx2 : x = c_x.2 := by rcases hc_x_eq with h | h; contradiction; exact h
      rw [hx2] at h1
      exact (hc_symm1 _ _ _ _).mp h1

  -- 10. Feed the contradiction to our initial assumption.
  have ha_eq_cmin : a.val % 2 = c_min.1.val % 2 := by
    have h_cmin_same := h_no_cross_color c_min hc_min_in
    dsimp [a]
    split_ifs
    · rfl
    · exact h_cmin_same.symm

  -- The trapped vertex x is one step away from a, so its parity is opposite to a
  have h_x_parity_neq : x.val % 2 ≠ a.val % 2 := by
    have hax := zmodDist_val_eq h_n_pos a x
    rw [h_ax] at hax
    have h_2m_even : (2 * m) % 2 = 0 := by omega
    split_ifs at hax <;> omega

  have hx_eq_cx : x.val % 2 = c_x.1.val % 2 := by
    rcases hc_x_eq with h | h
    · rw [h]
    · rw [h, h_no_cross_color c_x hc_x_in]

  by_cases h_cmin_even : c_min.1.val % 2 = 0
  · have hcx_odd : c_x.1.val % 2 = 1 := by
      -- Only rewrite the goal, leave h_cmin_even alone!
      rw [← hx_eq_cx]
      omega
    exact h_contra c_min hc_min_in c_x hc_x_in h_cmin_even hcx_odd h_cross_cmin_cx
  · have h_cmin_odd : c_min.1.val % 2 = 1 := by omega
    have hcx_even : c_x.1.val % 2 = 0 := by
      -- Only rewrite the goal, leave h_cmin_odd alone!
      rw [← hx_eq_cx]
      omega
    exact h_contra c_x hc_x_in c_min hc_min_in hcx_even h_cmin_odd h_cross_cx_cmin

/-- If x is strictly between a and b, and x + 1 doesn't hit the upper boundary b,
    then x + 1 is also strictly between a and b. -/
lemma between_add_one_of_neq {m : ℕ} [NeZero (2 * m)] (a b x : ZMod (2 * m))
    (hx_bet : Between a x b) (h_neq : x + 1 ≠ b) :
    Between a (x + 1) b := by

  unfold Between at hx_bet ⊢

  -- 1. Extract the raw ZMod integer formulas
  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have hax := zmodDist_val_eq h_n_pos a x
  have hab := zmodDist_val_eq h_n_pos a b
  have hax1 := zmodDist_val_eq h_n_pos a (x + 1)

  -- 2. Extract upper bounds for omega
  have val_a := ZMod.val_lt a
  have val_b := ZMod.val_lt b
  have val_x := ZMod.val_lt x

  -- 3. Translate the inequality hypothesis to raw values
  have h_neq_val : (x + 1).val ≠ b.val := fun h => h_neq (ZMod.val_injective (2 * m) h)

  -- 4. Expose the ZMod addition
  have h_add := ZMod.val_add x (1 : ZMod (2 * m))
  haveI : Fact (1 < 2 * m) := ⟨by omega⟩
  have h1 : (1 : ZMod (2 * m)).val = 1 := by rw [ZMod.val_one]
  rw [h1] at h_add

  -- 5. Branch on whether x + 1 wraps around the ZMod circle
  by_cases h_wrap : x.val + 1 = 2 * m

  · -- Case A: Wrap around to 0
    have h_x1_val : (x + 1).val = 0 := by rw [h_add, h_wrap, Nat.mod_self]
    rw [h_x1_val] at hax1 h_neq_val

    -- Inject the if/else logic into the goal, clear the clutter, and let omega feast
    simp only [hax, hab, hax1] at hx_bet ⊢
    clear hax hab hax1
    split_ifs at hx_bet ⊢ <;> omega

  · -- Case B: No wrap around
    have h_lt : x.val + 1 < 2 * m := by omega
    have h_x1_val : (x + 1).val = x.val + 1 := by rw [h_add, Nat.mod_eq_of_lt h_lt]
    rw [h_x1_val] at hax1 h_neq_val

    -- Inject the if/else logic into the goal, clear the clutter, and let omega feast
    simp only [hax, hab, hax1] at hx_bet ⊢
    clear hax hab hax1
    split_ifs at hx_bet ⊢ <;> omega

/-- If x is strictly between a and b, and x - 1 doesn't hit the lower boundary a,
    then x - 1 is also strictly between a and b. -/
lemma between_sub_one_of_neq {m : ℕ} [NeZero (2 * m)] (a b x : ZMod (2 * m))
    (hx_bet : Between a x b) (h_neq : x - 1 ≠ a) :
    Between a (x - 1) b := by

  unfold Between at hx_bet ⊢

  have h_n_pos : 0 < 2 * m := NeZero.pos (2 * m)
  have hax := zmodDist_val_eq h_n_pos a x
  have hab := zmodDist_val_eq h_n_pos a b
  have hax1 := zmodDist_val_eq h_n_pos a (x - 1)

  have val_a := ZMod.val_lt a
  have val_b := ZMod.val_lt b
  have val_x := ZMod.val_lt x

  have h_neq_val : (x - 1).val ≠ a.val := fun h => h_neq (ZMod.val_injective (2 * m) h)

  by_cases h_wrap : x.val = 0

  · -- Case A: Underflow wrap around to 2m - 1
    have h_x_eq_0 : x = 0 := by
      apply ZMod.val_injective
      rw [ZMod.val_zero]
      exact h_wrap

    let k := 2 * m - 1
    have h_cast : (k : ZMod (2 * m)) = x - 1 := by
      have h_eq : k + 1 = 2 * m := by omega
      have h_cast2 : ((k + 1 : ℕ) : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) := by rw [h_eq]
      rw [ZMod.natCast_self] at h_cast2
      push_cast at h_cast2
      calc
        (k : ZMod (2 * m)) = (k : ZMod (2 * m)) + 1 - 1 := by ring
        _ = 0 - 1 := by rw [h_cast2]
        _ = x - 1 := by rw [← h_x_eq_0]

    have h_lt : k < 2 * m := by omega
    have h_x1_val : (x - 1).val = 2 * m - 1 := by
      calc
        (x - 1).val = (k : ZMod (2 * m)).val := by rw [← h_cast]
        _ = k % (2 * m) := ZMod.val_natCast _ _
        _ = k := Nat.mod_eq_of_lt h_lt

    rw [h_x1_val] at hax1 h_neq_val
    rw [h_wrap] at hax

    -- Inject the if/else logic into the goal, clear the clutter, and let omega feast
    simp only [hax, hab, hax1] at hx_bet ⊢
    clear hax hab hax1
    split_ifs at hx_bet ⊢ <;> omega

  · -- Case B: No wrap around (safe subtraction)
    have h_pos : 1 ≤ x.val := by omega
    haveI : Fact (1 < 2 * m) := ⟨by omega⟩
    have h1 : (1 : ZMod (2 * m)).val = 1 := by rw [ZMod.val_one]
    have h_le : (1 : ZMod (2 * m)).val ≤ x.val := by rw [h1]; exact h_pos

    have h_sub := ZMod.val_sub h_le
    rw [h1] at h_sub
    rw [h_sub] at hax1 h_neq_val

    -- Inject the if/else logic into the goal, clear the clutter, and let omega feast
    simp only [hax, hab, hax1] at hx_bet ⊢
    clear hax hab hax1
    split_ifs at hx_bet ⊢ <;> omega
/-!
================================================================================
5. THE AIRLOCK & MATCHABLE ARCS API (PHASE 2)
Purpose: Bridge the Permutation engine to the ZMod engine exactly once.
================================================================================
-/

/-- A geometric mapping predicate: ensures every edge in the matching corresponds
    strictly to a one-step arc `(k, k+1)` on the ZMod circle, anchored at a specific parity (color). -/
def ValidMapM {n : ℕ} [NeZero n] (M : Finset (Sym2 V)) (equiv : V ≃ ZMod n) (color : ℕ) : Prop :=
  ∀ u v, Sym2.mk (u, v) ∈ M ↔ ∃ k : ZMod n, k.val % 2 = color ∧
    ((equiv u = k ∧ equiv v = k + 1) ∨
     (equiv u = k + 1 ∧ equiv v = k))

/-- THE AIRLOCK: A pure bijection that maps alternating edges natively to ZMod +-1. -/
def HamiltonianZModEquiv (M1 M2 : Finset (Sym2 V)) (n : ℕ) [NeZero n] : Type _ :=
  { e : V ≃ ZMod n //
    Fintype.card V = n ∧
    Even n ∧
    ValidMapM M1 e 0 ∧
    ValidMapM M2 e 1 }

-- We manually define the accessors to allow using `H.equiv`, `H.hV`, etc.
namespace HamiltonianZModEquiv

noncomputable def equiv {M1 M2 : Finset (Sym2 V)} {n : ℕ} [NeZero n]
    (H : HamiltonianZModEquiv M1 M2 n) : V ≃ ZMod n := H.val

omit [DecidableEq V] in
lemma hV {M1 M2 : Finset (Sym2 V)} {n : ℕ} [NeZero n]
    (H : HamiltonianZModEquiv M1 M2 n) : Fintype.card V = n := H.property.1

omit [DecidableEq V] in
lemma h_even {M1 M2 : Finset (Sym2 V)} {n : ℕ} [NeZero n]
    (H : HamiltonianZModEquiv M1 M2 n) : Even n := H.property.2.1

omit [DecidableEq V] in
lemma map_M1 {M1 M2 : Finset (Sym2 V)} {n : ℕ} [NeZero n]
    (H : HamiltonianZModEquiv M1 M2 n) : ValidMapM M1 H.val 0 := H.property.2.2.1

omit [DecidableEq V] in
lemma map_M2 {M1 M2 : Finset (Sym2 V)} {n : ℕ} [NeZero n]
    (H : HamiltonianZModEquiv M1 M2 n) : ValidMapM M2 H.val 1 := H.property.2.2.2

end HamiltonianZModEquiv


/-- Builds the explicit mapping from ZMod (2*m) back to V by walking the alternating path. -/
noncomputable def walkHamiltonian {m : ℕ} [NeZero (2 * m)]
    (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (start : V) (k : ZMod (2 * m)) : V :=
  -- If k is Even, we apply the DoubleJump (M2 ∘ M1) exactly k/2 times to the start.
  -- If k is Odd, we apply the DoubleJump (k-1)/2 times, and then take one final M1 step.
  if k.val % 2 = 0 then
    ((doubleJump M1 M2 hM1 hM2) ^ (k.val / 2)) start
  else
    matchingEquiv M1 hM1 (((doubleJump M1 M2 hM1 hM2) ^ (k.val / 2)) start)

omit [DecidableEq V] in
/-- Because the orbit spans the entire graph, walking the cycle covers every vertex.
    (Relies on `doubleJump_orbit_period` to handle the modulo wrapping.) -/
lemma walkHamiltonian_surjective {m : ℕ} [NeZero (2 * m)]
    (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (start : V) (hV_size : Fintype.card V = 2 * m) :
    Function.Surjective (walkHamiltonian (m := m) M1 M2 hM1 hM2 start) := by
  intro v
  let f := doubleJump M1 M2 hM1 hM2
  let M1' := matchingEquiv M1 hM1

  -- 1. Extract the cyclic period properties of the graph
  have h_period := doubleJump_orbit_period M1 M2 hM1 hM2 h_ham start m hV_size
  have h_mul := perm_period_mul f start m h_period
  have h_mod := perm_period_mod f start m h_mul

  have hm_pos : 0 < m := by
    have h2m : 0 < 2 * m := NeZero.pos (2 * m)
    omega

  -- 2. Branch on the Hamiltonian property: v is in either the Even or Odd half-orbit
  cases h_ham start v with

  | inl h_even =>
    -- Case 1: SameCycle start v (Even cyclic distance)
    rcases h_even with ⟨j, hj⟩

    -- Map the raw integer distance `j` strictly into the positive range [0, m)
    have h_mod_nonneg : 0 ≤ j % (m : ℤ) := Int.emod_nonneg j (by omega)
    let r := (j % (m : ℤ)).toNat
    have hr_cast : (r : ℤ) = j % (m : ℤ) := Int.toNat_of_nonneg h_mod_nonneg
    have hr_lt : r < m := by
      have h_lt_int : j % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos j (by omega)
      omega

    -- Build the even ZMod coordinate
    let k_val := 2 * r
    have hk_lt : k_val < 2 * m := by omega
    let k : ZMod (2 * m) := k_val
    use k

    -- Expose the integer traits of k for omega
    have hk_val_eq : k.val = k_val := by
      -- k is cast from a Nat, so its value requires the natCast lemma
      have h_cast : k.val = k_val % (2 * m) := ZMod.val_natCast (2 * m) k_val
      rw [h_cast]
      exact Nat.mod_eq_of_lt hk_lt

    have hk_even : k.val % 2 = 0 := by rw [hk_val_eq]; omega
    have hk_div : k.val / 2 = r := by rw [hk_val_eq]; omega

    -- Execute the walk!
    unfold walkHamiltonian
    rw [if_pos hk_even]

    calc
      (f ^ (k.val / 2)) start = (f ^ r) start := by rw [hk_div]
      _ = (f ^ (r : ℤ)) start := rfl
      _ = (f ^ (j % (m : ℤ))) start := by rw [hr_cast]
      _ = (f ^ j) start := (h_mod j).symm
      _ = v := hj

  | inr h_odd =>
    -- Case 2: SameCycle (M1' start) v (Odd cyclic distance)
    rcases h_odd with ⟨j, hj⟩

    -- Because we start with M1', we walk BACKWARDS algebraically. Let j_neg = -j
    let j_neg := -j
    have h_mod_nonneg : 0 ≤ j_neg % (m : ℤ) := Int.emod_nonneg j_neg (by omega)
    let r := (j_neg % (m : ℤ)).toNat
    have hr_cast : (r : ℤ) = j_neg % (m : ℤ) := Int.toNat_of_nonneg h_mod_nonneg
    have hr_lt : r < m := by
      have h_lt_int : j_neg % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos j_neg (by omega)
      omega

    -- Build the odd ZMod coordinate
    let k_val := 2 * r + 1
    have hk_lt : k_val < 2 * m := by omega
    let k : ZMod (2 * m) := k_val
    use k

    -- Expose the integer traits of k for omega
    have hk_val_eq : k.val = k_val := by
      -- k is cast from a Nat, so its value requires the natCast lemma
      have h_cast : k.val = k_val % (2 * m) := ZMod.val_natCast (2 * m) k_val
      rw [h_cast]
      exact Nat.mod_eq_of_lt hk_lt

    have hk_odd : k.val % 2 = 1 := by rw [hk_val_eq]; omega
    have hk_not_even : ¬(k.val % 2 = 0) := by rw [hk_val_eq]; omega
    have hk_div : k.val / 2 = r := by rw [hk_val_eq]; omega

    -- Unfold the odd walk (which triggers the else branch)
    unfold walkHamiltonian
    rw [if_neg hk_not_even]

    -- Setup the Semiconjugation algebraic identities
    have h_sq1 : M1' * M1' = 1 := by ext x; exact matchingEquiv_involution M1 hM1 x
    have h_sq2 : (matchingEquiv M2 hM2) * (matchingEquiv M2 hM2) = 1 := by ext x; exact matchingEquiv_involution M2 hM2 x
    have h_inv1 : M1' = M1'⁻¹ := eq_inv_of_mul_eq_one_left h_sq1
    have h_inv2 : (matchingEquiv M2 hM2) = (matchingEquiv M2 hM2)⁻¹ := eq_inv_of_mul_eq_one_left h_sq2

    have h_semi : SemiconjBy M1' f f⁻¹ := by
      change M1' * ((matchingEquiv M2 hM2) * M1') = ((matchingEquiv M2 hM2) * M1')⁻¹ * M1'
      rw [mul_inv_rev, ← h_inv1, ← h_inv2, mul_assoc]

    -- Push the permutation safely across the exponent
    have h_semi_j := SemiconjBy.zpow_right h_semi j_neg
    have h_comm : M1' ((f ^ j_neg) start) = (f ^ j) (M1' start) := by
      calc
        M1' ((f ^ j_neg) start) = (M1' * f ^ j_neg) start := rfl
        _ = ((f⁻¹ ^ j_neg) * M1') start := by rw [h_semi_j.eq]
        _ = (f⁻¹ ^ j_neg) (M1' start) := rfl
        -- Steal the identical simp strategy you used in odd_alternating_walk_impossible!
        _ = (f ^ (-j_neg)) (M1' start) := by simp only [inv_zpow, zpow_neg]
        _ = (f ^ j) (M1' start) := by
          have h_neg_neg : -j_neg = j := by omega
          rw [h_neg_neg]

    -- Execute the walk!
    calc
      M1' ((f ^ (k.val / 2)) start) = M1' ((f ^ r) start) := by rw [hk_div]
      _ = M1' ((f ^ (r : ℤ)) start) := rfl
      _ = M1' ((f ^ (j_neg % (m : ℤ))) start) := by rw [hr_cast]
      _ = M1' ((f ^ j_neg) start) := by rw [← h_mod j_neg]
      _ = (f ^ j) (M1' start) := h_comm
      _ = v := hj

omit [DecidableEq V] in
/-- Because V and ZMod (2*m) have the same finite cardinality, surjectivity natively implies bijectivity. -/
lemma walkHamiltonian_bijective {m : ℕ} [NeZero (2 * m)]
    (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (start : V)
    (hV_size : Fintype.card V = 2 * m) :
    Function.Bijective (walkHamiltonian (m := m) M1 M2 hM1 hM2 start) := by

  -- Apply Mathlib's native finite bijectivity theorem
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor

  · -- 1. Prove it is surjective (using our stub)
    exact walkHamiltonian_surjective M1 M2 hM1 hM2 h_ham start hV_size

  · -- 2. Prove the sizes of the two domains match
    -- Lean knows ZMod (2*m) has size 2*m, so we just rewrite and plug in our hV_size hypothesis
    rw [ZMod.card, hV_size]

/-- The core Equivalence constructor.
    Stitches the bijective walk into a formal Lean Equiv, and flips it to map V to ZMod. -/
noncomputable def buildHamiltonianEquiv {m : ℕ} [NeZero (2 * m)]
    (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (start : V) (hV_size : Fintype.card V = 2 * m) :
    V ≃ ZMod (2 * m) :=

  -- 1. Build the forward mapping: ZMod (2 * m) ≃ V
  let forward_equiv := Equiv.ofBijective
    (walkHamiltonian (m := m) M1 M2 hM1 hM2 start)
    (walkHamiltonian_bijective (m := m) M1 M2 hM1 hM2 h_ham start hV_size)

  -- 2. Flip it to match our required signature: V ≃ ZMod (2 * m)
  forward_equiv.symm

omit [DecidableEq V] in
/-- Helper: Proves the constructed Hamiltonian equivalence maps M1 to Even ZMod edges. -/
lemma buildHamiltonianEquiv_valid_M1 {m : ℕ} [NeZero (2 * m)]
    (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (start : V) (hV_size : Fintype.card V = 2 * m) :
    ValidMapM M1 (buildHamiltonianEquiv M1 M2 hM1 hM2 h_ham start hV_size) 0 := by

  unfold ValidMapM
  intro u v

  -- 1. Setup the Bijection Mappings
  let f := walkHamiltonian (m := m) M1 M2 hM1 hM2 start
  let equiv := buildHamiltonianEquiv M1 M2 hM1 hM2 h_ham start hV_size

  -- Extract the definitive identities of the Equiv
  have h_equiv_f : ∀ k, equiv (f k) = k := by
    intro k
    exact Equiv.apply_symm_apply equiv k

  have h_f_equiv : ∀ x, f (equiv x) = x := by
    intro x
    exact Equiv.symm_apply_apply equiv x

  -- 2. Prove the Core Alternating Step: Walking from an Even to Odd index applies M1
  have h_walk_even : ∀ k : ZMod (2 * m), k.val % 2 = 0 → f (k + 1) = matchingEquiv M1 hM1 (f k) := by
    intro k hk_even
    have hk1_val : (k + 1).val = k.val + 1 := val_add_one_of_even k hk_even
    have hk1_odd : (k + 1).val % 2 = 1 := by rw [hk1_val]; omega
    have h_div : (k + 1).val / 2 = k.val / 2 := by rw [hk1_val]; omega
    have h_not_even : ¬((k + 1).val % 2 = 0) := by rw [hk1_val]; omega

    -- Expose the walk structure for k
    have h_fk : f k = (doubleJump M1 M2 hM1 hM2 ^ (k.val / 2)) start := by
      have h_expand : f k = walkHamiltonian (m := m) M1 M2 hM1 hM2 start k := rfl
      rw [h_expand]
      unfold walkHamiltonian
      rw [if_pos hk_even]

    -- Expose the walk structure for k + 1
    have h_fk1 : f (k + 1) = matchingEquiv M1 hM1 ((doubleJump M1 M2 hM1 hM2 ^ ((k + 1).val / 2)) start) := by
      have h_expand : f (k + 1) = walkHamiltonian (m := m) M1 M2 hM1 hM2 start (k + 1) := rfl
      rw [h_expand]
      unfold walkHamiltonian
      rw [if_neg h_not_even]

    -- Lock the equality
    rw [h_fk1, h_div, ← h_fk]

  constructor

  · -- FORWARD DIRECTION: Sym2.mk (u, v) ∈ M1 → ∃ k...
    intro h_in_M1

    -- Establish the unique matching partner to prevent geometric ambiguity
    have h_partner_u : Sym2.mk (u, matchingEquiv M1 hM1 u) ∈ M1 := matchingEquiv_is_edge M1 hM1 u
    have h_uniq_u := hM1.1 u (Finset.mem_univ u)
    rcases h_uniq_u with ⟨e_match, he_prop, he_uniq⟩
    have h1 : Sym2.mk (u, v) = e_match := he_uniq (Sym2.mk (u, v)) ⟨h_in_M1, mem_mk_left_sym2 u v⟩
    have h2 : Sym2.mk (u, matchingEquiv M1 hM1 u) = e_match := he_uniq _ ⟨h_partner_u, mem_mk_left_sym2 u _⟩
    have h_eq_edges : Sym2.mk (u, v) = Sym2.mk (u, matchingEquiv M1 hM1 u) := by rw [h1, h2]

    have h_v_eq : v = matchingEquiv M1 hM1 u := by
      have h_cases := (mk_eq_mk_iff_sym2 u v u (matchingEquiv M1 hM1 u)).mp h_eq_edges
      rcases h_cases with ⟨_, hv⟩ | ⟨_, h_vu⟩
      · exact hv
      · -- h_vu is exactly v = u. Rewriting it turns Sym2.mk (u, v) into Sym2.mk (u, u)
        rw [h_vu] at h_in_M1
        exact False.elim (hM1.2.2 _ h_in_M1 (Sym2.mk_isDiag_iff.mpr rfl))

    let ku := equiv u
    by_cases h_ku_even : ku.val % 2 = 0

    · -- Subcase 1: The anchor vertex maps to an Even index
      use ku
      refine ⟨h_ku_even, Or.inl ⟨rfl, ?_⟩⟩
      have h_u_eq : u = f ku := (h_f_equiv u).symm
      have h_fk1 := h_walk_even ku h_ku_even
      rw [← h_u_eq] at h_fk1
      rw [h_v_eq, ← h_fk1]
      exact h_equiv_f (ku + 1)

    · -- Subcase 2: The anchor vertex maps to an Odd index (so its partner must be Even)
      have h_ku_odd : ku.val % 2 = 1 := by omega
      let k := ku - 1
      use k
      have hk_val : k.val = ku.val - 1 := val_sub_one_of_odd ku h_ku_odd
      have hk_even : k.val % 2 = 0 := by rw [hk_val]; omega
      refine ⟨hk_even, Or.inr ⟨?_, ?_⟩⟩
      · -- Prove equiv u = k + 1
        have h_k_add : k + 1 = ku := by
          calc
            k + 1 = (ku - 1) + 1 := rfl
            _ = ku := by ring
        rw [h_k_add]
      · -- Prove equiv v = k
        have h_k_add : k + 1 = ku := by
          change (ku - 1) + 1 = ku
          ring
        have h_fk1 := h_walk_even k hk_even
        rw [h_k_add] at h_fk1
        have h_u_eq : u = f ku := (h_f_equiv u).symm
        rw [← h_u_eq] at h_fk1
        have h_v_eq2 : v = f k := by
          rw [h_v_eq, h_fk1]
          exact matchingEquiv_involution M1 hM1 (f k)
        rw [h_v_eq2]
        exact h_equiv_f k

  · -- BACKWARD DIRECTION: ∃ k... → Sym2.mk (u, v) ∈ M1
    rintro ⟨k, hk_even, hk_cases⟩
    have h_fk1 := h_walk_even k hk_even

    rcases hk_cases with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · -- Subcase 1: u maps to k (Even), v maps to k + 1 (Odd)
      have hu_eq : u = f k := by rw [← h_f_equiv u, hu]
      have hv_eq : v = f (k + 1) := by rw [← h_f_equiv v, hv]

      rw [hu_eq, hv_eq, h_fk1]
      exact matchingEquiv_is_edge M1 hM1 (f k)

    · -- Subcase 2: u maps to k + 1 (Odd), v maps to k (Even)
      have hu_eq : u = f (k + 1) := by rw [← h_f_equiv u, hu]
      have hv_eq : v = f k := by rw [← h_f_equiv v, hv]

      rw [hu_eq, hv_eq, h_fk1]
      have h_edge := matchingEquiv_is_edge M1 hM1 (f k)

      -- Use our strict firewall to swap the geometric edge gracefully
      have h_symm : Sym2.mk (matchingEquiv M1 hM1 (f k), f k) = Sym2.mk (f k, matchingEquiv M1 hM1 (f k)) :=
        (mk_eq_mk_iff_sym2 _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)

      rw [h_symm]
      exact h_edge

omit [DecidableEq V] in
/-- Helper: Applies M2 to an M1 edge, advancing the doubleJump exponent and wrapping modulo m. -/
lemma doubleJump_advance_and_wrap {m : ℕ} [NeZero (2 * m)]
    (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (start : V) (hV_size : Fintype.card V = 2 * m) (j : ℕ) :
    (doubleJump M1 M2 hM1 hM2 ^ ((j + 1) % m)) start =
    matchingEquiv M2 hM2 (matchingEquiv M1 hM1 ((doubleJump M1 M2 hM1 hM2 ^ j) start)) := by

  -- 1. Setup our definitions
  let f := doubleJump M1 M2 hM1 hM2
  let M1' := matchingEquiv M1 hM1
  let M2' := matchingEquiv M2 hM2

  -- 2. Extract the cyclic period properties of the graph
  have h_period := doubleJump_orbit_period M1 M2 hM1 hM2 h_ham start m hV_size
  have h_mul := perm_period_mul f start m h_period
  have h_mod := perm_period_mod f start m h_mul

  -- 3. Cast the modulo arithmetic safely to integers for the helper
  have h_cast_mod : (((j + 1) % m : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) % (m : ℤ) := by
    push_cast
    rfl

  have h_add_comm : ((j + 1 : ℕ) : ℤ) = (1 : ℤ) + (j : ℤ) := by
    push_cast
    omega

  -- 4. Execute the algebraic chain
  calc
    (f ^ ((j + 1) % m)) start
      = (f ^ (((j + 1) % m : ℕ) : ℤ)) start := rfl
    _ = (f ^ (((j + 1 : ℕ) : ℤ) % (m : ℤ))) start := by rw [h_cast_mod]
    _ = (f ^ ((j + 1 : ℕ) : ℤ)) start := (h_mod ((j + 1 : ℕ) : ℤ)).symm
    _ = (f ^ ((1 : ℤ) + (j : ℤ))) start := by rw [h_add_comm]
    _ = (f ^ (1 : ℤ) * f ^ (j : ℤ)) start := by rw [zpow_add]
    _ = (f * f ^ (j : ℤ)) start := by rw [zpow_one]
    _ = f ((f ^ (j : ℤ)) start) := by rw [Equiv.Perm.mul_apply]
    _ = f ((f ^ j) start) := rfl
    _ = (M2' * M1') ((f ^ j) start) := rfl
    _ = M2' (M1' ((f ^ j) start)) := by rw [Equiv.Perm.mul_apply]

omit [DecidableEq V] in
/-- Helper: Proves the constructed Hamiltonian equivalence maps M2 to Odd ZMod edges. -/
lemma buildHamiltonianEquiv_valid_M2 {m : ℕ} [NeZero (2 * m)]
    (M1 M2 : Finset (Sym2 V)) (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) (start : V) (hV_size : Fintype.card V = 2 * m) :
    ValidMapM M2 (buildHamiltonianEquiv M1 M2 hM1 hM2 h_ham start hV_size) 1 := by

  unfold ValidMapM
  intro u v

  -- 1. Setup the Bijection Mappings
  let f := walkHamiltonian (m := m) M1 M2 hM1 hM2 start
  let equiv := buildHamiltonianEquiv M1 M2 hM1 hM2 h_ham start hV_size

  have h_equiv_f : ∀ k, equiv (f k) = k := by
    intro k
    exact Equiv.apply_symm_apply equiv k

  have h_f_equiv : ∀ x, f (equiv x) = x := by
    intro x
    exact Equiv.symm_apply_apply equiv x

  -- 2. Prove the Core Alternating Step: Walking from an Odd to Even index applies M2
  have h_walk_odd : ∀ k : ZMod (2 * m), k.val % 2 = 1 → f (k + 1) = matchingEquiv M2 hM2 (f k) := by
    intro k hk_odd
    have h_wrap := val_add_one_of_odd k hk_odd
    have hk1_even : (k + 1).val % 2 = 0 := h_wrap.1
    have h_div : (k + 1).val / 2 = (k.val + 1) / 2 % m := h_wrap.2

    -- Expose the walk structure for k (Odd)
    have h_fk : f k = matchingEquiv M1 hM1 ((doubleJump M1 M2 hM1 hM2 ^ (k.val / 2)) start) := by
      have h_expand : f k = walkHamiltonian (m := m) M1 M2 hM1 hM2 start k := rfl
      rw [h_expand]
      unfold walkHamiltonian
      have h_not_even : ¬(k.val % 2 = 0) := by omega
      rw [if_neg h_not_even]

    -- Expose the walk structure for k + 1 (Even)
    have h_fk1 : f (k + 1) = (doubleJump M1 M2 hM1 hM2 ^ ((k + 1).val / 2)) start := by
      have h_expand : f (k + 1) = walkHamiltonian (m := m) M1 M2 hM1 hM2 start (k + 1) := rfl
      rw [h_expand]
      unfold walkHamiltonian
      rw [if_pos hk1_even]

    -- Apply your doubleJump composition theorems here to bridge h_fk and h_fk1
    rw [h_div] at h_fk1
    have h_exp_eq : (k.val + 1) / 2 = k.val / 2 + 1 := by omega
    rw [h_exp_eq] at h_fk1
    rw [h_fk, h_fk1]
    exact doubleJump_advance_and_wrap M1 M2 hM1 hM2 h_ham start hV_size (k.val / 2)

  constructor

  · -- FORWARD DIRECTION: Sym2.mk (u, v) ∈ M2 → ∃ k...
    intro h_in_M2

    have h_partner_u : Sym2.mk (u, matchingEquiv M2 hM2 u) ∈ M2 := matchingEquiv_is_edge M2 hM2 u
    have h_uniq_u := hM2.1 u (Finset.mem_univ u)
    rcases h_uniq_u with ⟨e_match, he_prop, he_uniq⟩
    have h1 : Sym2.mk (u, v) = e_match := he_uniq (Sym2.mk (u, v)) ⟨h_in_M2, mem_mk_left_sym2 u v⟩
    have h2 : Sym2.mk (u, matchingEquiv M2 hM2 u) = e_match := he_uniq _ ⟨h_partner_u, mem_mk_left_sym2 u _⟩
    have h_eq_edges : Sym2.mk (u, v) = Sym2.mk (u, matchingEquiv M2 hM2 u) := by rw [h1, h2]

    have h_v_eq : v = matchingEquiv M2 hM2 u := by
      have h_cases := (mk_eq_mk_iff_sym2 u v u (matchingEquiv M2 hM2 u)).mp h_eq_edges
      rcases h_cases with ⟨_, hv⟩ | ⟨_, h_vu⟩
      · exact hv
      · rw [h_vu] at h_in_M2
        exact False.elim (hM2.2.2 _ h_in_M2 (Sym2.mk_isDiag_iff.mpr rfl))

    let ku := equiv u
    by_cases h_ku_odd : ku.val % 2 = 1

    · -- Subcase 1: The anchor vertex maps to an Odd index
      use ku
      refine ⟨h_ku_odd, Or.inl ⟨rfl, ?_⟩⟩
      have h_u_eq : u = f ku := (h_f_equiv u).symm
      have h_fk1 := h_walk_odd ku h_ku_odd
      rw [← h_u_eq] at h_fk1
      rw [h_v_eq, ← h_fk1]
      exact h_equiv_f (ku + 1)

    · -- Subcase 2: The anchor vertex maps to an Even index (so its partner must be Odd)
      have h_ku_even : ku.val % 2 = 0 := by omega
      let k := ku - 1
      use k
      have hk_odd : k.val % 2 = 1 := val_sub_one_of_even ku h_ku_even
      refine ⟨hk_odd, Or.inr ⟨?_, ?_⟩⟩
      · have h_k_add : k + 1 = ku := by change (ku - 1) + 1 = ku; ring
        rw [h_k_add]
      · have h_k_add : k + 1 = ku := by change (ku - 1) + 1 = ku; ring
        have h_fk1 := h_walk_odd k hk_odd
        rw [h_k_add] at h_fk1
        have h_u_eq : u = f ku := (h_f_equiv u).symm
        rw [← h_u_eq] at h_fk1
        have h_v_eq2 : v = f k := by
          rw [h_v_eq, h_fk1]
          exact matchingEquiv_involution M2 hM2 (f k)
        rw [h_v_eq2]
        exact h_equiv_f k

  · -- BACKWARD DIRECTION: ∃ k... → Sym2.mk (u, v) ∈ M2
    rintro ⟨k, hk_odd, hk_cases⟩
    have h_fk1 := h_walk_odd k hk_odd

    rcases hk_cases with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · -- Subcase 1: u maps to k (Odd), v maps to k + 1 (Even)
      have hu_eq : u = f k := by rw [← h_f_equiv u, hu]
      have hv_eq : v = f (k + 1) := by rw [← h_f_equiv v, hv]

      rw [hu_eq, hv_eq, h_fk1]
      exact matchingEquiv_is_edge M2 hM2 (f k)

    · -- Subcase 2: u maps to k + 1 (Even), v maps to k (Odd)
      have hu_eq : u = f (k + 1) := by rw [← h_f_equiv u, hu]
      have hv_eq : v = f k := by rw [← h_f_equiv v, hv]

      rw [hu_eq, hv_eq, h_fk1]
      have h_edge := matchingEquiv_is_edge M2 hM2 (f k)

      -- Strict geometric edge swap
      have h_symm : Sym2.mk (matchingEquiv M2 hM2 (f k), f k) = Sym2.mk (f k, matchingEquiv M2 hM2 (f k)) :=
        (mk_eq_mk_iff_sym2 _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)

      rw [h_symm]
      exact h_edge

omit [DecidableEq V] in
/-- Bridge Lemma: If Permutations say 1 orbit, we unlock the ZMod Equivalence. -/
lemma single_orbit_implies_zmod_equiv (M1 M2 : Finset (Sym2 V))
    (hV : Fintype.card V ≥ 6)
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_ham : isHamiltonian M1 M2 hM1 hM2) :
    ∃ (m : ℕ) (_ : NeZero (2 * m)), Nonempty (HamiltonianZModEquiv M1 M2 (2 * m)) := by

  -- 1. Extract m safely
  let m_val := m_val_of_matching M1 hM1

  -- 2. Prove m >= 3 so NeZero (2*m) is mathematically valid
  have h_m_ge_3 : m_val.1 ≥ 3 := by
    have h_card := m_val.2
    omega

  have h_2m_pos : 0 < 2 * m_val.1 := by omega
  haveI h_ne : NeZero (2 * m_val.1) := ⟨by omega⟩

  -- Provide both `m` and the `NeZero` proof to the existential binder
  use m_val.1, h_ne

  -- 3. We need a starting vertex. Since Fintype.card V >= 6, V is absolutely nonempty.
  have h_v_nonempty : Nonempty V := by
    apply Fintype.card_pos_iff.mp
    omega
  let start_v := Classical.choice h_v_nonempty

  -- 4. Construct the raw Equiv using our extracted helper
  let equiv_map := buildHamiltonianEquiv M1 M2 hM1 hM2 h_ham start_v m_val.2

  -- 5. Build the final HamiltonianZModEquiv structure (Now a Subtype!)

  -- Trivially prove 2*m is Even
  have h_even_2m : Even (2 * m_val.1) := even_two_mul m_val.1

  -- Pull the valid maps from our new helpers
  have h_map_1 := buildHamiltonianEquiv_valid_M1 M1 M2 hM1 hM2 h_ham start_v m_val.2
  have h_map_2 := buildHamiltonianEquiv_valid_M2 M1 M2 hM1 hM2 h_ham start_v m_val.2

  -- Wrap the pieces in the Subtype constructor { e // P e }, and then in `Nonempty.intro` (⟨...⟩)
  exact ⟨⟨equiv_map, m_val.2, h_even_2m, h_map_1, h_map_2⟩⟩


-- Bipartite color definitions strictly on the ZMod mapping
/-- A chord connecting a Color 0 vertex to a Color 1 vertex. -/
def IsCrossColorChord {m : ℕ} [NeZero (2 * m)] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 (2 * m)) (e : Sym2 V) : Prop :=
  ∃ u v, e = Sym2.mk (u, v) ∧ (H.equiv u).val % 2 ≠ (H.equiv v).val % 2

/-- A chord connecting two Color 0 vertices. -/
def IsMonoColor0Chord {m : ℕ} [NeZero (2 * m)] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 (2 * m)) (e : Sym2 V) : Prop :=
  ∃ u v, e = Sym2.mk (u, v) ∧ (H.equiv u).val % 2 = 0 ∧ (H.equiv v).val % 2 = 0

/-- A chord connecting two Color 1 vertices. -/
def IsMonoColor1Chord {m : ℕ} [NeZero (2 * m)] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 (2 * m)) (e : Sym2 V) : Prop :=
  ∃ u v, e = Sym2.mk (u, v) ∧ (H.equiv u).val % 2 = 1 ∧ (H.equiv v).val % 2 = 1

/-- Extracts vertices strictly between two bounds. -/
noncomputable def InternalVertices {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (a b : V) : Finset V :=
  Finset.univ.filter (fun v => Between (H.equiv a) (H.equiv v) (H.equiv b))

/-- Predicate: The interior arc can be perfectly matched using M1 and M2. -/
def IsMatchableArc {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (a b : V) : Prop :=
  ∃ S ⊆ M1 ∪ M2, IsPerfectMatchingOn (InternalVertices H a b) S

omit [DecidableEq V] in
/-- Arcs split by a strictly interior point are disjoint. -/
lemma disjoint_internal_of_between {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (a c b : V)
    (h_acb : Between (H.equiv a) (H.equiv c) (H.equiv b)) :
    Disjoint (InternalVertices H a c) (InternalVertices H c b) := by
  apply Finset.disjoint_left.mpr
  intro x hx_ac hx_cb
  simp only [InternalVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx_ac hx_cb

  have h_n_pos : 0 < n := NeZero.pos n
  have hac := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv c)
  have hab := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv b)
  have hax := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv x)
  have hcx := zmodDist_val_eq h_n_pos (H.equiv c) (H.equiv x)
  have hcb := zmodDist_val_eq h_n_pos (H.equiv c) (H.equiv b)
  have va := ZMod.val_lt (H.equiv a); have vb := ZMod.val_lt (H.equiv b); have vc := ZMod.val_lt (H.equiv c); have vx := ZMod.val_lt (H.equiv x)

  simp only [Between] at h_acb hx_ac hx_cb
  simp only [hac, hab, hax, hcx, hcb] at h_acb hx_ac hx_cb ⊢
  split_ifs at h_acb hx_ac hx_cb ⊢ <;> omega

/-- The union of two adjacent arcs is strictly bounded by their parent arc. -/
lemma internal_union_subset {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (a c b : V)
    (h_acb : Between (H.equiv a) (H.equiv c) (H.equiv b)) :
    InternalVertices H a c ∪ InternalVertices H c b ⊆ InternalVertices H a b := by
  intro x hx
  simp only [Finset.mem_union, InternalVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢

  have h_n_pos : 0 < n := NeZero.pos n
  have hac := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv c)
  have hab := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv b)
  have hax := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv x)
  have hcx := zmodDist_val_eq h_n_pos (H.equiv c) (H.equiv x)
  have hcb := zmodDist_val_eq h_n_pos (H.equiv c) (H.equiv b)
  have va := ZMod.val_lt (H.equiv a); have vb := ZMod.val_lt (H.equiv b); have vc := ZMod.val_lt (H.equiv c); have vx := ZMod.val_lt (H.equiv x)

  simp only [Between] at h_acb hx ⊢
  simp only [hac, hab, hax, hcx, hcb] at h_acb hx ⊢
  split_ifs at h_acb hx ⊢ <;> omega

omit [DecidableEq V] in
/-- The two opposite hemispheres of the ZMod circle are strictly disjoint. -/
lemma disjoint_internal_opposite {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (a b : V) :
    Disjoint (InternalVertices H a b) (InternalVertices H b a) := by
  apply Finset.disjoint_left.mpr
  intro x hx_ab hx_ba
  simp only [InternalVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx_ab hx_ba

  have h_n_pos : 0 < n := NeZero.pos n
  have hab := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv b)
  have hba := zmodDist_val_eq h_n_pos (H.equiv b) (H.equiv a)
  have hax := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv x)
  have hbx := zmodDist_val_eq h_n_pos (H.equiv b) (H.equiv x)
  have va := ZMod.val_lt (H.equiv a); have vb := ZMod.val_lt (H.equiv b); have vx := ZMod.val_lt (H.equiv x)

  simp only [Between] at hx_ab hx_ba
  simp only [hab, hba, hax, hbx] at hx_ab hx_ba ⊢
  split_ifs at hx_ab hx_ba ⊢ <;> omega

omit [DecidableEq V] in
/-- Endpoints of a strictly bounded arc are disjoint. -/
lemma neq_of_between {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (a c b : V)
    (h_acb : Between (H.equiv a) (H.equiv c) (H.equiv b)) : a ≠ b := by
  intro h
  rw [h] at h_acb
  simp only [Between] at h_acb
  have h_n_pos : 0 < n := NeZero.pos n
  have hab := zmodDist_val_eq h_n_pos (H.equiv b) (H.equiv b)
  have hac := zmodDist_val_eq h_n_pos (H.equiv b) (H.equiv c)
  have hcb := zmodDist_val_eq h_n_pos (H.equiv c) (H.equiv b)
  have vb := ZMod.val_lt (H.equiv b); have vc := ZMod.val_lt (H.equiv c)
  simp only [hab, hac] at h_acb
  split_ifs at h_acb <;> omega

/-- An internal arc strictly splits around a strictly interior point. -/
lemma internal_split_eq {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (a c b : V)
    (h_acb : Between (H.equiv a) (H.equiv c) (H.equiv b)) :
    InternalVertices H a c ∪ InternalVertices H c b = InternalVertices H a b \ {c} := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, InternalVertices, Finset.mem_filter, Finset.mem_univ, true_and]

  have h_n_pos : 0 < n := NeZero.pos n
  have hac := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv c)
  have hab := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv b)
  have hcb := zmodDist_val_eq h_n_pos (H.equiv c) (H.equiv b)
  have hax := zmodDist_val_eq h_n_pos (H.equiv a) (H.equiv x)
  have hcx := zmodDist_val_eq h_n_pos (H.equiv c) (H.equiv x)

  have h_eq_c : x = c ↔ (H.equiv x).val = (H.equiv c).val := by constructor; rintro rfl; rfl; intro h; exact Equiv.injective H.equiv (ZMod.val_injective n h)
  rw [h_eq_c]

  simp only [Between] at h_acb ⊢
  simp only [hac, hab, hcb, hax, hcx] at h_acb ⊢
  have va := ZMod.val_lt (H.equiv a); have vb := ZMod.val_lt (H.equiv b); have vc := ZMod.val_lt (H.equiv c); have vx := ZMod.val_lt (H.equiv x)

  -- Because there are only 4 variables here, omega solves this in ~0.1 seconds!
  split_ifs at h_acb ⊢ <;> omega
/-- The topological partition of a cross-color chord: Two vertices split the ZMod circle
    into two strictly disjoint internal arcs, and their union covers the entire graph. -/
lemma zmod_partition_of_chord {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (u v : V) (h_neq : u ≠ v) :
    Disjoint (InternalVertices H u v) (InternalVertices H v u) ∧
    Disjoint ({u, v} : Finset V) (InternalVertices H u v ∪ InternalVertices H v u) ∧
    ({u, v} : Finset V) ∪ (InternalVertices H u v ∪ InternalVertices H v u) = Finset.univ := by

  have h_n_pos : 0 < n := NeZero.pos n
  let ku := H.equiv u
  let kv := H.equiv v

  -- We'll need to know the bounds of our ZMod integers for omega
  have vu := ZMod.val_lt ku
  have vv := ZMod.val_lt kv
  have h_k_neq : ku.val ≠ kv.val := fun h => h_neq (Equiv.injective H.equiv (ZMod.val_injective n h))

  refine ⟨?_, ?_, ?_⟩

  · -- 1. Prove the two internal arcs are strictly disjoint
    apply Finset.disjoint_left.mpr
    intro x hx_uv hx_vu
    simp only [InternalVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx_uv hx_vu

    let kx := H.equiv x
    have vx := ZMod.val_lt kx

    -- Force Lean to skip 'unfold' and directly evaluate 'Between' as its inequalities
    change 0 < zmodDist ku kx ∧ zmodDist ku kx < zmodDist ku kv at hx_uv
    change 0 < zmodDist kv kx ∧ zmodDist kv kx < zmodDist kv ku at hx_vu

    have h_uv := zmodDist_val_eq h_n_pos ku kv
    have h_vu := zmodDist_val_eq h_n_pos kv ku
    have h_ux := zmodDist_val_eq h_n_pos ku kx
    have h_vx := zmodDist_val_eq h_n_pos kv kx

    simp only [h_uv, h_vu, h_ux, h_vx] at hx_uv hx_vu ⊢
    clear h_uv h_vu h_ux h_vx
    split_ifs at hx_uv hx_vu ⊢ <;> omega

  · -- 2. Prove the boundary vertices are not inside either arc
    apply Finset.disjoint_left.mpr
    intro x hx_bound hx_int
    simp only [InternalVertices, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx_bound hx_int

    rcases hx_bound with rfl | rfl
    · -- Subcase A: x = u (so H.equiv x is definitionally ku)
      rcases hx_int with h_uv_int | h_vu_int
      · -- Arc u -> v
        change 0 < zmodDist ku ku ∧ zmodDist ku ku < zmodDist ku kv at h_uv_int
        have h_uu := zmodDist_val_eq h_n_pos ku ku
        simp only [h_uu] at h_uv_int
        split_ifs at h_uv_int <;> omega
      · -- Arc v -> u
        change 0 < zmodDist kv ku ∧ zmodDist kv ku < zmodDist kv ku at h_vu_int
        omega -- Fails instantly because X < X is false!

    · -- Subcase B: x = v (so H.equiv x is definitionally kv)
      rcases hx_int with h_uv_int | h_vu_int
      · -- Arc u -> v
        change 0 < zmodDist ku kv ∧ zmodDist ku kv < zmodDist ku kv at h_uv_int
        omega -- Fails instantly because X < X is false!
      · -- Arc v -> u
        change 0 < zmodDist kv kv ∧ zmodDist kv kv < zmodDist kv ku at h_vu_int
        have h_vv := zmodDist_val_eq h_n_pos kv kv
        simp only [h_vv] at h_vu_int
        split_ifs at h_vu_int <;> omega

  · -- 3. Prove that the boundary and the two arcs perfectly partition the entire universe
    apply Finset.eq_univ_of_forall
    intro x
    simp only [InternalVertices, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]

    let kx := H.equiv x
    have vx := ZMod.val_lt kx

    -- Map graph vertex equality to ZMod value equality using the bijection
    have h_eq_u : x = u ↔ kx.val = ku.val := by
      constructor
      · rintro rfl; rfl
      · intro h; exact Equiv.injective H.equiv (ZMod.val_injective n h)

    have h_eq_v : x = v ↔ kx.val = kv.val := by
      constructor
      · rintro rfl; rfl
      · intro h; exact Equiv.injective H.equiv (ZMod.val_injective n h)

    rw [h_eq_u, h_eq_v]

    -- Bypass 'unfold' and explicitly write the expanded target for omega to bash
    change (kx.val = ku.val ∨ kx.val = kv.val) ∨
           (0 < zmodDist ku kx ∧ zmodDist ku kx < zmodDist ku kv) ∨
           (0 < zmodDist kv kx ∧ zmodDist kv kx < zmodDist kv ku)

    have h_ux := zmodDist_val_eq h_n_pos ku kx
    have h_vx := zmodDist_val_eq h_n_pos kv kx
    have h_uv := zmodDist_val_eq h_n_pos ku kv
    have h_vu := zmodDist_val_eq h_n_pos kv ku

    simp only [h_ux, h_vx, h_uv, h_vu]
    clear h_ux h_vx h_uv h_vu h_eq_u h_eq_v
    split_ifs <;> omega

/-- 4-way topological partition of the ZMod circle for crossing chords. -/
lemma zmod_partition_four_arcs_edges {n : ℕ} [NeZero n] {M1 M2 : Finset (Sym2 V)}
    (H : HamiltonianZModEquiv M1 M2 n) (e1 e2 : Sym2 V) (a b c d : V)
    (he1 : e1 = Sym2.mk (a, b)) (he2 : e2 = Sym2.mk (c, d))
    (h_acb : Between (H.equiv a) (H.equiv c) (H.equiv b))
    (h_bda : Between (H.equiv b) (H.equiv d) (H.equiv a)) :
    Disjoint (InternalVertices H a c) (InternalVertices H c b) ∧
    Disjoint (InternalVertices H b d) (InternalVertices H d a) ∧
    Disjoint (InternalVertices H a c ∪ InternalVertices H c b)
             (InternalVertices H b d ∪ InternalVertices H d a) ∧
    (InternalVertices H a c ∪ InternalVertices H c b) ∪
    (InternalVertices H b d ∪ InternalVertices H d a) =
    Finset.univ \ (edgeToFinset e1 ∪ edgeToFinset e2) := by

  refine ⟨?_, ?_, ?_, ?_⟩

  · -- 1. Disjoint: Arc(a,c) and Arc(c,b)
    exact disjoint_internal_of_between H a c b h_acb

  · -- 2. Disjoint: Arc(b,d) and Arc(d,a)
    exact disjoint_internal_of_between H b d a h_bda

  · -- 3. Disjoint: (Arc(a,c) U Arc(c,b)) and (Arc(b,d) U Arc(d,a))
    have h_sub1 := internal_union_subset H a c b h_acb
    have h_sub2 := internal_union_subset H b d a h_bda
    have h_opp := disjoint_internal_opposite H a b

    -- Prove the union of the two subsets is disjoint by routing through the parent hemispheres
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    exact Finset.disjoint_left.mp h_opp (h_sub1 hx1) (h_sub2 hx2)

  · -- 4. Equality: Union of all 4 arcs = Universe \ {endpoints}
    -- Apply our new 3-point split lemma to abstract the hemispheres
    have h_split_ab := internal_split_eq H a c b h_acb
    have h_split_ba := internal_split_eq H b d a h_bda
    rw [h_split_ab, h_split_ba]

    -- Extract the global circle partition to link the hemispheres
    have h_a_neq_b := neq_of_between H a c b h_acb
    have h_part := zmod_partition_of_chord H a b h_a_neq_b
    have h_disj_ab_ba := h_part.1

    have h_global_mem : ∀ x, x ∈ InternalVertices H a b ∨ x ∈ InternalVertices H b a ↔ x ≠ a ∧ x ≠ b := by
      intro x
      have h_univ := Finset.ext_iff.mp h_part.2.2 x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true] at h_univ

      -- Feed the membership proof directly to let Lean infer 'x' automatically
      have h_disj : x = a ∨ x = b → ¬(x ∈ InternalVertices H a b ∨ x ∈ InternalVertices H b a) := by
        intro hx
        have h_in : x ∈ ({a, b} : Finset V) := by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hx
        have h_out := Finset.disjoint_left.mp h_part.2.1 h_in
        simp only [Finset.mem_union] at h_out
        exact h_out

      tauto

    -- Note where c and d physically live to prevent cross-over contradictions
    have hc_ab : c ∈ InternalVertices H a b := by simp only [InternalVertices, Finset.mem_filter, Finset.mem_univ, true_and]; exact h_acb
    have hd_ba : d ∈ InternalVertices H b a := by simp only [InternalVertices, Finset.mem_filter, Finset.mem_univ, true_and]; exact h_bda

    -- Now bash the element-wise set theory!
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and]
    have he1_mem : x ∈ edgeToFinset e1 ↔ x = a ∨ x = b := by rw [he1, mem_edgeToFinset_iff, Sym2.mem_iff]
    have he2_mem : x ∈ edgeToFinset e2 ↔ x = c ∨ x = d := by rw [he2, mem_edgeToFinset_iff, Sym2.mem_iff]
    rw [he1_mem, he2_mem]

    -- Expose the global and disjoint facts without problematic named arguments
    have h_disj_x := Finset.disjoint_left.mp h_disj_ab_ba
    have h_global_x := h_global_mem x

    -- Pure propositional boolean logic from here! No omega needed.
    constructor
    · -- LHS -> RHS
      rintro (⟨hx_ab, hx_c⟩ | ⟨hx_ba, hx_d⟩)
      · have h_not_ba := h_disj_x hx_ab
        have hx_not_d : x ≠ d := fun h => h_not_ba (by rw [h]; exact hd_ba)
        have h_not_ab := h_global_x.mp (Or.inl hx_ab)
        tauto
      · have h_not_ab : x ∉ InternalVertices H a b := fun h => h_disj_x h hx_ba
        have hx_not_c : x ≠ c := fun h => h_not_ab (by rw [h]; exact hc_ab)
        have h_not_ab_bounds := h_global_x.mp (Or.inr hx_ba)
        tauto
    · -- RHS -> LHS
      intro h_not_bounds
      push_neg at h_not_bounds
      rcases h_not_bounds with ⟨⟨h_na, h_nb⟩, ⟨h_nc, h_nd⟩⟩
      have h_in_arc := h_global_x.mpr ⟨h_na, h_nb⟩
      rcases h_in_arc with hx_ab | hx_ba
      · exact Or.inl ⟨hx_ab, h_nc⟩
      · exact Or.inr ⟨hx_ba, h_nd⟩

