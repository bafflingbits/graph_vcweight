import WGraphCalc.SimpleCycles

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]


/-!
# Proof Blueprint: The Fourth Perfect Matching Theorem (Version 2.1)

## 1. Informal Statement of the Theorem
Theorem: Let G = (V, E) be a finite cubic (3-regular) graph on a set of vertices V with |V| ≥ 6.
If the edge set of G can be partitioned into three mutually disjoint perfect matchings M₁, M₂, and M₃,
then G contains at least a fourth perfect matching M₄ ⊆ M₁ ∪ M₂ ∪ M₃ such that M₄ is distinct from M₁, M₂, and M₃.

## 2. Informal Proof (Bipartite Coloring Strategy)
The core strategy relies on analyzing the 2-regular subgraph H = M₁ ∪ M₂. Because M₁ and M₂ are disjoint
perfect matchings, H naturally decomposes into a set of disjoint, alternating cycles of even length.
The proof branches into two main cases based on the global topology of H:

* Case 1 (Short Cycles): If H contains multiple cycles, there must be at least one short cycle C.
  We construct M₄ by taking M₁ and swapping its edges with M₂ *only* along C. Because C does not
  cover all vertices, this mixed matching differs from both M₁ and M₂, and since it only uses edges
  from H, it is strictly disjoint from M₃.

* Case 2 (A Single Hamiltonian Cycle): If no short cycle exists, H forms a single Hamiltonian cycle.
  The cycle strictly alternates between M₁ and M₂ edges, naturally establishing a bipartite classification
  of the vertices. We assign them colors: Color 0 and Color 1. Because M₃ is disjoint from H, its edges
  form chords across this bipartite cycle.
  We further break this down by the types of chords M₃ forms:

  * Case 2a (A Cross-Color Chord Exists): A cross-color chord connects Color 0 to Color 1.
    This inherently splits the cycle into two arcs whose endpoints have opposite colors. Thus, the interior
    of each arc contains an even number of vertices. These interiors strictly alternate colors and can be
    perfectly matched by segments of M₁ ∪ M₂. M₄ is constructed from the cross-color chord and these two
    internal matchings.

  * Case 2b (Purely Monochromatic Chords): If M₃ contains NO cross-color chords, every chord must be
    monochromatic (MonoColor 0 connects 0-to-0; MonoColor 1 connects 1-to-1).
    We prove that a MonoColor 0 and a MonoColor 1 chord must cross by examining the globally shortest
    chord in the graph. Because it is monochromatic, it must trap at least one vertex of the opposite
    color strictly inside its arc. This trapped vertex must be matched by M₃. If it matched to another
    vertex inside the arc, that new chord would be strictly shorter than our global minimum—a contradiction.
    Therefore, it must match to a vertex outside the arc, mathematically forcing an intersection between
    a MonoColor 0 chord and a MonoColor 1 chord.

    Two crossing chords of opposite colors split the cycle into exactly four boundary arcs. Because the chords
    anchor on 0-to-0 and 1-to-1, the endpoints of all four arcs strictly alternate colors (0 to 1, or 1 to 0).
    Thus, all four interior arcs contain an even number of vertices and can be perfectly matched using M₁ ∪ M₂.
    We construct M₄ by uniting the two crossing chords with these four internal arc matchings.

  M₄ is distinct from M₁ and M₂ because it contains edges from M₃. Because |V| ≥ 6, two edges from M₃ are
  insufficient to form a perfect matching, ensuring M₄ is also distinct from M₃. This concludes the proof.
-/

abbrev HasFourthMatching (M1 M2 M3 : Finset (Sym2 V)) : Prop :=
  ∃ M4 : Finset (Sym2 V), IsPerfectMatching M4 ∧
    M4 ⊆ M1 ∪ M2 ∪ M3 ∧ M4 ≠ M1 ∧ M4 ≠ M2 ∧ M4 ≠ M3


/-!
================================================================================
1. MATCHING SURGERY API
Tools for cutting, gluing, and comparing partial matchings.
================================================================================
-/

/-- The core of Lemma 1:
    Constructs a valid, distinct fourth perfect matching via graph symmetric difference.
    If an alternating cycle (or set of cycles) on a strict subset of vertices U is formed by edges
    S1 ⊆ M1 and S2 ⊆ M2, taking the symmetric difference of M1 with this cycle (swapping S1 out for S2)
    yields a new perfect matching M4 = S2 ∪ (M1 \ S1). -/
lemma fourth_matching_of_swappable_component (M1 M2 M3 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1)
    (h_disj12 : Disjoint M1 M2) (h_disj23 : Disjoint M2 M3)
    (U : Finset V) (hU_nonempty : U.Nonempty) (hU_strict : U ≠ Finset.univ)
    (S1 S2 : Finset (Sym2 V))
    (hS1_sub : S1 ⊆ M1) (hS2_sub : S2 ⊆ M2)
    (hS1_match : IsPerfectMatchingOn U S1) (hS2_match : IsPerfectMatchingOn U S2) :
    HasFourthMatching M1 M2 M3 := by

  -- Construct M4 by swapping S1 out of M1 and inserting S2
  let M4 := S2 ∪ (M1 \ S1)
  use M4

  -- 1. Topology Helper: M1 \ S1 has no edges that touch U
  have h_M1_S1_disjoint_U : ∀ e ∈ M1 \ S1, ∀ x ∈ e, x ∉ U := by
    intro e he x hx hx_in_U
    rw [Finset.mem_sdiff] at he
    rcases hS1_match.1 x hx_in_U with ⟨e_S1, ⟨he_S1_in, hx_in_e_S1⟩, _⟩
    have he_S1_M1 : e_S1 ∈ M1 := hS1_sub he_S1_in
    have h_eq : e = e_S1 := by
      rcases hM1.1 x (Finset.mem_univ x) with ⟨_, _, he_M1_uniq⟩
      have h1 := he_M1_uniq e ⟨he.1, hx⟩
      have h2 := he_M1_uniq e_S1 ⟨he_S1_M1, hx_in_e_S1⟩
      exact h1.trans h2.symm
    exact he.2 (h_eq ▸ he_S1_in)

  -- 2. Topology Helper: S2 strictly only touches U
  have h_S2_only_U : ∀ e ∈ S2, ∀ x ∈ e, x ∈ U := hS2_match.2.1

  -- 3. Prove M4 perfectly matches the graph
  have hM4_pm : IsPerfectMatching M4 := by
    unfold IsPerfectMatching IsPerfectMatchingOn
    refine ⟨?_, ?_, ?_⟩

    · -- Every vertex is uniquely matched
      intro v _
      by_cases hv : v ∈ U
      · -- Case A: The vertex is inside the swapped component U
        rcases hS2_match.1 v hv with ⟨e2, ⟨he2_in, hv_in_e2⟩, he2_uniq⟩
        use e2
        refine ⟨⟨Finset.mem_union_left _ he2_in, hv_in_e2⟩, ?_⟩
        intro e' ⟨he'_in, hv_in_e'⟩
        rw [Finset.mem_union] at he'_in
        rcases he'_in with he'2 | he'1
        · exact he2_uniq e' ⟨he'2, hv_in_e'⟩
        · exact False.elim (h_M1_S1_disjoint_U e' he'1 v hv_in_e' hv)

      · -- Case B: The vertex is safely outside the swapped component U
        rcases hM1.1 v (Finset.mem_univ v) with ⟨e1, ⟨he1_in, hv_in_e1⟩, he1_uniq⟩
        have he1_not_S1 : e1 ∉ S1 := fun h => hv (hS1_match.2.1 e1 h v hv_in_e1)
        have he1_diff : e1 ∈ M1 \ S1 := Finset.mem_sdiff.mpr ⟨he1_in, he1_not_S1⟩
        use e1
        refine ⟨⟨Finset.mem_union_right _ he1_diff, hv_in_e1⟩, ?_⟩
        intro e' ⟨he'_in, hv_in_e'⟩
        rw [Finset.mem_union] at he'_in
        rcases he'_in with he'2 | he'1
        · exact False.elim (hv (h_S2_only_U e' he'2 v hv_in_e'))
        · exact he1_uniq e' ⟨(Finset.mem_sdiff.mp he'1).1, hv_in_e'⟩

    · -- The matching is bounded by the universe (trivial)
      intro e _ v _
      exact Finset.mem_univ v

    · -- There are no self-loops
      intro e he hdiag
      rw [Finset.mem_union] at he
      rcases he with h2 | h1
      · exact hS2_match.2.2 e h2 hdiag
      · exact hM1.2.2 e (Finset.mem_sdiff.mp h1).1 hdiag

  -- Deliver the final HasFourthMatching tuple
  refine ⟨hM4_pm, ?_, ?_, ?_, ?_⟩

  -- 4. Prove M4 ⊆ M1 ∪ M2 ∪ M3
  · intro e he
    rw [Finset.mem_union] at he
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    rcases he with h2 | h1
    · right; exact hS2_sub h2
    · left; exact (Finset.mem_sdiff.mp h1).1

  -- 5. Distinctness 1: M4 ≠ M1
  · intro h_eq
    rcases hU_nonempty with ⟨u, hu⟩
    rcases hS2_match.1 u hu with ⟨e2, ⟨he2_in, _⟩, _⟩
    have he2_M4 : e2 ∈ M4 := Finset.mem_union_left _ he2_in
    have he2_M2 : e2 ∈ M2 := hS2_sub he2_in
    rw [h_eq] at he2_M4
    exact Finset.disjoint_left.mp h_disj12 he2_M4 he2_M2

  -- 6. Distinctness 2: M4 ≠ M2
  · intro h_eq
    have h_exists_w : ∃ w, w ∉ U := by
      by_contra h
      push_neg at h
      exact hU_strict (Finset.eq_univ_of_forall h)
    rcases h_exists_w with ⟨w, hw⟩
    rcases hM1.1 w (Finset.mem_univ w) with ⟨e1, ⟨he1_in, hw_in_e1⟩, _⟩
    have he1_not_S1 : e1 ∉ S1 := fun h => hw (hS1_match.2.1 e1 h w hw_in_e1)
    have he1_M4 : e1 ∈ M4 := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he1_in, he1_not_S1⟩)
    rw [h_eq] at he1_M4
    exact Finset.disjoint_right.mp h_disj12 he1_M4 he1_in

  -- 7. Distinctness 3: M4 ≠ M3
  · intro h_eq
    rcases hU_nonempty with ⟨u, hu⟩
    rcases hS2_match.1 u hu with ⟨e2, ⟨he2_in, _⟩, _⟩
    have he2_M4 : e2 ∈ M4 := Finset.mem_union_left _ he2_in
    have he2_M2 : e2 ∈ M2 := hS2_sub he2_in
    rw [h_eq] at he2_M4
    exact Finset.disjoint_left.mp h_disj23 he2_M2 he2_M4

/-- Distinctness Bound for Chord Cases: M4 uses exactly one edge from M3 (and the rest from M1/M2).
    Because |V| >= 6, a perfect matching has >= 3 edges, so M4 cannot be M3. -/
lemma fourth_matching_distinctness_single_chord (M1 M2 M3 M4 : Finset (Sym2 V))
    (hV : Fintype.card V ≥ 6)
    (hM4 : IsPerfectMatching M4)
    (h_disj13 : Disjoint M1 M3) (h_disj23 : Disjoint M2 M3)
    (e_cross : Sym2 V) (he_in3 : e_cross ∈ M3)
    (S : Finset (Sym2 V)) (hS_sub : S ⊆ M1 ∪ M2)
    (hM4_eq : M4 = insert e_cross S) :
    M4 ≠ M1 ∧ M4 ≠ M2 ∧ M4 ≠ M3 := by

  refine ⟨?_, ?_, ?_⟩

  · -- 1. Prove M4 ≠ M1
    intro h_eq
    -- Extract the fact that e_cross is in M4
    have he_M4 : e_cross ∈ M4 := by
      rw [hM4_eq]
      exact Finset.mem_insert_self e_cross S
    -- Substitute M4 for M1
    rw [h_eq] at he_M4
    -- e_cross is in M3, so by disjointness it cannot be in M1
    have h_not_M1 : e_cross ∉ M1 := Finset.disjoint_right.mp h_disj13 he_in3
    exact h_not_M1 he_M4

  · -- 2. Prove M4 ≠ M2
    intro h_eq
    have he_M4 : e_cross ∈ M4 := by
      rw [hM4_eq]
      exact Finset.mem_insert_self e_cross S
    rw [h_eq] at he_M4
    have h_not_M2 : e_cross ∉ M2 := Finset.disjoint_right.mp h_disj23 he_in3
    exact h_not_M2 he_M4

  · -- 3. Prove M4 ≠ M3
    intro h_eq

    -- Step A: Show S must be entirely empty
    have hS_empty : S = ∅ := by
      ext e
      constructor
      · intro he_S
        -- Use exfalso to change the expected goal from `e ∈ ∅` to `False`
        exfalso
        have he_12 : e ∈ M1 ∪ M2 := hS_sub he_S
        have he_M4 : e ∈ M4 := by
          rw [hM4_eq]
          exact Finset.mem_insert_of_mem he_S
        -- Since M4 = M3, e must be in M3
        have he_M3 : e ∈ M3 := by rwa [← h_eq]
        -- e is in M1 U M2, but M3 is disjoint from both!
        rw [Finset.mem_union] at he_12
        rcases he_12 with h1 | h2
        · exact Finset.disjoint_left.mp h_disj13 h1 he_M3
        · exact Finset.disjoint_left.mp h_disj23 h2 he_M3

      · intro h_empty
        -- h_empty is the statement `e ∈ ∅`.
        -- We change the goal to `False` and let `simp` evaluate the contradiction.
        exfalso
        revert h_empty
        simp

    -- Step B: If S is empty, M4 is just a single edge
    have hM4_singleton : M4 = {e_cross} := by
      rw [hM4_eq, hS_empty]
      rfl

    -- Step C: Use the cardinality lemma to trigger a contradiction
    have hV_card := card_eq_two_mul_card_matching hM4
    have hM4_card : M4.card = 1 := by
      rw [hM4_singleton]
      exact Finset.card_singleton e_cross

    -- We now have `|V| = 2 * 1 = 2` but `|V| >= 6`. Omega solves this instantly.
    rw [hM4_card] at hV_card
    omega


/-- Distinctness Bound for 2-Chord Cases: M4 uses exactly two edges from M3 (and the rest from M1/M2).
    Because |V| >= 6, a perfect matching has >= 3 edges, so M4 cannot be M3. -/
lemma fourth_matching_distinctness_two_chords (M1 M2 M3 M4 : Finset (Sym2 V))
    (hV : Fintype.card V ≥ 6)
    (hM4 : IsPerfectMatching M4)
    (h_disj13 : Disjoint M1 M3) (h_disj23 : Disjoint M2 M3)
    (e1 e2 : Sym2 V) (he1 : e1 ∈ M3)
    (S : Finset (Sym2 V)) (hS_sub : S ⊆ M1 ∪ M2)
    (hM4_eq : M4 = {e1, e2} ∪ S) :
    M4 ≠ M1 ∧ M4 ≠ M2 ∧ M4 ≠ M3 := by

  refine ⟨?_, ?_, ?_⟩

  · -- 1. Prove M4 ≠ M1
    intro h_eq
    -- Extract the fact that e1 is in M4
    have he1_M4 : e1 ∈ M4 := by
      rw [hM4_eq]
      apply Finset.mem_union_left
      exact Finset.mem_insert_self e1 {e2}
    -- Substitute M4 for M1
    rw [h_eq] at he1_M4
    -- e1 is in M3, so by disjointness it cannot be in M1
    have h_not_M1 : e1 ∉ M1 := Finset.disjoint_right.mp h_disj13 he1
    exact h_not_M1 he1_M4

  · -- 2. Prove M4 ≠ M2
    intro h_eq
    have he1_M4 : e1 ∈ M4 := by
      rw [hM4_eq]
      apply Finset.mem_union_left
      exact Finset.mem_insert_self e1 {e2}
    rw [h_eq] at he1_M4
    have h_not_M2 : e1 ∉ M2 := Finset.disjoint_right.mp h_disj23 he1
    exact h_not_M2 he1_M4

  · -- 3. Prove M4 ≠ M3
    intro h_eq

    -- Step A: Show S must be entirely empty (Using our robust exfalso method)
    have hS_empty : S = ∅ := by
      ext e
      constructor
      · intro he_S
        exfalso
        have he_12 : e ∈ M1 ∪ M2 := hS_sub he_S
        have he_M4 : e ∈ M4 := by
          rw [hM4_eq]
          exact Finset.mem_union_right _ he_S
        -- Since M4 = M3, e must be in M3
        have he_M3 : e ∈ M3 := by rwa [← h_eq]
        -- e is in M1 U M2, but M3 is disjoint from both!
        rw [Finset.mem_union] at he_12
        rcases he_12 with h1 | h2
        · exact Finset.disjoint_left.mp h_disj13 h1 he_M3
        · exact Finset.disjoint_left.mp h_disj23 h2 he_M3
      · intro h_empty
        exfalso
        revert h_empty
        simp

    -- Step B: Bound the maximum size of M4
    have hM4_two : M4.card ≤ 2 := by
      -- M4.card is bounded by the sum of the two sets
      have h_union_bound := Finset.card_union_le ({e1, e2} : Finset (Sym2 V)) S

      -- S is empty, so its size is 0
      have h_S_card : S.card = 0 := by rw [hS_empty, Finset.card_empty]

      -- {e1, e2} size is bounded by 2
      have h_insert_bound := Finset.card_insert_le e1 ({e2} : Finset (Sym2 V))
      have h_sing_card : ({e2} : Finset (Sym2 V)).card = 1 := Finset.card_singleton e2

      -- Substitute M4 and let omega crush the inequalities
      rw [hM4_eq]
      omega

    -- Step C: Use the cardinality lemma to trigger a contradiction
    have hV_card := card_eq_two_mul_card_matching hM4

    -- We now have |V| = 2 * |M4| <= 4, but |V| >= 6. Omega solves this effortlessly.
    omega

/-!
================================================================================
6. THE PATH MATCHER API (PHASE 3)
Translates ZMod parity arithmetic back into graph matchings.
================================================================================
-/

/-- The Path Matcher: If two vertices on the Hamiltonian cycle have opposite
    colors (parities), the internal arc between them contains an Even number
    of vertices and can be perfectly matched strictly using M1 and M2. -/
lemma matchable_arc_of_opposite_colors {m : ℕ} [NeZero (2 * m)] {M1 M2 : Finset (Sym2 V)}
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (H : HamiltonianZModEquiv M1 M2 (2 * m)) (a b : V)
    (h_diff_colors : (H.equiv a).val % 2 ≠ (H.equiv b).val % 2) :
    IsMatchableArc H a b := by

  unfold IsMatchableArc
  let ka := H.equiv a
  let kb := H.equiv b
  let U := InternalVertices H a b

  -- Branch on the parity (color) of the starting vertex
  by_cases h_ka_even : ka.val % 2 = 0

  · -- CASE 1: 'a' is Even. The internal arc starts on an Odd vertex, so it is matched by M2.
    let S := M2.filter (fun e => edgeToFinset e ⊆ U)

    -- Prove S is bounded by M1 ∪ M2
    have hS_sub : S ⊆ M1 ∪ M2 := by
      intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_union_right M1 he.1

    use S
    refine ⟨hS_sub, ?_⟩

    -- Use our Generic Tool from Phase 1 to upgrade closure into a Perfect Matching!
    apply isPerfectMatchingOn_of_closed M2 hM2 U

    intro v hv
    -- Prove closure: If v is in the arc, its partner is also in the arc.
    simp only [U, InternalVertices, Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h_between_v : Between ka (H.equiv v) kb := hv.2

    -- 1. Extract the global edge connecting v to its M2 partner
    let partner := matchingEquiv M2 hM2 v
    have h_edge : Sym2.mk (v, partner) ∈ M2 := matchingEquiv_is_edge M2 hM2 v

    -- 2. Pass the edge through the Airlock to get the ZMod mapping
    have h_map := (HamiltonianZModEquiv.map_M2 H) v partner
    rcases h_map.mp h_edge with ⟨k, hk_odd, h_cases⟩

    -- h_cases geometrically binds (H.equiv v) and (H.equiv partner) to the adjacent ZMod coordinates k and k+1.
    -- Because v is strictly Between ka (Even) and kb (Odd), and partners are adjacent,
    -- the partner must also be strictly bounded within the arc!
    -- Pull h_diff_colors into the local 'ka' and 'kb' variables so omega can see the link
    have h_diff : ka.val % 2 ≠ kb.val % 2 := h_diff_colors
    have h_kb_odd : kb.val % 2 = 1 := by omega

    rcases h_cases with ⟨hv_eq, hp_eq⟩ | ⟨hv_eq, hp_eq⟩
    · -- Subcase A: v maps to Odd (k), partner maps to Even (k+1)
      have h_partner_eq : H.equiv partner = H.equiv v + 1 := by
        unfold HamiltonianZModEquiv.equiv
        rw [hv_eq, hp_eq]
      rw [h_partner_eq]
      apply between_add_one_of_neq ka kb (H.equiv v) h_between_v

      -- Prove it doesn't hit the boundary (k+1 is Even, kb is Odd)
      intro h_eq
      -- ONLY unfold h_eq. hv_eq is already in the correct form (H.val v = k)
      unfold HamiltonianZModEquiv.equiv at h_eq

      -- Rewriting hv_eq now perfectly turns `H.val v + 1 = kb` into `k + 1 = kb`.
      rw [hv_eq] at h_eq

      -- Now just rewrite the goal using that equality!
      have hk1_even : (k + 1).val % 2 = 0 := (val_add_one_of_odd k hk_odd).1
      have h_contra : (k + 1).val % 2 = kb.val % 2 := by rw [h_eq]
      rw [hk1_even, h_kb_odd] at h_contra
      omega

    · -- Subcase B: v maps to Even (k+1), partner maps to Odd (k)
      have h_partner_eq : H.equiv partner = H.equiv v - 1 := by
        unfold HamiltonianZModEquiv.equiv
        rw [hv_eq, hp_eq]
        ring
      rw [h_partner_eq]
      apply between_sub_one_of_neq ka kb (H.equiv v) h_between_v

      -- Prove it doesn't hit the boundary (k is Odd, ka is Even)
      -- Prove it doesn't hit the boundary
      intro h_eq
      -- ONLY unfold h_eq
      unfold HamiltonianZModEquiv.equiv at h_eq

      -- Turns `H.val v - 1 = ka` into `k + 1 - 1 = ka`
      rw [hv_eq] at h_eq

      -- Clean up the + 1 - 1
      have h_eq_k : k = ka := by
        calc
          k = k + 1 - 1 := by ring
          _ = ka := h_eq

      -- Rewrite the goal and let omega finish it
      have h_contra : k.val % 2 = ka.val % 2 := by rw [h_eq_k]
      rw [hk_odd, h_ka_even] at h_contra
      omega

  · -- CASE 2: 'a' is Odd. The internal arc starts on an Even vertex, so it is matched by M1.
    let S := M1.filter (fun e => edgeToFinset e ⊆ U)

    -- Prove S is bounded by M1 ∪ M2
    have hS_sub : S ⊆ M1 ∪ M2 := by
      intro e he
      rw [Finset.mem_filter] at he
      exact Finset.mem_union_left M2 he.1

    use S
    refine ⟨hS_sub, ?_⟩

    -- Use our Generic Tool from Phase 1 to upgrade closure into a Perfect Matching!
    apply isPerfectMatchingOn_of_closed M1 hM1 U

    intro v hv
    -- Prove closure: If v is in the arc, its M1 partner is also in the arc.
    simp only [U, InternalVertices, Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h_between_v : Between ka (H.equiv v) kb := hv.2

    -- 1. Extract the global edge connecting v to its M1 partner
    let partner := matchingEquiv M1 hM1 v
    have h_edge : Sym2.mk (v, partner) ∈ M1 := matchingEquiv_is_edge M1 hM1 v

    -- 2. Pass the edge through the Airlock to get the ZMod mapping
    have h_map := (HamiltonianZModEquiv.map_M1 H) v partner
    rcases h_map.mp h_edge with ⟨k, hk_even, h_cases⟩

    -- Exactly as in Case 1, the topological bounds of `Between` prevent adjacent matched vertices
    -- from escaping the arc.
    -- Pull the negation of the if-statement and the color diff into local variables
    have h_ka_not_even : ¬(ka.val % 2 = 0) := h_ka_even
    have h_diff : ka.val % 2 ≠ kb.val % 2 := h_diff_colors

    have h_ka_odd : ka.val % 2 = 1 := by omega
    have h_kb_even : kb.val % 2 = 0 := by omega

    rcases h_cases with ⟨hv_eq, hp_eq⟩ | ⟨hv_eq, hp_eq⟩
    · -- Subcase A: v maps to Even (k), partner maps to Odd (k+1)
      have h_partner_eq : H.equiv partner = H.equiv v + 1 := by
        unfold HamiltonianZModEquiv.equiv
        rw [hv_eq, hp_eq]
      rw [h_partner_eq]
      apply between_add_one_of_neq ka kb (H.equiv v) h_between_v

      -- Prove it doesn't hit the boundary (k+1 is Odd, kb is Even)
      intro h_eq
      -- ONLY unfold h_eq
      unfold HamiltonianZModEquiv.equiv at h_eq

      -- Turns `H.val v + 1 = kb` into `k + 1 = kb`
      rw [hv_eq] at h_eq

      -- Now just rewrite the goal using that equality!
      have hk1_odd : (k + 1).val % 2 = 1 := by
        have h_val := val_add_one_of_even k hk_even
        rw [h_val]
        omega
      have h_contra : (k + 1).val % 2 = kb.val % 2 := by rw [h_eq]
      rw [hk1_odd, h_kb_even] at h_contra
      omega

    · -- Subcase B: v maps to Odd (k+1), partner maps to Even (k)
      have h_partner_eq : H.equiv partner = H.equiv v - 1 := by
        unfold HamiltonianZModEquiv.equiv
        rw [hv_eq, hp_eq]
        ring
      rw [h_partner_eq]
      apply between_sub_one_of_neq ka kb (H.equiv v) h_between_v

      -- Prove it doesn't hit the boundary (k is Even, ka is Odd)
      intro h_eq
      -- ONLY unfold h_eq
      unfold HamiltonianZModEquiv.equiv at h_eq

      -- Turns `H.val v - 1 = ka` into `k + 1 - 1 = ka`
      rw [hv_eq] at h_eq

      -- Clean up the + 1 - 1
      have h_eq_k : k = ka := by
        calc
          k = k + 1 - 1 := by ring
          _ = ka := h_eq

      -- Rewrite the goal and let omega finish it
      have h_contra : k.val % 2 = ka.val % 2 := by rw [h_eq_k]
      rw [hk_even, h_ka_odd] at h_contra
      omega

/-- The topology of crossing monochromatic chords guarantees that the remaining
    unmatched vertices form four internal arcs with opposite-parity endpoints,
    meaning their union can be perfectly matched strictly by M1 ∪ M2. -/
lemma matchable_interior_of_crossing_mono_chords {m : ℕ} [NeZero (2 * m)]
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (H : HamiltonianZModEquiv M1 M2 (2 * m))
    (e1 e2 : Sym2 V) (u1 v1 u2 v2 : V)
    (he1_eq : e1 = Sym2.mk (u1, v1)) (he2_eq : e2 = Sym2.mk (u2, v2))
    (h_mono0 : (H.equiv u1).val % 2 = 0 ∧ (H.equiv v1).val % 2 = 0)
    (h_mono1 : (H.equiv u2).val % 2 = 1 ∧ (H.equiv v2).val % 2 = 1)
    (h_cross : Crosses (H.equiv u1) (H.equiv v1) (H.equiv u2) (H.equiv v2)) :
    ∃ S ⊆ M1 ∪ M2, IsPerfectMatchingOn (Finset.univ \ (edgeToFinset e1 ∪ edgeToFinset e2)) S := by

  -- Extract the four parities explicitly
  have h_u1_even : (H.equiv u1).val % 2 = 0 := h_mono0.1
  have h_v1_even : (H.equiv v1).val % 2 = 0 := h_mono0.2
  have h_u2_odd  : (H.equiv u2).val % 2 = 1 := h_mono1.1
  have h_v2_odd  : (H.equiv v2).val % 2 = 1 := h_mono1.2

  unfold Crosses at h_cross
  rcases h_cross with ⟨h_u1_u2_v1, h_v1_v2_u1⟩ | ⟨h_u1_v2_v1, h_v1_u2_u1⟩

  · -- CASE 1: The cyclic order is u1 -> u2 -> v1 -> v2
    -- 1. Extract the matchings for the 4 alternating arcs
    have h_diff_u1_u2 : (H.equiv u1).val % 2 ≠ (H.equiv u2).val % 2 := by rw [h_u1_even, h_u2_odd]; omega
    have h_match1 := matchable_arc_of_opposite_colors hM1 hM2 H u1 u2 h_diff_u1_u2
    rcases h_match1 with ⟨S1, hS1_sub, hS1_pm⟩

    have h_diff_u2_v1 : (H.equiv u2).val % 2 ≠ (H.equiv v1).val % 2 := by rw [h_u2_odd, h_v1_even]; omega
    have h_match2 := matchable_arc_of_opposite_colors hM1 hM2 H u2 v1 h_diff_u2_v1
    rcases h_match2 with ⟨S2, hS2_sub, hS2_pm⟩

    have h_diff_v1_v2 : (H.equiv v1).val % 2 ≠ (H.equiv v2).val % 2 := by rw [h_v1_even, h_v2_odd]; omega
    have h_match3 := matchable_arc_of_opposite_colors hM1 hM2 H v1 v2 h_diff_v1_v2
    rcases h_match3 with ⟨S3, hS3_sub, hS3_pm⟩

    have h_diff_v2_u1 : (H.equiv v2).val % 2 ≠ (H.equiv u1).val % 2 := by rw [h_v2_odd, h_u1_even]; omega
    have h_match4 := matchable_arc_of_opposite_colors hM1 hM2 H v2 u1 h_diff_v2_u1
    rcases h_match4 with ⟨S4, hS4_sub, hS4_pm⟩

    -- 2. Glue the matchings together in pairs to perfectly match our disjointness tree
    let S := (S1 ∪ S2) ∪ (S3 ∪ S4)
    use S

    -- 3. Prove S is bounded by M1 U M2
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [S, Finset.mem_union] at he
      rcases he with (h1 | h2) | (h3 | h4)
      · exact hS1_sub h1
      · exact hS2_sub h2
      · exact hS3_sub h3
      · exact hS4_sub h4

    -- 4. Stitch the Perfect Matchings together using our Match Stitcher!
    have h_partition := zmod_partition_four_arcs_edges H e1 e2 u1 v1 u2 v2
      he1_eq he2_eq h_u1_u2_v1 h_v1_v2_u1

    rcases h_partition with ⟨h_disj12, h_disj34, h_disj_halves, h_arcs_eq⟩

    have h_pm12 := IsPerfectMatchingOn_union h_disj12 hS1_pm hS2_pm
    have h_pm34 := IsPerfectMatchingOn_union h_disj34 hS3_pm hS4_pm
    have h_pm_all := IsPerfectMatchingOn_union h_disj_halves h_pm12 h_pm34

    -- 5. Rewrite the domain to target the missing vertices and return the glued matching!
    rw [← h_arcs_eq]
    exact h_pm_all

  · -- CASE 2: The cyclic order is u1 -> v2 -> v1 -> u2
    -- (The exact same structure, just swapping u2 and v2)
    have h_diff_u1_v2 : (H.equiv u1).val % 2 ≠ (H.equiv v2).val % 2 := by rw [h_u1_even, h_v2_odd]; omega
    have h_match1 := matchable_arc_of_opposite_colors hM1 hM2 H u1 v2 h_diff_u1_v2
    rcases h_match1 with ⟨S1, hS1_sub, hS1_pm⟩

    have h_diff_v2_v1 : (H.equiv v2).val % 2 ≠ (H.equiv v1).val % 2 := by rw [h_v2_odd, h_v1_even]; omega
    have h_match2 := matchable_arc_of_opposite_colors hM1 hM2 H v2 v1 h_diff_v2_v1
    rcases h_match2 with ⟨S2, hS2_sub, hS2_pm⟩

    have h_diff_v1_u2 : (H.equiv v1).val % 2 ≠ (H.equiv u2).val % 2 := by rw [h_v1_even, h_u2_odd]; omega
    have h_match3 := matchable_arc_of_opposite_colors hM1 hM2 H v1 u2 h_diff_v1_u2
    rcases h_match3 with ⟨S3, hS3_sub, hS3_pm⟩

    have h_diff_u2_u1 : (H.equiv u2).val % 2 ≠ (H.equiv u1).val % 2 := by rw [h_u2_odd, h_u1_even]; omega
    have h_match4 := matchable_arc_of_opposite_colors hM1 hM2 H u2 u1 h_diff_u2_u1
    rcases h_match4 with ⟨S4, hS4_sub, hS4_pm⟩

    let S := (S1 ∪ S2) ∪ (S3 ∪ S4)
    use S

    refine ⟨?_, ?_⟩
    · intro e he
      simp only [S, Finset.mem_union] at he
      rcases he with (h1 | h2) | (h3 | h4)
      · exact hS1_sub h1
      · exact hS2_sub h2
      · exact hS3_sub h3
      · exact hS4_sub h4

    -- 4. Stitch the Perfect Matchings together using our Match Stitcher!
    have he2_flip := sym2_flip_eq e2 he2_eq
    have h_partition := zmod_partition_four_arcs_edges H e1 e2 u1 v1 v2 u2
      he1_eq he2_flip h_u1_v2_v1 h_v1_u2_u1

    rcases h_partition with ⟨h_disj12, h_disj34, h_disj_halves, h_arcs_eq⟩

    have h_pm12 := IsPerfectMatchingOn_union h_disj12 hS1_pm hS2_pm
    have h_pm34 := IsPerfectMatchingOn_union h_disj34 hS3_pm hS4_pm
    have h_pm_all := IsPerfectMatchingOn_union h_disj_halves h_pm12 h_pm34

    -- 5. Rewrite the domain to target the missing vertices and return the glued matching!
    rw [← h_arcs_eq]
    exact h_pm_all



/-!
================================================================================
7. MAIN LEMMAS (PHASE 4)
Purpose: The discrete geometric cases, isolated from global graph states.
================================================================================
-/

/-- CASE 1: If the graph is not Hamiltonian, we swap a short cycle. -/
lemma fourth_matching_of_short_cycle (M1 M2 M3 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2)
    (h_disj12 : Disjoint M1 M2) (h_disj23 : Disjoint M2 M3)
    (h_not_ham : ¬ isHamiltonian M1 M2 hM1 hM2) :
    HasFourthMatching M1 M2 M3 := by

  -- 1. Unpack the negation of the Hamiltonian property
  unfold isHamiltonian at h_not_ham
  push_neg at h_not_ham

  -- We extract two vertices: 'a' (the start of a cycle) and 'b' (a vertex strictly outside a's cycle)
  rcases h_not_ham with ⟨a, b, h_not_cycle_a, h_not_cycle_M1a⟩

  -- 2. Define our isolated component U (the short cycle containing 'a')
  let U_even := JumpOrbit M1 M2 hM1 hM2 a
  let U_odd := JumpOrbit M1 M2 hM1 hM2 (matchingEquiv M1 hM1 a)
  let U := U_even ∪ U_odd

  -- 3. Prove U is non-empty (it contains 'a' at step 0)
  have hU_nonempty : U.Nonempty := by
    use a
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ a, ?_⟩
    use 0
    exact rfl

  -- 4. Prove U is strictly smaller than the whole graph (it does not contain 'b')
  have hU_strict : U ≠ Finset.univ := by
    intro h_eq
    have hb_in : b ∈ U := by
      rw [h_eq]
      exact Finset.mem_univ b

    -- Add U, U_even, and U_odd directly to the simp list to unfold the `let` bindings!
    simp only [U, U_even, U_odd, Finset.mem_union, JumpOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hb_in

    rcases hb_in with hb_even | hb_odd
    · exact h_not_cycle_a hb_even
    · exact h_not_cycle_M1a hb_odd

  -- 5. Extract S1 and S2: The edges of M1 and M2 strictly contained inside U
  --    We use `edgeToFinset` to safely check subset inclusion without Sym2 API headaches.
  let S1 := M1.filter (fun e => edgeToFinset e ⊆ U)
  let S2 := M2.filter (fun e => edgeToFinset e ⊆ U)

  have hS1_sub : S1 ⊆ M1 := Finset.filter_subset _ _
  have hS2_sub : S2 ⊆ M2 := Finset.filter_subset _ _

  -- 6. Hand the pieces over to our generic Surgery Lemma
  apply fourth_matching_of_swappable_component M1 M2 M3 hM1 h_disj12 h_disj23
    U hU_nonempty hU_strict S1 S2 hS1_sub hS2_sub

  · -- Prove S1 perfectly matches U using our closure lemma
    apply isPerfectMatchingOn_of_closed M1 hM1 U
    intro v hv
    exact orbit_union_closed_m1 M1 M2 hM1 hM2 a v hv

  · -- Prove S2 perfectly matches U using our closure lemma
    apply isPerfectMatchingOn_of_closed M2 hM2 U
    intro v hv
    exact orbit_union_closed_m2 M1 M2 hM1 hM2 a v hv

/-- CASE 2a: A cross-color chord perfectly matches the two internal arcs it creates. -/
lemma fourth_matching_of_cross_color_chord (M1 M2 M3 : Finset (Sym2 V)) {m : ℕ} [NeZero (2 * m)]
    (hV : Fintype.card V ≥ 6)
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2) (hM3 : IsPerfectMatching M3)
    (h_disj13 : Disjoint M1 M3) (h_disj23 : Disjoint M2 M3)
    (H : HamiltonianZModEquiv M1 M2 (2 * m))
    (e_cross : Sym2 V) (he_in : e_cross ∈ M3) (h_cross_color : IsCrossColorChord H e_cross) :
    HasFourthMatching M1 M2 M3 := by

  -- 1. Unpack the chord into its two endpoints
  rcases h_cross_color with ⟨u, v, he_eq, h_diff_color⟩

  -- Prove the endpoints are distinct (because M3 is a valid matching, it has no self-loops)
  have h_neq : u ≠ v := by
    intro h_eq_uv
    have h_loop : Sym2.mk (u, u) ∈ M3 := by
      -- Rewrite backward to replace 'v' with 'u', giving e_cross = Sym2.mk (u, u)
      rw [← h_eq_uv] at he_eq
      -- Now rwa perfectly produces Sym2.mk (u, u) ∈ M3 and matches the goal
      rwa [he_eq] at he_in
    exact hM3.2.2 _ h_loop (Sym2.mk_isDiag_iff.mpr rfl)

  -- 2. Extract the topology of the circle split by this chord
  have h_part := zmod_partition_of_chord H u v h_neq
  rcases h_part with ⟨h_disj_arcs, h_disj_uv_arcs, h_univ_eq⟩

  let Arc1 := InternalVertices H u v
  let Arc2 := InternalVertices H v u

  -- 3. Match Arc 1
  have h_match1 : IsMatchableArc H u v := matchable_arc_of_opposite_colors hM1 hM2 H u v h_diff_color
  rcases h_match1 with ⟨S1, hS1_sub, hS1_pm⟩

  -- 4. Match Arc 2 (we use ne_comm to flip the color inequality for the reverse arc)
  have h_diff_color_rev : (H.equiv v).val % 2 ≠ (H.equiv u).val % 2 := ne_comm.mp h_diff_color
  have h_match2 : IsMatchableArc H v u := matchable_arc_of_opposite_colors hM1 hM2 H v u h_diff_color_rev
  rcases h_match2 with ⟨S2, hS2_sub, hS2_pm⟩

  -- 5. Glue the two arcs together
  let S := S1 ∪ S2
  have hS_pm : IsPerfectMatchingOn (Arc1 ∪ Arc2) S :=
    IsPerfectMatchingOn_union h_disj_arcs hS1_pm hS2_pm

  -- 6. Match the chord endpoints
  have h_edge_pm : IsPerfectMatchingOn {u, v} {e_cross} :=
    isPerfectMatchingOn_edge e_cross u v he_eq h_neq

  -- 7. Glue the chord to the matched arcs to form M4
  let M4 := insert e_cross S
  have hM4_eq : M4 = {e_cross} ∪ S := rfl

  have hM4_pmo : IsPerfectMatchingOn ({u, v} ∪ (Arc1 ∪ Arc2)) M4 := by
    rw [hM4_eq]
    exact IsPerfectMatchingOn_union h_disj_uv_arcs h_edge_pm hS_pm

  -- Upgrade M4 to a global IsPerfectMatching because the vertices cover univ
  have hM4_pm : IsPerfectMatching M4 := by
    unfold IsPerfectMatching
    rwa [h_univ_eq] at hM4_pmo

  -- 8. Prove M4 is a subset of M1 U M2 U M3
  have hM4_sub : M4 ⊆ M1 ∪ M2 ∪ M3 := by
    intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | heS
    · -- The chord is in M3
      exact Finset.mem_union_right _ he_in
    · -- The arcs are in M1 U M2
      rw [Finset.mem_union] at heS
      have he_12 : e ∈ M1 ∪ M2 := by
        rcases heS with h1 | h2
        · exact hS1_sub h1
        · exact hS2_sub h2
      exact Finset.mem_union_left _ he_12

  -- 9. Evaluate distinctness using our single-chord bound
  have hS_sub_12 : S ⊆ M1 ∪ M2 := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with h1 | h2
    · exact hS1_sub h1
    · exact hS2_sub h2

  have h_distinct := fourth_matching_distinctness_single_chord M1 M2 M3 M4 hV hM4_pm h_disj13 h_disj23 e_cross he_in S hS_sub_12 rfl

  -- 10. Conclude
  use M4


/-- CASE 2b: A crossing between a MonoColor 0 chord and a MonoColor 1 chord
    perfectly matches the four internal arcs they create. -/
lemma fourth_matching_of_crossing_mono_chords (M1 M2 M3 : Finset (Sym2 V)) {m : ℕ} [NeZero (2 * m)]
    (hV : Fintype.card V ≥ 6)
    (hM1 : IsPerfectMatching M1) (hM2 : IsPerfectMatching M2) (hM3 : IsPerfectMatching M3)
    (h_disj13 : Disjoint M1 M3) (h_disj23 : Disjoint M2 M3)
    (H : HamiltonianZModEquiv M1 M2 (2 * m))
    (e1 : Sym2 V) (he1 : e1 ∈ M3) (hv1 : IsMonoColor0Chord H e1)
    (e2 : Sym2 V) (he2 : e2 ∈ M3) (hv2 : IsMonoColor1Chord H e2)
    (h_cross : Crosses (H.equiv e1.out.1) (H.equiv e1.out.2) (H.equiv e2.out.1) (H.equiv e2.out.2)) :
    HasFourthMatching M1 M2 M3 := by

  -- 1. Unpack the Even chord (e1) using native endpoints to match h_cross
  let u1 := e1.out.1
  let v1 := e1.out.2
  have he1_eq : e1 = Sym2.mk (u1, v1) := by
    let e_quot : Quotient (Sym2.Rel.setoid V) := e1
    exact (Quotient.out_eq e_quot).symm

  have h_mono0_parts : (H.equiv u1).val % 2 = 0 ∧ (H.equiv v1).val % 2 = 0 := by
    rcases hv1 with ⟨u, v, h_eq, hu, hv⟩
    have h_mk : Sym2.mk (u1, v1) = Sym2.mk (u, v) := by rw [← he1_eq, h_eq]
    have h_cases := (mk_eq_mk_iff_sym2 _ _ _ _).mp h_mk
    rcases h_cases with ⟨h_u, h_v⟩ | ⟨h_u, h_v⟩
    · rw [h_u, h_v]; exact ⟨hu, hv⟩
    · rw [h_u, h_v]; exact ⟨hv, hu⟩

  -- 2. Unpack the Odd chord (e2) using native endpoints to match h_cross
  let u2 := e2.out.1
  let v2 := e2.out.2
  have he2_eq : e2 = Sym2.mk (u2, v2) := by
    let e_quot : Quotient (Sym2.Rel.setoid V) := e2
    exact (Quotient.out_eq e_quot).symm

  have h_mono1_parts : (H.equiv u2).val % 2 = 1 ∧ (H.equiv v2).val % 2 = 1 := by
    rcases hv2 with ⟨u, v, h_eq, hu, hv⟩
    have h_mk : Sym2.mk (u2, v2) = Sym2.mk (u, v) := by rw [← he2_eq, h_eq]
    have h_cases := (mk_eq_mk_iff_sym2 _ _ _ _).mp h_mk
    rcases h_cases with ⟨h_u, h_v⟩ | ⟨h_u, h_v⟩
    · rw [h_u, h_v]; exact ⟨hu, hv⟩
    · rw [h_u, h_v]; exact ⟨hv, hu⟩

  -- 3. Prove e1 and e2 are distinct chords based on their colors
  have h_e_neq : e1 ≠ e2 := by
    intro h_eq
    have h_mk : Sym2.mk (u1, v1) = Sym2.mk (u2, v2) := by rw [← he1_eq, h_eq, he2_eq]
    have h_cases := (mk_eq_mk_iff_sym2 _ _ _ _).mp h_mk
    rcases h_cases with ⟨hu, _⟩ | ⟨hu, _⟩
    · have h1 := h_mono0_parts.1
      have h2 := h_mono1_parts.1
      rw [hu] at h1
      omega
    · have h1 := h_mono0_parts.1
      have h2 := h_mono1_parts.2
      rw [hu] at h1
      omega

  -- 4. Prove their endpoints are disjoint (because M3 is a valid matching)
  have h_disj_e1_e2 : Disjoint (edgeToFinset e1) (edgeToFinset e2) :=
    edgeToFinset_disjoint_of_ne hM3 he1 he2 h_e_neq

  have h_loop1 : ¬ e1.IsDiag := fun hd => hM3.2.2 e1 he1 hd
  have h_loop2 : ¬ e2.IsDiag := fun hd => hM3.2.2 e2 he2 hd

  -- 5. Match the four endpoints using the two chords
  have h_chords_pm : IsPerfectMatchingOn (edgeToFinset e1 ∪ edgeToFinset e2) {e1, e2} :=
    isPerfectMatchingOn_two_edges e1 e2 h_disj_e1_e2 h_loop1 h_loop2

  -- 6. Extract the topological matching for the four internal arcs
  have h_interior := matchable_interior_of_crossing_mono_chords hM1 hM2 H e1 e2 u1 v1 u2 v2
    he1_eq he2_eq h_mono0_parts h_mono1_parts h_cross
  rcases h_interior with ⟨S, hS_sub, hS_pm⟩

  -- 7. Glue the chords to the matched interior using our Complement Stitcher
  let M4 := ({e1, e2} : Finset (Sym2 V)) ∪ S
  have hM4_pm : IsPerfectMatching M4 := IsPerfectMatching_of_compl h_chords_pm hS_pm

  -- 8. Prove M4 is a subset of M1 U M2 U M3
  have hM4_sub : M4 ⊆ M1 ∪ M2 ∪ M3 := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with he_chords | he_arcs
    · -- It's one of the two M3 chords
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_chords
      have he_in3 : e ∈ M3 := by rcases he_chords with rfl | rfl <;> assumption
      exact Finset.mem_union_right _ he_in3
    · -- It's from the interior matching
      have he_12 : e ∈ M1 ∪ M2 := hS_sub he_arcs
      exact Finset.mem_union_left _ he_12

  -- 9. Evaluate distinctness using our double-chord bound
  have h_distinct := fourth_matching_distinctness_two_chords M1 M2 M3 M4 hV hM4_pm
    h_disj13 h_disj23 e1 e2 he1 S hS_sub rfl

  -- 10. Conclude
  use M4

omit [DecidableEq V] in
/-- Extraction: If a Hamiltonian graph has no cross-color chords in M3,
    it MUST contain two crossing monochromatic chords of opposite colors. -/
lemma exists_crossing_mono_chords_of_no_cross_color (M1 M2 M3 : Finset (Sym2 V)) {m : ℕ} [NeZero (2 * m)]
    (hV : Fintype.card V ≥ 6)
    (hM3 : IsPerfectMatching M3)
    (H : HamiltonianZModEquiv M1 M2 (2 * m))
    (h_no_cross_color : ∀ e ∈ M3, ¬ IsCrossColorChord H e) :
    ∃ e1 ∈ M3, ∃ e2 ∈ M3,
      IsMonoColor0Chord H e1 ∧
      IsMonoColor1Chord H e2 ∧
      Crosses (H.equiv e1.out.1) (H.equiv e1.out.2) (H.equiv e2.out.1) (H.equiv e2.out.2) := by

  have h_m_ge_3 : m ≥ 3 := by
    have h1 := HamiltonianZModEquiv.hV H
    omega

  -- 1. Construct the mapping bridge from `Sym2` into `ZMod` chords
  let toPair (e : Sym2 V) : ZMod (2 * m) × ZMod (2 * m) := (H.equiv e.out.1, H.equiv e.out.2)
  let chords := M3.image toPair

  -- Prove the chords are purely monochromatic in the ZMod plane
  have h_no_cross_zmod : ∀ c ∈ chords, c.1.val % 2 = c.2.val % 2 := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩
    dsimp [toPair]
    have h_not_cross := h_no_cross_color e he
    unfold IsCrossColorChord at h_not_cross
    push_neg at h_not_cross
    have h_out : e = Sym2.mk (e.out.1, e.out.2) := by
      let e_quot : Quotient (Sym2.Rel.setoid V) := e
      exact (Quotient.out_eq e_quot).symm
    exact h_not_cross e.out.1 e.out.2 h_out

  -- Prove no chords loop
  have h_no_loops_zmod : ∀ c ∈ chords, c.1 ≠ c.2 := by
    intro c hc
    rw [Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩
    dsimp [toPair]
    intro h_eq
    have h_eq_v : e.out.1 = e.out.2 := Equiv.injective H.equiv h_eq
    have h_out : e = Sym2.mk (e.out.1, e.out.2) := by
      let e_quot : Quotient (Sym2.Rel.setoid V) := e
      exact (Quotient.out_eq e_quot).symm
    rw [← h_eq_v] at h_out
    have h_loop : Sym2.mk (e.out.1, e.out.1) ∈ M3 := by
      rw [← h_out]
      exact he
    exact hM3.2.2 _ h_loop (Sym2.mk_isDiag_iff.mpr rfl)

  -- Prove every vertex is touched by exactly one chord
  have h_match_zmod : ∀ x : ZMod (2 * m), ∃! c ∈ chords, x = c.1 ∨ x = c.2 := by
    intro x
    let v := H.equiv.symm x
    rcases hM3.1 v (Finset.mem_univ v) with ⟨e, ⟨he_in, hv_in⟩, he_uniq⟩
    have h_x_eq : x = H.equiv v := by simp [v]

    have hv_cases : v = e.out.1 ∨ v = e.out.2 := by
      have h_out : e = Sym2.mk (e.out.1, e.out.2) := by
        let e_quot : Quotient (Sym2.Rel.setoid V) := e
        exact (Quotient.out_eq e_quot).symm
      rw [h_out, Sym2.mem_iff] at hv_in
      exact hv_in

    have h_c_match : x = (toPair e).1 ∨ x = (toPair e).2 := by
      dsimp [toPair]
      rcases hv_cases with h_v1 | h_v2
      · left; rw [h_v1] at h_x_eq; exact h_x_eq
      · right; rw [h_v2] at h_x_eq; exact h_x_eq

    refine ⟨toPair e, ⟨Finset.mem_image_of_mem toPair he_in, h_c_match⟩, ?_⟩
    rintro c ⟨hc_in, hx_c⟩
    rw [Finset.mem_image] at hc_in
    rcases hc_in with ⟨e', he'_in, rfl⟩
    dsimp [toPair] at hx_c ⊢

    have hv_in_e' : v ∈ e' := by
      have h_out' : e' = Sym2.mk (e'.out.1, e'.out.2) := by
        let e_quot : Quotient (Sym2.Rel.setoid V) := e'
        exact (Quotient.out_eq e_quot).symm
      rw [h_out', Sym2.mem_iff]
      rcases hx_c with hx1 | hx2
      · left; apply Equiv.injective H.equiv; rw [← h_x_eq, hx1]
      · right; apply Equiv.injective H.equiv; rw [← h_x_eq, hx2]

    have he'_eq_e : e' = e := he_uniq e' ⟨he'_in, hv_in_e'⟩
    rw [he'_eq_e]

  -- 2. Use the Pure ZMod Pigeonhole lemma
  obtain ⟨c1, hc1, c2, hc2, hc1_even, hc2_odd, h_cross⟩ :=
    mono_chords_force_crossing_zmod h_m_ge_3 chords h_no_cross_zmod h_no_loops_zmod h_match_zmod

  rw [Finset.mem_image] at hc1 hc2
  rcases hc1 with ⟨e1, he1_in, rfl⟩
  rcases hc2 with ⟨e2, he2_in, rfl⟩

  -- 3. Translate the ZMod chords back into formal MonoColor Sym2 chords
  have h_mono0 : IsMonoColor0Chord H e1 := by
    unfold IsMonoColor0Chord
    use e1.out.1, e1.out.2
    have h_out : e1 = Sym2.mk (e1.out.1, e1.out.2) := by
      let e_quot : Quotient (Sym2.Rel.setoid V) := e1
      exact (Quotient.out_eq e_quot).symm
    refine ⟨h_out, hc1_even, ?_⟩
    have h_same := h_no_cross_zmod (toPair e1) (Finset.mem_image_of_mem toPair he1_in)
    dsimp [toPair] at h_same
    rw [← h_same]
    exact hc1_even

  have h_mono1 : IsMonoColor1Chord H e2 := by
    unfold IsMonoColor1Chord
    use e2.out.1, e2.out.2
    have h_out : e2 = Sym2.mk (e2.out.1, e2.out.2) := by
      let e_quot : Quotient (Sym2.Rel.setoid V) := e2
      exact (Quotient.out_eq e_quot).symm
    refine ⟨h_out, hc2_odd, ?_⟩
    have h_same := h_no_cross_zmod (toPair e2) (Finset.mem_image_of_mem toPair he2_in)
    dsimp [toPair] at h_same
    rw [← h_same]
    exact hc2_odd

  -- 4. Conclude
  use e1, he1_in, e2, he2_in

/-!
================================================================================
8. MAIN THEOREM
Purpose: The dispatcher. Routes the graph to the correct geometric lemma.
================================================================================
-/

theorem cubic_graph_fourth_matching
    (hV : Fintype.card V ≥ 6)
    (M1 M2 M3 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1)
    (hM2 : IsPerfectMatching M2)
    (hM3 : IsPerfectMatching M3)
    (h_disj12 : Disjoint M1 M2)
    (h_disj13 : Disjoint M1 M3)
    (h_disj23 : Disjoint M2 M3) :
    HasFourthMatching M1 M2 M3 := by

  by_cases h_ham : isHamiltonian M1 M2 hM1 hM2

  · -- The graph is Hamiltonian. Pass through the airlock to ZMod.
    obtain ⟨m, h_ne, ⟨H⟩⟩ := single_orbit_implies_zmod_equiv M1 M2 hV hM1 hM2 h_ham

    by_cases h_cross_color : ∃ e ∈ M3, IsCrossColorChord H e

    · -- CASE 2a: We have a cross-color chord.
      rcases h_cross_color with ⟨e_cross, he_in, h_proof⟩
      exact fourth_matching_of_cross_color_chord M1 M2 M3 hV hM1 hM2 hM3 h_disj13 h_disj23 H e_cross he_in h_proof

    · -- CASE 2b: We have purely monochromatic chords.
      push_neg at h_cross_color

      -- Delegate the heavy ZMod mapping and Pigeonhole extraction to our helper
      obtain ⟨e1, he1_in, e2, he2_in, h_mono0, h_mono1, h_cross⟩ :=
        exists_crossing_mono_chords_of_no_cross_color M1 M2 M3 hV hM3 H h_cross_color

      -- Route directly to Lemma 2b using the extracted chords
      exact fourth_matching_of_crossing_mono_chords M1 M2 M3 hV hM1 hM2 hM3 h_disj13 h_disj23 H e1 he1_in h_mono0 e2 he2_in h_mono1 h_cross

  · -- CASE 1: The graph is not Hamiltonian.
    exact fourth_matching_of_short_cycle M1 M2 M3 hM1 hM2 h_disj12 h_disj23 h_ham

