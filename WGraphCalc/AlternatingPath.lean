
import Mathlib.Tactic.Cases
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import WGraphCalc.Basic
import WGraphCalc.PerfectMatching

open Classical
open Finset Sym2
open PerfectMatchingSum

variable {V : Type*} [DecidableEq V]


-- ============================================================================
-- The Geometric Alternating Path Engine
-- (Strictly topological: no colors, no rings, no weights)
-- ============================================================================

/-- An alternating path starting with an edge from M1, then M2, then M1, etc. -/
inductive AlternatingPath : Finset (Sym2 V) → Finset (Sym2 V) → List V → Prop
| singleton (M1 M2 : Finset (Sym2 V)) (v : V) : AlternatingPath M1 M2 [v]
| step (M1 M2 : Finset (Sym2 V)) (u v : V) (vs : List V)
    (he : s(u, v) ∈ M1)
    (hrest : AlternatingPath M2 M1 (v :: vs)) :
    AlternatingPath M1 M2 (u :: v :: vs)

/-- Extracts the edges of the path. -/
def pathEdges : List V → Finset (Sym2 V)
| [] => ∅
| [_] => ∅
| u :: v :: vs => insert s(u, v) (pathEdges (v :: vs))

/-- Path Surgery: Swaps the edge affiliations strictly along the path (M ⊕ E(P)). -/
def swapPathEdges (M : Finset (Sym2 V)) (P : List V) : Finset (Sym2 V) :=
  (M \ pathEdges P) ∪ (pathEdges P \ M)


/--
Path edges of a reversed list equal path edges of the original list.
    This holds because Sym2 is unordered: s(u,v) = s(v,u).
-/
lemma pathEdges_reverse (P : List V) : pathEdges P.reverse = pathEdges P := by
  induction' n : P.length using Nat.strong_induction_on with n ih generalizing P;
  rcases P with ( _ | ⟨ u, _ | ⟨ v, P ⟩ ⟩ ) <;> simp_all +decide;
  specialize ih ( P.length + 1 ) ( by linarith ) ( P.reverse ++ [ v ] ) ; simp_all +decide [ pathEdges ];
  have h_pathEdges_append : ∀ (L : List V) (u v : V), pathEdges (L ++ [u, v]) = insert s(u, v) (pathEdges (L ++ [u])) := by
    intros L u v; induction' L with L ih generalizing u v <;> simp_all +decide [ pathEdges ] ;
    cases ih <;> simp_all +decide [ pathEdges ];
    · exact Finset.pair_comm _ _;
    · grind;
  grind +splitIndPred

/-
Symmetric difference is involutive: (M ⊕ E) ⊕ E = M.
-/
lemma swapPathEdges_involutive (M : Finset (Sym2 V)) (P : List V) :
    swapPathEdges (swapPathEdges M P) P = M := by
  unfold swapPathEdges;
  grind +splitImp

/-- Membership in a reversed list is equivalent to membership in the original. -/
lemma mem_reverse_toFinset (P : List V) :
    P.reverse.toFinset = P.toFinset := by
  ext v; simp

omit [DecidableEq V] in
/-
getLast of a reversed nonempty list equals head of the original list.
-/
lemma getLast_reverse_eq_head (P : List V) (h : P ≠ []) :
    P.reverse.getLast (by simp [h]) = P.head h := by
  grind +splitImp

omit [DecidableEq V] in
/-
head of a reversed nonempty list equals getLast of the original list.
-/
lemma head_reverse_eq_getLast (P : List V) (h : P ≠ []) :
    P.reverse.head (by simp [h]) = P.getLast h := by
  grind

/-
All edges in an alternating path belong to one of the two matchings.
-/
lemma alternatingPath_edges_mem {M1 M2 : Finset (Sym2 V)} {P : List V}
    (h : AlternatingPath M1 M2 P) :
    ∀ e ∈ pathEdges P, e ∈ M1 ∨ e ∈ M2 := by
  induction' P with u P ih generalizing M1 M2;
  · cases h;
  · rcases P with ( _ | ⟨ v, P ⟩ ) <;> simp_all +decide [ pathEdges ];
    cases h;
    exact ⟨ Or.inl ‹_›, fun e he => Or.symm ( ih ‹_› e he ) ⟩

omit [DecidableEq V] in
/-
The first edge of an alternating path belongs to M1.
-/
lemma alternatingPath_first_edge {M1 M2 : Finset (Sym2 V)} {u v : V} {vs : List V}
    (h : AlternatingPath M1 M2 (u :: v :: vs)) :
    s(u, v) ∈ M1 := by
  cases h ; tauto

/-
Vertices on an alternating path from M1 starting at a vertex in U
    (where M1 is a perfect matching on U) are in U, except possibly the last vertex
    when the path has odd length. More precisely, for an alternating path P for M_U, M_V
    where M_U ∈ PM(U), all M_U edge endpoints are in U.
-/
lemma alternatingPath_M1_vertices_in_U [Fintype V] {M1 : Finset (Sym2 V)} {P : List V}
    {U : Finset V} (h_M1 : M1 ∈ PM U) :
    ∀ e ∈ pathEdges P, e ∈ M1 → ∀ v, v ∈ e → v ∈ U := by
  intro e he hM1 v hv;
  exact (by simpa using (Finset.mem_filter.mp h_M1).2.2.1 e hM1 v hv)


/-- Master Snoc Helper: Because the `step` constructor swaps M1 and M2,
    we MUST prove the Odd and Even parity cases simultaneously.
    We generalize the list L to `P ++ [v]` to allow induction on h_alt. -/
lemma alternatingPath_snoc_helper {M1 M2 : Finset (Sym2 V)} {L : List V}
    (h_alt : AlternatingPath M1 M2 L) :
    (∀ P v, L = P ++ [v] → ∀ u, Odd L.length → Sym2.mk (v, u) ∈ M1 → AlternatingPath M1 M2 (L ++ [u])) ∧
    (∀ P v, L = P ++ [v] → ∀ u, Even L.length → Sym2.mk (v, u) ∈ M2 → AlternatingPath M1 M2 (L ++ [u])) := by
  induction h_alt with
  | singleton M1' M2' x =>
    constructor
    · intro P v h_eq u h_odd he
      have h_v_eq_x : v = x := by
        cases P with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at h_eq
          exact h_eq.symm
        | cons p ps =>
          have h_len := congrArg List.length h_eq
          simp only [List.length_append, List.length_cons] at h_len
          omega
      -- Safely rewrite v to x in our edge hypothesis without deleting x
      rw [h_v_eq_x] at he
      exact AlternatingPath.step M1' M2' x u [] he (AlternatingPath.singleton M2' M1' u)
    · intro P v h_eq u h_even he
      change Even 1 at h_even
      rcases h_even with ⟨k, hk⟩
      omega
  | step M1' M2' x y ys he h_rest ih =>
    -- Pull the shared list logic out into a local helper BEFORE the constructor
    have h_P_cons_helper : ∀ P v, x :: y :: ys = P ++ [v] → ∃ P', P = x :: P' ∧ y :: ys = P' ++ [v] := by
      intro P v h_eq
      cases P with
      | nil =>
        have h_len := congrArg List.length h_eq
        simp only [List.length_cons, List.length_append, List.length_nil, zero_add] at h_len
        omega
      | cons p P' =>
        simp only [List.cons_append, List.cons.injEq] at h_eq
        rcases h_eq with ⟨rfl, h_tail⟩
        use P'

    constructor
    · intro P v h_eq u h_odd he_u
      have h_vs_even : Even (y :: ys).length := by
        change Odd ((y :: ys).length + 1) at h_odd
        rcases h_odd with ⟨k, hk⟩
        use k
        omega

      -- Apply our mini-lemma instead of repeating the proof!
      rcases h_P_cons_helper P v h_eq with ⟨P', _, h_eq_tail⟩

      have h_tail := ih.2 P' v h_eq_tail u h_vs_even he_u
      have h_L_app : (x :: y :: ys) ++ [u] = x :: (y :: (ys ++ [u])) := rfl
      rw [h_L_app]
      have h_tail_eq : (y :: ys) ++ [u] = y :: (ys ++ [u]) := rfl
      rw [h_tail_eq] at h_tail
      exact AlternatingPath.step M1' M2' x y (ys ++ [u]) he h_tail

    · intro P v h_eq u h_even he_u
      have h_vs_odd : Odd (y :: ys).length := by
        change Even ((y :: ys).length + 1) at h_even
        rcases h_even with ⟨k, hk⟩
        use k - 1
        omega

      -- Apply our mini-lemma here too!
      rcases h_P_cons_helper P v h_eq with ⟨P', _, h_eq_tail⟩

      have h_tail := ih.1 P' v h_eq_tail u h_vs_odd he_u
      have h_L_app : (x :: y :: ys) ++ [u] = x :: (y :: (ys ++ [u])) := rfl
      rw [h_L_app]
      have h_tail_eq : (y :: ys) ++ [u] = y :: (ys ++ [u]) := rfl
      rw [h_tail_eq] at h_tail
      exact AlternatingPath.step M1' M2' x y (ys ++ [u]) he h_tail

/-- Appending an edge to an Odd-length alternating path.
    Since it starts with M1, and has odd length (e.g., 1, 3, 5 vertices, meaning 0, 2, 4 edges),
    the NEXT edge must be drawn from M1. -/
lemma alternatingPath_snoc_odd (M1 M2 : Finset (Sym2 V)) (P : List V) (v u : V)
    (h_alt : AlternatingPath M1 M2 (P ++ [v])) (h_odd : Odd (P ++ [v]).length)
    (he : Sym2.mk (v, u) ∈ M1) :
    AlternatingPath M1 M2 ((P ++ [v]) ++ [u]) := by
  exact (alternatingPath_snoc_helper h_alt).1 P v rfl u h_odd he

/-- Appending an edge to an Even-length alternating path.
    Since it starts with M1, and has even length (e.g., 2, 4 vertices, meaning 1, 3 edges),
    the NEXT edge must be drawn from M2. -/
lemma alternatingPath_snoc_even (M1 M2 : Finset (Sym2 V)) (P : List V) (v u : V)
    (h_alt : AlternatingPath M1 M2 (P ++ [v])) (h_even : Even (P ++ [v]).length)
    (he : Sym2.mk (v, u) ∈ M2) :
    AlternatingPath M1 M2 ((P ++ [v]) ++ [u]) := by
  exact (alternatingPath_snoc_helper h_alt).2 P v rfl u h_even he

/-- Master Reverse Helper: Because the `step` constructor swaps M1 and M2,
    we MUST prove the Odd and Even parity cases simultaneously so the
    induction hypothesis has the correct matching order for the tail. -/
lemma alternatingPath_reverse_helper {M1 M2 : Finset (Sym2 V)} (P : List V)
    (h_alt : AlternatingPath M1 M2 P) :
    (Odd P.length → AlternatingPath M2 M1 P.reverse) ∧
    (Even P.length → AlternatingPath M1 M2 P.reverse) := by
  induction h_alt with
  | singleton M1' M2' v =>
    -- Base Case: P = [v], length = 1
    constructor
    · intro _
      -- 1 is Odd. The reverse of [v] is [v].
      exact AlternatingPath.singleton M2' M1' v
    · intro h_even
      -- 1 is not Even. Lean's `decide` tactic natively computes this to False.
      have h_not_even : ¬ Even 1 := by decide
      exact False.elim (h_not_even h_even)

  | step M1' M2' u v vs he hrest ih =>
    -- Inductive Step: P = u :: v :: vs
    constructor
    · intro h_odd_step
      -- If (u :: v :: vs) is Odd, then (v :: vs) is Even.
      have h_vs_even : Even (v :: vs).length := by
        change Odd ((v :: vs).length + 1) at h_odd_step
        -- Unfold Odd definition (∃ k, len + 1 = 2k + 1)
        rcases h_odd_step with ⟨k, hk⟩
        -- Provide the same k to prove Even (len = 2k)
        use k
        omega

      -- Extract the Even induction hypothesis for the tail
      have h_rev_even := ih.2 h_vs_even

      -- Unroll the reverse definition to expose the appending operation
      rw [List.reverse_cons] at h_rev_even

      -- Because Sym2 is undirected, we can flip the edge geometrically
      have he_swap : Sym2.mk (v, u) ∈ M1' := by rwa [Sym2.eq_swap]

      -- We append the swapped edge (v, u) using snoc_even
      have h_snoc := alternatingPath_snoc_even M2' M1' vs.reverse v u h_rev_even (by
        rw [← List.reverse_cons, List.length_reverse]
        exact h_vs_even
      ) he_swap

      -- Unroll the goal to match the snoc helper
      rw [List.reverse_cons, List.reverse_cons]
      exact h_snoc

    · intro h_even_step
      -- If (u :: v :: vs) is Even, then (v :: vs) is Odd.
      have h_vs_odd : Odd (v :: vs).length := by
        change Even ((v :: vs).length + 1) at h_even_step
        -- Unfold Even definition (∃ k, len + 1 = 2k)
        rcases h_even_step with ⟨k, hk⟩
        -- Provide k - 1 to prove Odd (len = 2(k-1) + 1)
        use k - 1
        omega

      -- Extract the Odd induction hypothesis for the tail
      have h_rev_odd := ih.1 h_vs_odd

      rw [List.reverse_cons] at h_rev_odd
      have he_swap : Sym2.mk (v, u) ∈ M1' := by rwa [Sym2.eq_swap]

      -- We append the swapped edge (v, u) using snoc_odd
      have h_snoc := alternatingPath_snoc_odd M1' M2' vs.reverse v u h_rev_odd (by
        rw [← List.reverse_cons, List.length_reverse]
        exact h_vs_odd
      ) he_swap

      rw [List.reverse_cons, List.reverse_cons]
      exact h_snoc

/-- Reversing an alternating path swaps the starting matching.
    If P alternates M1 then M2, and has odd length, reversing it starts with M2. -/
lemma alternatingPath_reverse (M1 M2 : Finset (Sym2 V)) (P : List V)
    (h_alt : AlternatingPath M1 M2 P) (h_odd : Odd P.length) :
    AlternatingPath M2 M1 P.reverse := by
  exact (alternatingPath_reverse_helper P h_alt).1 h_odd


/-- Helper: Appending two vertices to the back of a path adds exactly one new edge.
    We use `rfl` binding tricks to force Lean to evaluate the definition without
    relying on finicky `simp` reductions. -/
lemma pathEdges_concat (x y : V) : ∀ vs : List V,
    pathEdges (vs ++ [x, y]) = insert (Sym2.mk (x, y)) (pathEdges (vs ++ [x]))
| [] => rfl
| [a] => by
  -- Force definitional evaluation of the appended lists
  have h_lhs : pathEdges ([a] ++ [x, y]) = insert (Sym2.mk (a, x)) (insert (Sym2.mk (x, y)) ∅) := rfl
  have h_rhs : pathEdges ([a] ++ [x]) = insert (Sym2.mk (a, x)) ∅ := rfl
  rw [h_lhs, h_rhs]
  ext e
  simp only [Finset.mem_insert]
  tauto
| a :: b :: rest => by
  have ih := pathEdges_concat x y (b :: rest)
  -- Force definitional evaluation of the recursive step
  have h_lhs : pathEdges ((a :: b :: rest) ++ [x, y]) = insert (Sym2.mk (a, b)) (pathEdges ((b :: rest) ++ [x, y])) := rfl
  have h_rhs : pathEdges ((a :: b :: rest) ++ [x]) = insert (Sym2.mk (a, b)) (pathEdges ((b :: rest) ++ [x])) := rfl
  rw [h_lhs, h_rhs, ih]
  ext e
  simp only [Finset.mem_insert]
  tauto


/-- Surgery Lemma 1.5: Reversing the path does not change the geometric symmetric difference. -/
lemma swapPathEdges_reverse (M : Finset (Sym2 V)) (P : List V) :
    swapPathEdges M P.reverse = swapPathEdges M P := by
  -- Proof strategy: Unfold swapPathEdges and rewrite using pathEdges_reverse
  unfold swapPathEdges
  rw [ pathEdges_reverse ]


/-- Helper 1: If the edge is in M, the degree of its endpoints increases by 1. -/
lemma deg_insert_mem {M E : Finset (Sym2 V)} {u v x : V}
    (hM : Sym2.mk (u, v) ∈ M)
    (hE : Sym2.mk (u, v) ∉ E) -- (Requires P.Nodup in practice)
    (hx : x = u ∨ x = v) :
    ((M ∩ insert (Sym2.mk (u, v)) E).filter (fun e => x ∈ e)).card =
    ((M ∩ E).filter (fun e => x ∈ e)).card + 1 := by

  -- Step 1: Distribute the intersection over the insert
  have h_inter : M ∩ insert (Sym2.mk (u, v)) E = insert (Sym2.mk (u, v)) (M ∩ E) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨he_M, rfl | he_E⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨he_M, he_E⟩
    · rintro (rfl | ⟨he_M, he_E⟩)
      · exact ⟨hM, Or.inl rfl⟩
      · exact ⟨he_M, Or.inr he_E⟩
  rw [h_inter]

  -- Step 2: Distribute the filter over the insert
  have h_filter : (insert (Sym2.mk (u, v)) (M ∩ E)).filter (fun e => x ∈ e) =
      insert (Sym2.mk (u, v)) ((M ∩ E).filter (fun e => x ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | he_inter, hx_in_e⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨he_inter, hx_in_e⟩
    · rintro (rfl | ⟨he_inter, hx_in_e⟩)
      · -- If e is the new edge, we must prove x is in it using hx
        refine ⟨Or.inl rfl, ?_⟩
        rcases hx with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      · exact ⟨Or.inr he_inter, hx_in_e⟩
  rw [h_filter]

  -- Step 3: Prove the new edge is not already in the filtered set
  have h_not_in : Sym2.mk (u, v) ∉ (M ∩ E).filter (fun e => x ∈ e) := by
    intro h_contra
    -- Unpack the contradiction: if the edge was in the filtered intersection,
    -- it would be in E, which strictly violates hE.
    simp only [Finset.mem_filter, Finset.mem_inter] at h_contra
    exact hE h_contra.1.2

  -- Let simp apply the cardinality rules automatically using the non-membership proof!
  simp [h_not_in]

/-- Helper 2: For any vertex not in the new edge, its degree is unchanged. -/
lemma deg_insert_not_mem_x {M E : Finset (Sym2 V)} {u v x : V}
    (hx : x ≠ u ∧ x ≠ v) :
    ((M ∩ insert (Sym2.mk (u, v)) E).filter (fun e => x ∈ e)).card =
    ((M ∩ E).filter (fun e => x ∈ e)).card := by

  have h_set_eq : (M ∩ insert (Sym2.mk (u, v)) E).filter (fun e => x ∈ e) =
                  (M ∩ E).filter (fun e => x ∈ e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert]
    constructor
    · -- Left to Right
      intro he
      -- 1. Safely un-nest the outer and inner ANDs
      rcases he with ⟨⟨he_M, he_eq_or_E⟩, hx_in_e⟩
      -- 2. Safely split the OR condition
      rcases he_eq_or_E with rfl | he_E
      · -- If e is the new edge (u, v), hx_in_e implies x is u or v.
        rcases Sym2.mem_iff.mp hx_in_e with rfl | rfl
        · exact False.elim (hx.1 rfl)
        · exact False.elim (hx.2 rfl)
      · -- If e is in E, it matches the RHS perfectly.
        exact ⟨⟨he_M, he_E⟩, hx_in_e⟩

    · -- Right to Left
      intro he
      -- Manually un-nest the RHS structure
      rcases he with ⟨⟨he_M, he_E⟩, hx_in_e⟩
      -- Re-nest it with the Or.inr to match the LHS
      exact ⟨⟨he_M, Or.inr he_E⟩, hx_in_e⟩

  rw [h_set_eq]

/-- Helper 3: If the edge is NOT in M, degrees in M are unchanged. -/
lemma deg_insert_not_mem_M {M E : Finset (Sym2 V)} {u v x : V}
    (hM : Sym2.mk (u, v) ∉ M) :
    ((M ∩ insert (Sym2.mk (u, v)) E).filter (fun e => x ∈ e)).card =
    ((M ∩ E).filter (fun e => x ∈ e)).card := by
  -- We prove that the geometric intersection is identical
  have h_inter : M ∩ insert (Sym2.mk (u, v)) E = M ∩ E := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨he_M, he_eq | he_E⟩
      · -- If e is the new edge, it must be in M. But hM says it's not!
        subst he_eq
        contradiction
      · exact ⟨he_M, he_E⟩
    · rintro ⟨he_M, he_E⟩
      exact ⟨he_M, Or.inr he_E⟩

  -- Rewrite the intersection in the goal
  rw [h_inter]

/-- Base Case Helper 1: If the edge is in M, both endpoints have degree 1. -/
lemma deg_singleton_mem {M : Finset (Sym2 V)} {u v x : V}
    (hM : Sym2.mk (u, v) ∈ M) (hx : x = u ∨ x = v) :
    ((M ∩ {Sym2.mk (u, v)}).filter (fun e => x ∈ e)).card = 1 := by
  have h_inter : M ∩ {Sym2.mk (u, v)} = {Sym2.mk (u, v)} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨hM, rfl⟩
  rw [h_inter]
  have h_filter : ({Sym2.mk (u, v)} : Finset (Sym2 V)).filter (fun e => x ∈ e) = {Sym2.mk (u, v)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl
      rcases hx with rfl | rfl
      · exact ⟨rfl, Sym2.mem_mk_left _ _⟩
      · exact ⟨rfl, Sym2.mem_mk_right _ _⟩
  rw [h_filter]
  exact Finset.card_singleton _

/-- Base Case Helper 2: If the edge is NOT in M, all degrees are 0. -/
lemma deg_singleton_not_mem {M : Finset (Sym2 V)} {u v x : V}
    (hM : Sym2.mk (u, v) ∉ M) :
    ((M ∩ {Sym2.mk (u, v)}).filter (fun e => x ∈ e)).card = 0 := by
  have h_inter : M ∩ {Sym2.mk (u, v)} = ∅ := by
    ext e
    constructor
    · intro he
      -- Unpack the intersection and the singleton
      simp only [Finset.mem_inter, Finset.mem_singleton] at he
      rcases he with ⟨heM, rfl⟩
      -- This gives Sym2.mk(u, v) ∈ M, which contradicts hM
      exact False.elim (hM heM)
    · intro he
      -- `he` now has type `e ∈ ∅`.
      -- `simp_all` instantly recognizes this as a contradiction and closes the goal.
      simp_all
  rw [h_inter]
  exact Finset.card_empty

omit [DecidableEq V] in
/-- If two matchings are disjoint and an edge is in M1, it cannot be in M2. -/
lemma not_mem_of_disjoint_mem {M1 M2 : Finset (Sym2 V)} {e : Sym2 V}
    (h_disjoint : Disjoint M1 M2) (he : e ∈ M1) : e ∉ M2 := by
  -- Finset.disjoint_left states: Disjoint A B ↔ ∀ x ∈ A, x ∉ B
  exact Finset.disjoint_left.mp h_disjoint he

/-- Local Disjointness Helper 1: Extract non-membership from local path disjointness. -/
lemma not_mem_of_local_disjoint {M1 M2 : Finset (Sym2 V)} {P : List V} {e : Sym2 V}
    (h_disjoint : Disjoint (M1 ∩ pathEdges P) (M2 ∩ pathEdges P))
    (he_M1 : e ∈ M1) (he_P : e ∈ pathEdges P) : e ∉ M2 := by
  intro h_contra
  have h1 : e ∈ M1 ∩ pathEdges P := Finset.mem_inter.mpr ⟨he_M1, he_P⟩
  have h2 : e ∈ M2 ∩ pathEdges P := Finset.mem_inter.mpr ⟨h_contra, he_P⟩
  exact Finset.disjoint_left.mp h_disjoint h1 h2

/-- Local Disjointness Helper 2: If a path is locally disjoint, its tail is also locally disjoint. -/
lemma local_disjoint_tail {M1 M2 : Finset (Sym2 V)} {u v : V} {vs : List V}
    (h_disjoint : Disjoint (M1 ∩ pathEdges (u :: v :: vs)) (M2 ∩ pathEdges (u :: v :: vs))) :
    Disjoint (M2 ∩ pathEdges (v :: vs)) (M1 ∩ pathEdges (v :: vs)) := by
  -- Expand both disjoint statements into their foundational logic (x ∈ A → x ∉ B)
  rw [Finset.disjoint_left] at h_disjoint ⊢
  intro e he_M2 he_M1

  -- Reconstruct the membership proofs for the larger path
  have h1 : e ∈ M1 ∩ pathEdges (u :: v :: vs) := by
    rw [Finset.mem_inter] at he_M1 ⊢
    exact ⟨he_M1.1, Finset.mem_insert_of_mem he_M1.2⟩

  have h2 : e ∈ M2 ∩ pathEdges (u :: v :: vs) := by
    rw [Finset.mem_inter] at he_M2 ⊢
    exact ⟨he_M2.1, Finset.mem_insert_of_mem he_M2.2⟩

  -- Feed them to the original hypothesis to close the contradiction
  exact h_disjoint h1 h2

/-- If an edge is in the path edges, both of its endpoints are in the list. -/
lemma mem_endpoints_of_mem_pathEdges {x y : V} : ∀ {L : List V},
    Sym2.mk (x, y) ∈ pathEdges L → x ∈ L ∧ y ∈ L
| [] => by
  -- The goal is `... ∈ pathEdges [] → ...`
  -- `simp` evaluates `pathEdges []` to `∅`, recognizes `e ∈ ∅` is False, and closes the goal.
  simp [pathEdges]

| [a] => by
  -- Same here, `pathEdges [a]` evaluates to `∅`.
  simp [pathEdges]
| a :: b :: rest => by
  intro h
  -- Force definitional evaluation of pathEdges
  have h_def : pathEdges (a :: b :: rest) = insert (Sym2.mk (a, b)) (pathEdges (b :: rest)) := rfl
  rw [h_def, Finset.mem_insert] at h
  rcases h with h_eq | h_in
  · -- Case 1: The edge is the new head edge (a, b)
    have hx : x ∈ Sym2.mk (a, b) := by rw [← h_eq]; exact Sym2.mem_mk_left x y
    have hy : y ∈ Sym2.mk (a, b) := by rw [← h_eq]; exact Sym2.mem_mk_right x y
    constructor
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · simp -- `simp` natively knows `a ∈ a :: list`
      · simp -- `simp` natively knows `b ∈ a :: b :: list`
    · rcases Sym2.mem_iff.mp hy with rfl | rfl
      · simp
      · simp
  · -- Case 2: The edge is somewhere deeper in the tail path
    have ih := mem_endpoints_of_mem_pathEdges h_in
    constructor
    · simp [ih.1] -- `simp` uses the hypothesis to prove it's in the tail
    · simp [ih.2]

/-- Topological Helper 1: The new edge (u, v) is not in the edges of the tail path. -/
lemma not_mem_pathEdges_tail {u v : V} {ws : List V}
    (h_nodup : (u :: v :: ws).Nodup) :
    Sym2.mk (u, v) ∉ pathEdges (v :: ws) := by
  intro h_contra

  -- Step 1: Extract the fact that `u` is not in the tail from the Nodup hypothesis.
  -- `List.nodup_cons` splits `(x :: xs).Nodup` into `x ∉ xs` and `xs.Nodup`.
  have h_u_notin_tail : u ∉ v :: ws := (List.nodup_cons.mp h_nodup).1

  -- Step 2: Use your custom graph API to prove that if an edge is in a path,
  -- its endpoints must be in the list of vertices.
  have h_u_in_tail : u ∈ v :: ws := (mem_endpoints_of_mem_pathEdges h_contra).1

  -- Step 3: Close the contradiction!
  exact h_u_notin_tail h_u_in_tail

/-- Topological Helper 2: If `u` is not in the tail path, its degree there is 0. -/
lemma deg_zero_of_not_mem_path {M : Finset (Sym2 V)} {u v : V} {ws : List V}
    (h_nodup : (u :: v :: ws).Nodup) :
    ((M ∩ pathEdges (v :: ws)).filter (fun e => u ∈ e)).card = 0 := by
  have h_empty : (M ∩ pathEdges (v :: ws)).filter (fun e => u ∈ e) = ∅ := by
    ext e
    constructor
    · intro h_in
      -- Unpack the filter and intersection safely using dot notation
      simp only [Finset.mem_filter, Finset.mem_inter] at h_in
      have he_path : e ∈ pathEdges (v :: ws) := h_in.1.2
      have hu_in_e : u ∈ e := h_in.2

      -- Extract the fact that `u` is not in the tail from Nodup
      have hu_notin_tail : u ∉ v :: ws := (List.nodup_cons.mp h_nodup).1

      -- Destruct the generic edge `e` into `Sym2.mk (x, y)`
      revert he_path hu_in_e
      refine Sym2.inductionOn e (fun x y => ?_)
      intro he_path hu_in_e

      -- Since u is in the edge, it must be either x or y
      rcases Sym2.mem_iff.mp hu_in_e with rfl | rfl
      · -- If u = x, use our new helper to prove x is in the tail path
        exact False.elim (hu_notin_tail (mem_endpoints_of_mem_pathEdges he_path).1)
      · -- If u = y, use the helper to prove y is in the tail path
        exact False.elim (hu_notin_tail (mem_endpoints_of_mem_pathEdges he_path).2)

    · intro h_in
      -- `simp_all` easily handles `e ∈ ∅`
      simp_all

  -- Rewrite the cardinality of the empty set
  rw [h_empty]
  exact Finset.card_empty

omit [DecidableEq V] in
/-- Topological Helper 3: For length >= 3, the tail is distinct from `u` and `v`. -/
lemma tail_neq_head_of_length_ge_3 {u v : V} {ws : List V}
    (h_nodup : (u :: v :: ws).Nodup)
    (h_nonempty : ws ≠ []) :
    let tail := (u :: v :: ws).getLast (by simp);
    tail ≠ u ∧ tail ≠ v := by
  -- Safely destruct ws into `nil` (which is impossible) or `w :: ws'`
  cases ws with
  | nil =>
    -- This branch is impossible because ws ≠ []
    exact False.elim (h_nonempty rfl)
  | cons w ws' =>
    -- Bring the `let` binding into the local context
    intro tail

    -- Step 1: Because we destructed the list, Lean definitionally knows `tail`
    -- is the last element of `w :: ws'`. We can directly apply `getLast_mem`.
    have h_tail_in_ws : tail ∈ w :: ws' := by
      have h_not_nil : w :: ws' ≠ [] := by simp
      exact List.getLast_mem h_not_nil

    -- Step 2: Unroll the Nodup hypothesis to isolate `u` and `v`
    have hu_notin : u ∉ v :: w :: ws' := (List.nodup_cons.mp h_nodup).1
    have h_nodup_v : (v :: w :: ws').Nodup := (List.nodup_cons.mp h_nodup).2
    have hv_notin : v ∉ w :: ws' := (List.nodup_cons.mp h_nodup_v).1

    -- Step 3: Prove the contradictions
    constructor
    · intro h_u
      rw [h_u] at h_tail_in_ws
      -- Instead of manually fighting Lean's List.Mem constructors,
      -- we just hand the fact to `simp` and let it natively build the proof!
      have hu_in_v : u ∈ v :: w :: ws' := by simp [h_tail_in_ws]
      exact hu_notin hu_in_v

    · intro h_v
      rw [h_v] at h_tail_in_ws
      exact hv_notin h_tail_in_ws

omit [DecidableEq V] in
/-- Topological Helper 4: An internal vertex deeper in the tail is not `u`. -/
lemma internal_neq_head {u x : V} {tail_path : List V}
    (h_nodup : (u :: tail_path).Nodup)
    (hx_in_tail : x ∈ tail_path) :
    x ≠ u := by
  intro h_eq

  -- Step 1: Extract the fact that `u` is not in the tail from the Nodup hypothesis
  have hu_notin_tail : u ∉ tail_path := (List.nodup_cons.mp h_nodup).1

  -- Step 2: If x = u, substitute `u` into our membership hypothesis
  rw [h_eq] at hx_in_tail

  -- Step 3: Close the contradiction (u ∈ tail_path vs u ∉ tail_path)
  exact hu_notin_tail hx_in_tail

/-- Refactored Helper 1: Handles the base case (Length 2, Even path). -/
lemma AlternatingPath_deg_step_length_2 {M1' M2' : Finset (Sym2 V)} {u v : V}
    (he : Sym2.mk (u, v) ∈ M1')
    (h_disjoint : Disjoint (M1' ∩ pathEdges [u, v]) (M2' ∩ pathEdges [u, v]))
    (h_nonempty : [u, v] ≠ []) :
    (((M1' ∩ pathEdges [u, v]).filter (fun e => u ∈ e)).card = 1 ∧
     ((M2' ∩ pathEdges [u, v]).filter (fun e => u ∈ e)).card = 0) ∧
    (((M1' ∩ pathEdges [u, v]).filter (fun e => ([u, v] : List V).getLast h_nonempty ∈ e)).card = 1 ∧
     ((M2' ∩ pathEdges [u, v]).filter (fun e => ([u, v] : List V).getLast h_nonempty ∈ e)).card = 0) ∧
    (∀ x ∈ [u, v], x ≠ u → x ≠ ([u, v] : List V).getLast h_nonempty →
      ((M1' ∩ pathEdges [u, v]).filter (fun e => x ∈ e)).card = 1 ∧
      ((M2' ∩ pathEdges [u, v]).filter (fun e => x ∈ e)).card = 1) := by
  have he_P : Sym2.mk (u, v) ∈ pathEdges [u, v] := Finset.mem_insert_self _ _
  have h_notin_M2 : Sym2.mk (u, v) ∉ M2' := not_mem_of_local_disjoint h_disjoint he he_P
  have h_tail_eq : ([u, v] : List V).getLast h_nonempty = v := rfl
  have h_edges : pathEdges [u, v] = {Sym2.mk (u, v)} := rfl
  rw [h_tail_eq, h_edges]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact deg_singleton_mem he (Or.inl rfl)
  · exact deg_singleton_not_mem h_notin_M2
  · exact deg_singleton_mem he (Or.inr rfl)
  · exact deg_singleton_not_mem h_notin_M2
  · intro x hx hx_neq_head hx_neq_tail
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact False.elim (hx_neq_head rfl)
    · exact False.elim (hx_neq_tail rfl)

/-- Refactored Helper 2: Handles the inductive step for Odd paths of length >= 3. -/
lemma AlternatingPath_deg_step_odd_ge_3 {M1' M2' : Finset (Sym2 V)} {u v w : V} {ws : List V}
    (he : Sym2.mk (u, v) ∈ M1')
    (h_disjoint : Disjoint (M1' ∩ pathEdges (u :: v :: w :: ws)) (M2' ∩ pathEdges (u :: v :: w :: ws)))
    (h_nodup : (u :: v :: w :: ws).Nodup)
    (h_tail_nonempty : v :: w :: ws ≠ [])
    (h_nonempty : u :: v :: w :: ws ≠ [])
    (h_tail_M2_v : ((M2' ∩ pathEdges (v :: w :: ws)).filter (fun e => v ∈ e)).card = 1)
    (h_tail_M1_v : ((M1' ∩ pathEdges (v :: w :: ws)).filter (fun e => v ∈ e)).card = 0)
    (h_tail_M2_tail : ((M2' ∩ pathEdges (v :: w :: ws)).filter (fun e => (v :: w :: ws).getLast h_tail_nonempty ∈ e)).card = 1)
    (h_tail_M1_tail : ((M1' ∩ pathEdges (v :: w :: ws)).filter (fun e => (v :: w :: ws).getLast h_tail_nonempty ∈ e)).card = 0)
    (h_tail_internal : ∀ x ∈ v :: w :: ws, x ≠ v → x ≠ (v :: w :: ws).getLast h_tail_nonempty →
      ((M2' ∩ pathEdges (v :: w :: ws)).filter (fun e => x ∈ e)).card = 1 ∧
      ((M1' ∩ pathEdges (v :: w :: ws)).filter (fun e => x ∈ e)).card = 1) :
    (((M1' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => u ∈ e)).card = 1 ∧
     ((M2' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => u ∈ e)).card = 0) ∧
    (((M1' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => (u :: v :: w :: ws).getLast h_nonempty ∈ e)).card = 0 ∧
     ((M2' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => (u :: v :: w :: ws).getLast h_nonempty ∈ e)).card = 1) ∧
    (∀ x ∈ (u :: v :: w :: ws), x ≠ u → x ≠ (u :: v :: w :: ws).getLast h_nonempty →
      ((M1' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => x ∈ e)).card = 1 ∧
      ((M2' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => x ∈ e)).card = 1) := by
  have he_P : Sym2.mk (u, v) ∈ pathEdges (u :: v :: w :: ws) := by
    change Sym2.mk (u, v) ∈ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))
    exact Finset.mem_insert_self _ _
  have h_notin_M2 : Sym2.mk (u, v) ∉ M2' := not_mem_of_local_disjoint h_disjoint he he_P
  have h_notin_tail_edges := not_mem_pathEdges_tail h_nodup (u:=u) (v:=v) (ws:=w::ws)
  have h_ws_nonempty : w :: ws ≠ [] := by simp
  have h_tail_neq := tail_neq_head_of_length_ge_3 h_nodup h_ws_nonempty (u:=u) (v:=v)
  change (v :: w :: ws).getLast h_tail_nonempty ≠ u ∧ (v :: w :: ws).getLast h_tail_nonempty ≠ v at h_tail_neq
  have h_global_last_eq : (u :: v :: w :: ws).getLast h_nonempty = (v :: w :: ws).getLast h_tail_nonempty := rfl
  generalize h_tail_def : (v :: w :: ws).getLast h_tail_nonempty = last_v
  rw [h_tail_def] at h_tail_M2_tail h_tail_M1_tail h_tail_internal h_tail_neq h_global_last_eq
  simp_rw [h_global_last_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => u ∈ e)).card = 1
    rw [deg_insert_mem he h_notin_tail_edges (Or.inl rfl)]
    rw [deg_zero_of_not_mem_path h_nodup (M:=M1')]
  · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => u ∈ e)).card = 0
    rw [deg_insert_not_mem_M h_notin_M2]
    rw [deg_zero_of_not_mem_path h_nodup (M:=M2')]
  · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => last_v ∈ e)).card = 0
    rw [deg_insert_not_mem_x h_tail_neq]
    exact h_tail_M1_tail
  · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => last_v ∈ e)).card = 1
    rw [deg_insert_not_mem_x h_tail_neq]
    exact h_tail_M2_tail
  · intro x hx hx_neq_u hx_neq_last_v
    have hx_expanded : x = u ∨ x ∈ v :: w :: ws := List.mem_cons.mp hx
    cases hx_expanded with
    | inl hx_u => exact False.elim (hx_neq_u hx_u)
    | inr hx_in_tail =>
      by_cases hx_v : x = v
      · rw [hx_v]
        constructor
        · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => v ∈ e)).card = 1
          rw [deg_insert_mem he h_notin_tail_edges (Or.inr rfl)]
          rw [h_tail_M1_v]
        · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => v ∈ e)).card = 1
          rw [deg_insert_not_mem_M h_notin_M2]
          exact h_tail_M2_v
      · have h_x_neq_u : x ≠ u := internal_neq_head (u:=u) h_nodup hx_in_tail
        have h_x_neq : x ≠ u ∧ x ≠ v := ⟨h_x_neq_u, hx_v⟩
        have h_x_internal := h_tail_internal x hx_in_tail hx_v hx_neq_last_v
        constructor
        · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => x ∈ e)).card = 1
          rw [deg_insert_not_mem_x h_x_neq]
          exact h_x_internal.2
        · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => x ∈ e)).card = 1
          rw [deg_insert_not_mem_x h_x_neq]
          exact h_x_internal.1

/-- Refactored Helper 3: Handles the inductive step for Even paths of length >= 3. -/
lemma AlternatingPath_deg_step_even_ge_3 {M1' M2' : Finset (Sym2 V)} {u v w : V} {ws : List V}
    (he : Sym2.mk (u, v) ∈ M1')
    (h_disjoint : Disjoint (M1' ∩ pathEdges (u :: v :: w :: ws)) (M2' ∩ pathEdges (u :: v :: w :: ws)))
    (h_nodup : (u :: v :: w :: ws).Nodup)
    (h_tail_nonempty : v :: w :: ws ≠ [])
    (h_nonempty : u :: v :: w :: ws ≠ [])
    (h_tail_M2_v : ((M2' ∩ pathEdges (v :: w :: ws)).filter (fun e => v ∈ e)).card = 1)
    (h_tail_M1_v : ((M1' ∩ pathEdges (v :: w :: ws)).filter (fun e => v ∈ e)).card = 0)
    (h_tail_M2_tail : ((M2' ∩ pathEdges (v :: w :: ws)).filter (fun e => (v :: w :: ws).getLast h_tail_nonempty ∈ e)).card = 0)
    (h_tail_M1_tail : ((M1' ∩ pathEdges (v :: w :: ws)).filter (fun e => (v :: w :: ws).getLast h_tail_nonempty ∈ e)).card = 1)
    (h_tail_internal : ∀ x ∈ v :: w :: ws, x ≠ v → x ≠ (v :: w :: ws).getLast h_tail_nonempty →
      ((M2' ∩ pathEdges (v :: w :: ws)).filter (fun e => x ∈ e)).card = 1 ∧
      ((M1' ∩ pathEdges (v :: w :: ws)).filter (fun e => x ∈ e)).card = 1) :
    (((M1' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => u ∈ e)).card = 1 ∧
     ((M2' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => u ∈ e)).card = 0) ∧
    (((M1' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => (u :: v :: w :: ws).getLast h_nonempty ∈ e)).card = 1 ∧
     ((M2' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => (u :: v :: w :: ws).getLast h_nonempty ∈ e)).card = 0) ∧
    (∀ x ∈ (u :: v :: w :: ws), x ≠ u → x ≠ (u :: v :: w :: ws).getLast h_nonempty →
      ((M1' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => x ∈ e)).card = 1 ∧
      ((M2' ∩ pathEdges (u :: v :: w :: ws)).filter (fun e => x ∈ e)).card = 1) := by
  have he_P : Sym2.mk (u, v) ∈ pathEdges (u :: v :: w :: ws) := by
    change Sym2.mk (u, v) ∈ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))
    exact Finset.mem_insert_self _ _
  have h_notin_M2 : Sym2.mk (u, v) ∉ M2' := not_mem_of_local_disjoint h_disjoint he he_P
  have h_notin_tail_edges := not_mem_pathEdges_tail h_nodup (u:=u) (v:=v) (ws:=w::ws)
  have h_ws_nonempty : w :: ws ≠ [] := by simp
  have h_tail_neq := tail_neq_head_of_length_ge_3 h_nodup h_ws_nonempty (u:=u) (v:=v)
  change (v :: w :: ws).getLast h_tail_nonempty ≠ u ∧ (v :: w :: ws).getLast h_tail_nonempty ≠ v at h_tail_neq
  have h_global_last_eq : (u :: v :: w :: ws).getLast h_nonempty = (v :: w :: ws).getLast h_tail_nonempty := rfl
  generalize h_tail_def : (v :: w :: ws).getLast h_tail_nonempty = last_v
  rw [h_tail_def] at h_tail_M2_tail h_tail_M1_tail h_tail_internal h_tail_neq h_global_last_eq
  simp_rw [h_global_last_eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => u ∈ e)).card = 1
    rw [deg_insert_mem he h_notin_tail_edges (Or.inl rfl)]
    rw [deg_zero_of_not_mem_path h_nodup (M:=M1')]
  · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => u ∈ e)).card = 0
    rw [deg_insert_not_mem_M h_notin_M2]
    rw [deg_zero_of_not_mem_path h_nodup (M:=M2')]
  · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => last_v ∈ e)).card = 1
    rw [deg_insert_not_mem_x h_tail_neq]
    exact h_tail_M1_tail
  · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => last_v ∈ e)).card = 0
    rw [deg_insert_not_mem_x h_tail_neq]
    exact h_tail_M2_tail
  · intro x hx hx_neq_u hx_neq_last_v
    have hx_expanded : x = u ∨ x ∈ v :: w :: ws := List.mem_cons.mp hx
    cases hx_expanded with
    | inl hx_u => exact False.elim (hx_neq_u hx_u)
    | inr hx_in_tail =>
      by_cases hx_v : x = v
      · rw [hx_v]
        constructor
        · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => v ∈ e)).card = 1
          rw [deg_insert_mem he h_notin_tail_edges (Or.inr rfl)]
          rw [h_tail_M1_v]
        · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => v ∈ e)).card = 1
          rw [deg_insert_not_mem_M h_notin_M2]
          exact h_tail_M2_v
      · have h_x_neq_u : x ≠ u := internal_neq_head (u:=u) h_nodup hx_in_tail
        have h_x_neq : x ≠ u ∧ x ≠ v := ⟨h_x_neq_u, hx_v⟩
        have h_x_internal := h_tail_internal x hx_in_tail hx_v hx_neq_last_v
        constructor
        · change ((M1' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => x ∈ e)).card = 1
          rw [deg_insert_not_mem_x h_x_neq]
          exact h_x_internal.2
        · change ((M2' ∩ insert (Sym2.mk (u, v)) (pathEdges (v :: w :: ws))).filter (fun e => x ∈ e)).card = 1
          rw [deg_insert_not_mem_x h_x_neq]
          exact h_x_internal.1

/-- Master Degree Helper -/
lemma AlternatingPath_degrees_helper {M1 M2 : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M1 M2 P)
    (h_disjoint : Disjoint (M1 ∩ pathEdges P) (M2 ∩ pathEdges P))
    (h_nodup : P.Nodup) :
    ∃ (h_nonempty : P ≠ []),
      let head := P.head h_nonempty
      let tail := P.getLast h_nonempty
      let deg (M : Finset (Sym2 V)) (v : V) := ((M ∩ pathEdges P).filter (fun e => v ∈ e)).card
      1 < P.length →
      (Odd P.length →
        (deg M1 head = 1 ∧ deg M2 head = 0) ∧
        (deg M1 tail = 0 ∧ deg M2 tail = 1) ∧
        (∀ v ∈ P, v ≠ head → v ≠ tail → deg M1 v = 1 ∧ deg M2 v = 1)) ∧
      (Even P.length →
        (deg M1 head = 1 ∧ deg M2 head = 0) ∧
        (deg M1 tail = 1 ∧ deg M2 tail = 0) ∧
        (∀ v ∈ P, v ≠ head → v ≠ tail → deg M1 v = 1 ∧ deg M2 v = 1)) := by
  induction h_alt with
  | singleton M1' M2' x =>
    have h_nonempty : [x] ≠ [] := by simp
    use h_nonempty
    intro head tail deg h_len
    simp at h_len
  | step M1' M2' u v vs he h_rest ih =>
    have h_tail_nodup : (v :: vs).Nodup := (List.nodup_cons.mp h_nodup).2
    have h_nonempty : u :: v :: vs ≠ [] := by simp
    use h_nonempty
    intro head tail deg h_len

    have h_tail_disjoint := local_disjoint_tail h_disjoint
    have ih_applied := ih h_tail_disjoint h_tail_nodup
    rcases ih_applied with ⟨h_tail_nonempty, h_tail_impl⟩

    cases vs with
    | nil =>
      constructor
      · intro h_odd
        have h_len_eq : (u :: v :: []).length = 2 := rfl
        rw [h_len_eq] at h_odd
        rcases h_odd with ⟨k, hk⟩
        omega
      · intro h_even
        exact AlternatingPath_deg_step_length_2 he h_disjoint h_nonempty
    | cons w ws =>
      have h_tail_len : 1 < (v :: w :: ws).length := by simp
      have ih_active := h_tail_impl h_tail_len
      constructor
      · intro h_odd
        have h_tail_even : Even (v :: w :: ws).length := by
          change Odd ((v :: w :: ws).length + 1) at h_odd
          rcases h_odd with ⟨k, hk⟩
          use k; omega
        have tail_data := ih_active.2 h_tail_even
        rcases tail_data with ⟨⟨h_tail_M2_v, h_tail_M1_v⟩, ⟨h_tail_M2_tail, h_tail_M1_tail⟩, h_tail_internal⟩
        exact AlternatingPath_deg_step_odd_ge_3 he h_disjoint h_nodup h_tail_nonempty h_nonempty
          h_tail_M2_v h_tail_M1_v h_tail_M2_tail h_tail_M1_tail h_tail_internal
      · intro h_even
        have h_tail_odd : Odd (v :: w :: ws).length := by
          change Even ((v :: w :: ws).length + 1) at h_even
          rcases h_even with ⟨k, hk⟩
          use k - 1; omega
        have tail_data := ih_active.1 h_tail_odd
        rcases tail_data with ⟨⟨h_tail_M2_v, h_tail_M1_v⟩, ⟨h_tail_M2_tail, h_tail_M1_tail⟩, h_tail_internal⟩
        exact AlternatingPath_deg_step_even_ge_3 he h_disjoint h_nodup h_tail_nonempty h_nonempty
          h_tail_M2_v h_tail_M1_v h_tail_M2_tail h_tail_M1_tail h_tail_internal

/-- Surgery Lemma 2.5: The degree of vertices in the alternating path. -/
lemma AlternatingPath_degrees {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_nodup : P.Nodup)
    (h_odd : Odd P.length) :
    ∃ (h_nonempty : P ≠ []),
      let head := P.head h_nonempty
      let tail := P.getLast h_nonempty
      1 < P.length →
      let deg (M : Finset (Sym2 V)) (v : V) := ((M ∩ pathEdges P).filter (fun e => v ∈ e)).card
      (deg M_U head = 1 ∧ deg M_V head = 0) ∧
      (deg M_U tail = 0 ∧ deg M_V tail = 1) ∧
      (∀ v ∈ P, v ≠ head → v ≠ tail → deg M_U v = 1 ∧ deg M_V v = 1) := by
  have helper := AlternatingPath_degrees_helper h_alt h_disjoint h_nodup
  rcases helper with ⟨h_nonempty, h_implication⟩
  use h_nonempty
  intro head tail h_len deg
  exact (h_implication h_len).1 h_odd


/-! ### Category 1: Symmetric Difference & Path Surgery -/

/-- Surgery Lemma 0.5: Perfect Matching Degree Equivalence.
    Converts the `∃!` definition of perfect matchings into simple degree counting.
    This makes proving symmetric difference vastly easier, as you just do arithmetic:
    new_deg = old_deg - edges_removed + edges_added. -/
lemma IsPerfectMatchingOn_iff_degree (U : Finset V) (M : Finset (Sym2 V)) :
    IsPerfectMatchingOn U M ↔
    -- Every vertex in U has exactly degree 1
    (∀ v ∈ U, (M.filter (fun e => v ∈ e)).card = 1) ∧
    -- Edges strictly exist within U
    (∀ e ∈ M, ∀ v, v ∈ e → v ∈ U) ∧
    -- No self-loops
    (∀ v : V, Sym2.mk (v, v) ∉ M) := by
  refine' ⟨fun h => ⟨_, h.2.1, fun v hv => h.2.2 _ hv (Sym2.mk_isDiag_iff.mpr rfl)⟩, _⟩
  · intro v hv
    exact Finset.card_eq_one.mpr (by rcases h.1 v hv with ⟨e, he, he'⟩; exact ⟨e, Finset.eq_singleton_iff_unique_mem.mpr ⟨by aesop, fun f hf => he' f (by aesop)⟩⟩)
  · intro h
    refine' ⟨fun v hv => _, h.2.1, _⟩
    · have := Finset.card_eq_one.mp (h.1 v hv)
      obtain ⟨e, he⟩ := this; use e; simp_all +decide [Finset.eq_singleton_iff_unique_mem]
    · intro e he hdiag
      revert he hdiag
      refine Sym2.inductionOn e ?_
      intro u v he hdiag
      have heq := Sym2.mk_isDiag_iff.mp hdiag
      subst heq
      exact h.2.2 u he

/-- Surgery Lemma 0.6: Edge Degree under Symmetric Difference.
    Calculates the degree of a vertex in the new swapped matching.
    Because M and pathEdges P might overlap, the new degree is:
    deg(M) + deg(P) - 2 * deg(M ∩ P). -/
lemma degree_swapPathEdges (M : Finset (Sym2 V)) (P : List V) (v : V) :
    ((swapPathEdges M P).filter (fun e => v ∈ e)).card =
    (M.filter (fun e => v ∈ e)).card + ((pathEdges P).filter (fun e => v ∈ e)).card -
    2 * (((M ∩ pathEdges P).filter (fun e => v ∈ e)).card) := by
  unfold swapPathEdges;
  rw [ Nat.sub_eq_of_eq_add ];
  rw [ Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter ];
  rw [ ← Finset.sum_union_inter ];
  rw [ show M ∪ pathEdges P = ( M \ pathEdges P ∪ pathEdges P \ M ) ∪ ( M ∩ pathEdges P ) by ext x; by_cases hx : x ∈ M <;> by_cases hx' : x ∈ pathEdges P <;> simp +decide [ hx, hx' ], Finset.sum_union ] <;> norm_num [ two_mul, Finset.disjoint_left ];
  · ring;
  · grind


/-- Global Path Theorem: Extracts the internal degrees directly from the master lemma. -/
lemma AlternatingPath_internal_degrees {M1 M2 : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M1 M2 P)
    (h_disjoint : Disjoint (M1 ∩ pathEdges P) (M2 ∩ pathEdges P))
    (h_nodup : P.Nodup)
    (h_odd : Odd P.length)
    (h_nonempty : P ≠ [])
    (h_len : 1 < P.length) :
    ∀ x ∈ P, x ≠ P.head h_nonempty → x ≠ P.getLast h_nonempty →
      ((M1 ∩ pathEdges P).filter (fun e => x ∈ e)).card = 1 := by
  intro x hx hx_neq_head hx_neq_tail
  -- Extract the master alternating degrees tuple natively
  have h_master := AlternatingPath_degrees h_alt h_disjoint h_nodup h_odd
  rcases h_master with ⟨h_master_nonempty, h_implication⟩

  -- Align the local non-empty proofs
  have h_head_eq : P.head h_master_nonempty = P.head h_nonempty := rfl
  have h_tail_eq : P.getLast h_master_nonempty = P.getLast h_nonempty := rfl

  -- Feed the length proof to unlock the degree implications
  have h_internal := (h_implication h_len).2.2 x hx

  -- Rewrite the inequalities to match the master lemma's exact bindings
  rw [← h_head_eq] at hx_neq_head
  rw [← h_tail_eq] at hx_neq_tail

  -- Extract the M1 degree (which is the left side of the AND)
  exact (h_internal hx_neq_head hx_neq_tail).1


/-- Topological Helper: A vertex not in the path has exactly degree 0 in the path. -/
lemma pathEdges_deg_notin {P : List V} {v : V} (h_notin : v ∉ P) :
    ((pathEdges P).filter (fun e => v ∈ e)).card = 0 := by
  by_cases h_card : ((pathEdges P).filter (fun e => v ∈ e)).card = 0
  · exact h_card
  · -- If the degree is NOT 0, it must be strictly positive
    have h_pos : 0 < ((pathEdges P).filter (fun e => v ∈ e)).card := by omega

    -- Extract the generic edge `e`
    obtain ⟨e, he⟩ := Finset.card_pos.mp h_pos
    rw [Finset.mem_filter] at he
    rcases he with ⟨he_path, hv_in_e⟩

    -- NEW: Unfold the generic edge `e` into `Sym2.mk (x, y)`
    -- We must revert the hypotheses that depend on `e` before doing induction!
    revert he_path hv_in_e
    refine Sym2.inductionOn e (fun x y => ?_)
    intro he_path hv_in_e

    -- Now Lean definitionally knows `he_path` has type `Sym2.mk (x, y) ∈ pathEdges P`
    -- Your helper lemma will now accept it perfectly!
    have h_endpoints := mem_endpoints_of_mem_pathEdges he_path

    -- Case split on whether v is the left or right endpoint, and close the contradiction
    rcases Sym2.mem_iff.mp hv_in_e with rfl | rfl
    · exact False.elim (h_notin h_endpoints.1)
    · exact False.elim (h_notin h_endpoints.2)

/-- Helper: Inductive structural proof for paths of length >= 2. -/
lemma pathEdges_deg_last_helper (a b : V) (tail : List V) (h_nodup : (a :: b :: tail).Nodup) :
    ((pathEdges (a :: b :: tail)).filter (fun e => (a :: b :: tail).getLast (by simp) ∈ e)).card = 1 := by
  induction tail generalizing a b with
  | nil =>
    -- Base Case: P = [a, b]
    have h_last : (a :: b :: []).getLast (by simp) = b := rfl
    have h_edges : pathEdges (a :: b :: []) = {Sym2.mk (a, b)} := rfl
    rw [h_last, h_edges]

    have h_filter : ({Sym2.mk (a, b)} : Finset (Sym2 V)).filter (fun e => b ∈ e) = {Sym2.mk (a, b)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, Sym2.mem_mk_right a b⟩
    rw [h_filter, Finset.card_singleton]

  | cons c tail2 ih =>
    -- Inductive Step: P = a :: b :: c :: tail2
    have h_last_eq : (a :: b :: c :: tail2).getLast (by simp) = (b :: c :: tail2).getLast (by simp) := rfl
    have h_edges_eq : pathEdges (a :: b :: c :: tail2) = insert (Sym2.mk (a, b)) (pathEdges (b :: c :: tail2)) := rfl
    rw [h_last_eq, h_edges_eq]

    have h_nodup_tail : (b :: c :: tail2).Nodup := (List.nodup_cons.mp h_nodup).2
    have ih_applied := ih b c h_nodup_tail

    -- Abstract the tail's last vertex to avoid evaluating it
    generalize h_last_def : (b :: c :: tail2).getLast (by simp) = last_v
    rw [h_last_def] at ih_applied

    have h_last_in_tail : last_v ∈ c :: tail2 := by
      have h_last_tail2 : (b :: c :: tail2).getLast (by simp) = (c :: tail2).getLast (by simp) := rfl
      rw [h_last_def] at h_last_tail2
      rw [h_last_tail2]
      exact List.getLast_mem (by simp)

    -- Prove the newly inserted edge (a,b) does not contain the last vertex
    have h_a_notin : a ∉ b :: c :: tail2 := (List.nodup_cons.mp h_nodup).1
    have h_a_neq_last : last_v ≠ a := by
      intro h_eq
      -- Use ← to rewrite right-to-left (replace 'a' with 'last_v')
      rw [← h_eq] at h_a_notin
      have h_in : last_v ∈ b :: c :: tail2 := by simp [h_last_in_tail]
      exact h_a_notin h_in

    have h_b_notin : b ∉ c :: tail2 := (List.nodup_cons.mp h_nodup_tail).1
    have h_b_neq_last : last_v ≠ b := by
      intro h_eq
      -- Use ← to rewrite right-to-left (replace 'b' with 'last_v')
      rw [← h_eq] at h_b_notin
      exact h_b_notin h_last_in_tail

    -- The degree is unchanged by the insertion
    have h_filter_insert : (insert (Sym2.mk (a, b)) (pathEdges (b :: c :: tail2))).filter (fun e => last_v ∈ e) =
        (pathEdges (b :: c :: tail2)).filter (fun e => last_v ∈ e) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | he, h_in⟩
        · rcases Sym2.mem_iff.mp h_in with rfl | rfl
          · exact False.elim (h_a_neq_last rfl)
          · exact False.elim (h_b_neq_last rfl)
        · exact ⟨he, h_in⟩
      · rintro ⟨he, h_in⟩
        exact ⟨Or.inr he, h_in⟩

    rw [h_filter_insert]
    exact ih_applied

/-- Topological Helper: The tail of a Nodup path has exactly degree 1 in the path. -/
lemma pathEdges_deg_last {P : List V} (h_nodup : P.Nodup) (h_nonempty : P ≠ []) (h_len : 1 < P.length) :
    ((pathEdges P).filter (fun e => P.getLast h_nonempty ∈ e)).card = 1 := by
  cases P with
  | nil => exact False.elim (h_nonempty rfl)
  | cons a tail1 =>
    cases tail1 with
    | nil =>
      simp only [List.length_cons, List.length_nil] at h_len
      omega
    | cons b tail2 =>
      exact pathEdges_deg_last_helper a b tail2 h_nodup

/-- Helper: Inductive structural proof for internal vertex degree.
    Uses the Equation Compiler to completely bypass `induction` tactic bugs. -/
lemma pathEdges_internal_degree_helper :
    ∀ (a b : V) (tail : List V)
    (_ : (a :: b :: tail).Nodup) (x : V)
    (_ : x ∈ a :: b :: tail) (_ : x ≠ a)
    (_ : x ≠ (a :: b :: tail).getLast (by simp)),
    ((pathEdges (a :: b :: tail)).filter (fun e => x ∈ e)).card = 2

-- BASE CASE: tail is `[]`
| a, b, [], h_nodup, x, hx, hx_neq_a, hx_neq_last => by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with h_eq_a | h_eq_b
  · exact False.elim (hx_neq_a h_eq_a)
  · -- `simp` natively reduces `getLast [a, b]` to `b` and applies `h_eq_b` safely!
    have hx_eq_last : x = (a :: b :: []).getLast (by simp) := by simp [h_eq_b]
    exact False.elim (hx_neq_last hx_eq_last)

-- INDUCTIVE STEP: tail is `c :: tail2`
| a, b, c :: tail2, h_nodup, x, hx, hx_neq_a, hx_neq_last => by
  by_cases hx_b : x = b
  · -- CASE 1: x = b (The internal vertex is exactly the second vertex)
    -- Do NOT use `subst hx_b`. Use `simp_rw` to safely update `x` to `b` in the goal!
    simp_rw [hx_b]

    have h_edges : pathEdges (a :: b :: c :: tail2) =
        insert (Sym2.mk (a, b)) (insert (Sym2.mk (b, c)) (pathEdges (c :: tail2))) := rfl
    rw [h_edges]

    -- Evaluate the degree of 'b'. It is in (a,b) and (b,c), but strictly not in the tail.
    have h_filter : (insert (Sym2.mk (a, b)) (insert (Sym2.mk (b, c)) (pathEdges (c :: tail2)))).filter (fun e => b ∈ e) =
        insert (Sym2.mk (a, b)) {Sym2.mk (b, c)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · -- Prove 'b' cannot be in the tail edges because it's not in the tail list
        rintro ⟨he_or, hb_in_e⟩

        rcases he_or with rfl | rfl | he_path
          -- Unfold the generic edge `e` into `Sym2.mk (u, v)`
        · exact Or.inl rfl
        · exact Or.inr rfl
        · -- b cannot be in the tail edges because b ∉ c :: tail2
          exfalso
          have h_b_notin : b ∉ c :: tail2 := (List.nodup_cons.mp (List.nodup_cons.mp h_nodup).2).1
          revert he_path hb_in_e
          refine Sym2.inductionOn e (fun u v => ?_)

          -- SWAP THE NAMES HERE! Catch them in the exact order Lean reverted them.
          intro hb_in_e he_path

          -- Now Lean definitionally knows `he_path` is `Sym2.mk (u, v) ∈ pathEdges ...`
          have h_endpoints := mem_endpoints_of_mem_pathEdges he_path
          have h_b_notin : b ∉ c :: tail2 := (List.nodup_cons.mp (List.nodup_cons.mp h_nodup).2).1
          rcases Sym2.mem_iff.mp hb_in_e with rfl | rfl
          · exact False.elim (h_b_notin h_endpoints.1)
          · exact False.elim (h_b_notin h_endpoints.2)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Sym2.mem_mk_right a b⟩
        · exact ⟨Or.inr (Or.inl rfl), Sym2.mem_mk_left b c⟩
    rw [h_filter]

    -- Calculate the cardinality of { (a,b), (b,c) } as 2
    have h_neq : Sym2.mk (a, b) ∉ ({Sym2.mk (b, c)} : Finset (Sym2 V)) := by
      simp only [Finset.mem_singleton]
      intro h_eq
      have h_a_in : a ∈ Sym2.mk (b, c) := by rw [← h_eq]; exact Sym2.mem_mk_left a b
      have h_a_notin : a ∉ b :: c :: tail2 := (List.nodup_cons.mp h_nodup).1
      rcases Sym2.mem_iff.mp h_a_in with hab | hac
      · exact h_a_notin (by simp [hab])
      · exact h_a_notin (by simp [hac])

    rw [Finset.card_insert_of_notMem h_neq, Finset.card_singleton]

  · -- CASE 2: x ≠ b (The internal vertex is deeper in the path)
    have h_edges : pathEdges (a :: b :: c :: tail2) = insert (Sym2.mk (a, b)) (pathEdges (b :: c :: tail2)) := rfl
    rw [h_edges]

    -- The new edge (a,b) does not contain x, so the degree is entirely derived from the tail
    have h_filter : (insert (Sym2.mk (a, b)) (pathEdges (b :: c :: tail2))).filter (fun e => x ∈ e) =
        (pathEdges (b :: c :: tail2)).filter (fun e => x ∈ e) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | he_path, hx_in_e⟩
        · rcases Sym2.mem_iff.mp hx_in_e with rfl | rfl
          · exact False.elim (hx_neq_a rfl)
          · exact False.elim (hx_b rfl)
        · exact ⟨he_path, hx_in_e⟩
      · rintro ⟨he_path, hx_in_e⟩
        exact ⟨Or.inr he_path, hx_in_e⟩

    rw [h_filter]

    -- Set up the hypotheses for the recursive call
    have h_nodup_tail : (b :: c :: tail2).Nodup := (List.nodup_cons.mp h_nodup).2
    have hx_in_tail : x ∈ b :: c :: tail2 := by
      rcases List.mem_cons.mp hx with rfl | hx_rest
      · exact False.elim (hx_neq_a rfl)
      · exact hx_rest

    have hx_neq_last_tail : x ≠ (b :: c :: tail2).getLast (by simp) := by
      intro h_eq
      have h_last_eq : (a :: b :: c :: tail2).getLast (by simp) = (b :: c :: tail2).getLast (by simp) := rfl
      have h_contra : x = (a :: b :: c :: tail2).getLast (by simp) := by
        rw [h_eq, ← h_last_eq]
      exact hx_neq_last h_contra

    -- Fire the recursive call natively using the function's own name!
    exact pathEdges_internal_degree_helper b c tail2 h_nodup_tail x hx_in_tail hx_b hx_neq_last_tail

/-- Topological Helper: An internal vertex of a simple path has exactly 2 edges in the path. -/
lemma pathEdges_internal_degree {P : List V} (h_nodup : P.Nodup) (h_nonempty : P ≠ [])
    (x : V) (hx : x ∈ P) (hx_neq_head : x ≠ P.head h_nonempty) (hx_neq_last : x ≠ P.getLast h_nonempty) :
    ((pathEdges P).filter (fun e => x ∈ e)).card = 2 := by

  -- Extract the dependent head and last evaluations BEFORE substituting P
  generalize h_head_def : P.head h_nonempty = head_v at hx_neq_head
  generalize h_last_def : P.getLast h_nonempty = last_v at hx_neq_last
  generalize h_P_eq : P = L at h_nonempty h_nodup hx h_head_def h_last_def ⊢

  cases L with
  | nil => exact False.elim (h_nonempty rfl)
  | cons a tail1 =>
    cases tail1 with
    | nil =>
      -- L = [a]
      have h_head_val : head_v = a := by rw [← h_head_def]; rfl
      have hx_val : x = a := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        exact hx
      have h_contra : x = head_v := by rw [hx_val, ← h_head_val]
      exact False.elim (hx_neq_head h_contra)

    | cons b tail2 =>
      -- L = a :: b :: tail2
      have h_head_val : head_v = a := by rw [← h_head_def]; rfl
      have h_last_val : last_v = (a :: b :: tail2).getLast (by simp) := by rw [← h_last_def]

      have hx_neq_a : x ≠ a := by
        intro h_eq
        have h_contra : x = head_v := by rw [h_eq, ← h_head_val]
        exact hx_neq_head h_contra

      have hx_neq_last_tail : x ≠ (a :: b :: tail2).getLast (by simp) := by
        intro h_eq
        have h_contra : x = last_v := by rw [h_eq, ← h_last_val]
        exact hx_neq_last h_contra

      -- Call the flawlessly-typed equation compiler lemma!
      exact pathEdges_internal_degree_helper a b tail2 h_nodup x hx hx_neq_a hx_neq_last_tail

omit [DecidableEq V] in
/-- Topological Helper: A path whose head is in U and tail is not in U must have length > 1. -/
lemma path_length_gt_one_of_endpoints {P : List V} {U : Finset V} {t : V}
    (h_nonempty : P ≠ [])
    (h_head : P.head h_nonempty = t)
    (h_t_in_U : t ∈ U)
    (h_last_notin_U : P.getLast h_nonempty ∉ U) :
    1 < P.length := by
  cases P with
  | nil => exact False.elim (h_nonempty rfl)
  | cons a tail =>
    cases tail with
    | nil =>
      -- If P = [a], then head and getLast are both definitionally `a`.
      -- Lean natively evaluates `h_head` to `a = t` and `h_last_notin_U` to `a ∉ U`.
      have h_a_eq_t : a = t := h_head
      have h_a_notin_U : a ∉ U := h_last_notin_U

      -- Substitute `t` in for `a` to expose the contradiction
      rw [h_a_eq_t] at h_a_notin_U
      exact False.elim (h_a_notin_U h_t_in_U)
    | cons b tail2 =>
      -- If P has at least 2 elements, the length is trivially > 1
      simp only [List.length_cons]
      omega


/-- Surgery Helper 2a: The degree of every vertex in the shifted U is exactly 1.
    Refactored to be purely topological. -/
lemma perfectMatching_swap_M_U_degrees {U : Finset V} {M_U M_V : Finset (Sym2 V)} {P : List V}
    {t v_star : V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_nodup : P.Nodup)
    (h_odd : Odd P.length)
    (h_MU_perf : IsPerfectMatchingOn U M_U)
    (h_nonempty : P ≠ [])
    (h_head : P.head h_nonempty = t)
    (h_last : P.getLast h_nonempty = v_star)
    (h_t_in_U : t ∈ U)
    (h_vstar_notin_U : v_star ∉ U) :
    ∀ v ∈ insert v_star (U.erase t),
      ((swapPathEdges M_U P).filter (fun e => v ∈ e)).card = 1 := by
  intro v hv

  -- Unpack the membership
  simp only [Finset.mem_insert, Finset.mem_erase] at hv

  -- Feed the pure predicate into the degree theorem
  have h_MU_deg := (IsPerfectMatchingOn_iff_degree U M_U).mp h_MU_perf

  -- Hoist the length proof to the top so both CASE 1 and CASE 2 can use it!
  have h_last_notin_U : P.getLast h_nonempty ∉ U := by
    rw [h_last]
    exact h_vstar_notin_U
  have h_len : 1 < P.length :=
    path_length_gt_one_of_endpoints h_nonempty h_head h_t_in_U h_last_notin_U

  rcases hv with hv_eq | ⟨hv_neq_t, hv_in_U⟩
  · -- CASE 1: v = v_star
    -- Safely rewrite v to v_star in the goal without deleting v_star from the context
    rw [hv_eq]
    rw [degree_swapPathEdges M_U P v_star]

    -- 1. v_star is not in U, so its degree in M_U is 0
    have h_MU_vstar : (M_U.filter (fun e => v_star ∈ e)).card = 0 := by
      have h_closed := h_MU_deg.2.1
      have h_empty : M_U.filter (fun e => v_star ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he he_vstar
        exact h_vstar_notin_U (h_closed e he v_star he_vstar)
      rw [h_empty, Finset.card_empty]

    -- 2. Because M_U degree is 0, the intersection degree is also trivially 0
    have h_inter_vstar : ((M_U ∩ pathEdges P).filter (fun e => v_star ∈ e)).card = 0 := by
      have h_empty : (M_U ∩ pathEdges P).filter (fun e => v_star ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he he_vstar
        have he_MU : e ∈ M_U := (Finset.mem_inter.mp he).1
        exact h_vstar_notin_U (h_MU_deg.2.1 e he_MU v_star he_vstar)
      rw [h_empty, Finset.card_empty]

    -- 3. Path degree of tail is exactly 1
    have h_P_vstar : ((pathEdges P).filter (fun e => v_star ∈ e)).card = 1 := by
      have h_last_deg := pathEdges_deg_last h_nodup h_nonempty h_len
      rwa [h_last] at h_last_deg

    -- 4. Arithmetic: 0 + 1 - 2(0) = 1
    rw [h_MU_vstar, h_P_vstar, h_inter_vstar]

  · -- CASE 2: v ∈ U \ {t}
    by_cases h_v_in_P : v ∈ P
    · -- SUBCASE 2a: v is internal to P
      rw [degree_swapPathEdges M_U P v]

      -- 1. It is in U, so M_U degree is 1
      have h_MU_v : (M_U.filter (fun e => v ∈ e)).card = 1 := h_MU_deg.1 v hv_in_U

      -- 2. Internal path degree is 2
      have h_v_neq_head : v ≠ P.head h_nonempty := by
        rw [h_head]
        exact hv_neq_t

      have h_v_neq_last : v ≠ P.getLast h_nonempty := by
        intro h_eq
        rw [h_eq, h_last] at hv_in_U
        exact h_vstar_notin_U hv_in_U

      have h_P_v : ((pathEdges P).filter (fun e => v ∈ e)).card = 2 :=
        pathEdges_internal_degree h_nodup h_nonempty v h_v_in_P h_v_neq_head h_v_neq_last

      -- 3. Intersection degree is 1
      have h_inter_v : ((M_U ∩ pathEdges P).filter (fun e => v ∈ e)).card = 1 :=
        AlternatingPath_internal_degrees h_alt h_disjoint h_nodup h_odd h_nonempty h_len v h_v_in_P h_v_neq_head h_v_neq_last

      -- 4. Arithmetic: 1 + 2 - 2(1) = 1
      rw [h_MU_v, h_P_v, h_inter_v]

    · -- SUBCASE 2b: v is completely outside P
      rw [degree_swapPathEdges M_U P v]

      -- 1. It is in U, so M_U degree is 1
      have h_MU_v : (M_U.filter (fun e => v ∈ e)).card = 1 := h_MU_deg.1 v hv_in_U

      -- 2. It is not in P, so Path degree is 0
      have h_P_v : ((pathEdges P).filter (fun e => v ∈ e)).card = 0 :=
        pathEdges_deg_notin h_v_in_P

      -- 3. Therefore, intersection degree is 0
      have h_inter_v : ((M_U ∩ pathEdges P).filter (fun e => v ∈ e)).card = 0 := by
        have h_empty : (M_U ∩ pathEdges P).filter (fun e => v ∈ e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he he_v

          revert he he_v
          refine Sym2.inductionOn e (fun x y => ?_)
          intro he he_v

          have he_P : Sym2.mk (x, y) ∈ pathEdges P := (Finset.mem_inter.mp he).2
          have h_endpoints := mem_endpoints_of_mem_pathEdges he_P

          rcases Sym2.mem_iff.mp he_v with rfl | rfl
          · exact h_v_in_P h_endpoints.1
          · exact h_v_in_P h_endpoints.2
        rw [h_empty, Finset.card_empty]

      -- 4. Arithmetic: 1 + 0 - 2(0) = 1
      rw [h_MU_v, h_P_v, h_inter_v]


/-- Surgery Helper 2b.1: All edges in an alternating path belong to one of the two matchings. -/
lemma AlternatingPath_edges_subset {M1 M2 : Finset (Sym2 V)} {P : List V}
    (h : AlternatingPath M1 M2 P) : pathEdges P ⊆ M1 ∪ M2 := by
  induction h with
  | singleton _ _ _ => simp [pathEdges]
  | step M1' M2' u v vs he hrest ih =>
    have h_edges : pathEdges (u :: v :: vs) = insert (Sym2.mk (u, v)) (pathEdges (v :: vs)) := rfl
    rw [h_edges]
    intro e he_in
    rw [Finset.mem_insert] at he_in
    rcases he_in with rfl | he_tail
    · rw [Finset.mem_union]
      exact Or.inl he
    · have h_in_union := ih he_tail
      rw [Finset.mem_union] at h_in_union ⊢
      rcases h_in_union with h_M2 | h_M1
      · exact Or.inr h_M2
      · exact Or.inl h_M1

/-- Surgery Helper 2b.2: The first edge of an alternating path belongs to the starting matching. -/
lemma AlternatingPath_first_edge {M1 M2 : Finset (Sym2 V)} {t v_star : V} {P : List V}
    (h_alt : AlternatingPath M1 M2 P)
    (h_ne : P ≠ [])
    (h_head : P.head h_ne = t)
    (h_tail : P.getLast h_ne = v_star)
    (h_diff : t ≠ v_star) :
    ∃ e ∈ M1, e ∈ pathEdges P ∧ t ∈ e := by
  cases h_alt with
  | singleton M1' M2' x =>
    have h1 : x = t := h_head
    have h2 : x = v_star := h_tail
    -- Safely rewrite the difference hypothesis instead of using subst
    rw [← h1, ← h2] at h_diff
    exact False.elim (h_diff rfl)
  | step M1' M2' u v vs he hrest =>
    have h1 : u = t := h_head
    -- Use the native 'u' variable that exists in the pattern match
    use Sym2.mk (u, v)
    refine ⟨he, Finset.mem_insert_self _ _, ?_⟩
    -- Rewrite t back to u strictly for the endpoint membership proof
    rw [← h1]
    exact Sym2.mem_mk_left _ _

omit [DecidableEq V] in
/-- Surgery Helper 2b.3: A vertex in a perfect matching is incident to exactly one edge. -/
lemma IsPerfectMatchingOn_unique_edge {U : Finset V} {M : Finset (Sym2 V)}
    (h_perf : IsPerfectMatchingOn U M) {v : V} (hv : v ∈ U)
    {e1 e2 : Sym2 V} (he1_M : e1 ∈ M) (he1_v : v ∈ e1)
    (he2_M : e2 ∈ M) (he2_v : v ∈ e2) : e1 = e2 := by
  obtain ⟨e, _, he_uniq⟩ := h_perf.1 v hv
  have h1 := he_uniq e1 ⟨he1_M, he1_v⟩
  have h2 := he_uniq e2 ⟨he2_M, he2_v⟩
  rw [h1, h2]


/-- pathEdges of a NoDup list has no self-loops -/
lemma pathEdges_no_selfloops {P : List V} (h_nodup : P.Nodup) :
    ∀ e ∈ pathEdges P, ¬ e.IsDiag := by
  induction' P with u P ih;
  · simp +decide [ pathEdges ];
  · cases P <;> simp_all +decide [ pathEdges ]

/-
In a NoDup alternating path, the head vertex t only appears at position 0,
    so the only path edge incident to t is the first edge s(t, P[1]),
    which is in M_U. Therefore no edge in pathEdges P \ M_U is incident to t.
-/
lemma pathEdges_sdiff_not_incident_head {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P) (h_nodup : P.Nodup)
    (h_nonempty : P ≠ []) (h_len : 1 < P.length) (t : V)
    (h_head : P.head h_nonempty = t) :
    ∀ e ∈ pathEdges P \ M_U, t ∉ e := by
  intro e he h_in_e
  have h_not_in_P : t ∉ P.tail := by
    rcases P with ( _ | ⟨ x, _ | ⟨ y, P ⟩ ⟩ ) <;> simp_all +decide
  rcases P with ( _ | ⟨ u, _ | ⟨ v, vs ⟩ ⟩ ) <;> simp_all +decide
  rcases e with ⟨ ⟨ a, b ⟩ ⟩ ; simp_all +decide
  rcases h_in_e with ( rfl | rfl ) <;> simp_all +decide [ pathEdges ]
  · rcases he.1 with ( rfl | he );
    · exact he.2 ( alternatingPath_first_edge h_alt )
    · have := mem_endpoints_of_mem_pathEdges he; simp_all +decide
  · rcases he.1 with ( rfl | he ) <;> simp_all +decide
    · exact he ( by simpa [ Sym2.eq_swap ] using alternatingPath_first_edge h_alt )
    · have := mem_endpoints_of_mem_pathEdges he; aesop

/-- Every vertex on the path except possibly head and last is an endpoint of some M_U edge. -/
lemma interior_vertex_in_U {M_U M_V : Finset (Sym2 V)} {P : List V} {U : Finset V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_odd : Odd P.length)
    (h_MU_perf : IsPerfectMatchingOn U M_U)
    (h_nodup : P.Nodup) (h_nonempty : P ≠ [])
    (h_len : 1 < P.length) (v : V)
    (hv : v ∈ P) (hv_head : v ≠ P.head h_nonempty) (hv_last : v ≠ P.getLast h_nonempty) :
    v ∈ U := by
  -- Retrieve internal degree invariant
  have h_inter_deg := AlternatingPath_internal_degrees h_alt h_disjoint h_nodup h_odd h_nonempty h_len v hv hv_head hv_last

  -- Because the degree is 1, the filtered set is strictly non-empty
  have h_pos : 0 < ((M_U ∩ pathEdges P).filter (fun k => v ∈ k)).card := by omega

  -- Extract the specific edge e' from that non-empty set
  obtain ⟨e', he'⟩ := Finset.card_pos.mp h_pos

  -- Unpack the filter and intersection
  simp only [Finset.mem_filter, Finset.mem_inter] at he'
  rcases he' with ⟨⟨he_MU_e', _⟩, hv_in_e'⟩

  -- Feed this edge directly into the perfect matching closure property
  have h_MU_deg := (IsPerfectMatchingOn_iff_degree U M_U).mp h_MU_perf
  exact h_MU_deg.2.1 _ he_MU_e' v hv_in_e'

-- Helper: edge containment case 1: edges from M_U \ pathEdges P
lemma swap_edges_closed_MU {t v_star : V} {U : Finset V}
    {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_MU_perf : IsPerfectMatchingOn U M_U)
    --(h_nodup : P.Nodup)
    (h_nonempty : P ≠ [])
    (h_head : P.head h_nonempty = t)
    (h_last : P.getLast h_nonempty = v_star)
    (h_t_in_U : t ∈ U)
    (h_v_not_in_U : v_star ∉ U) :
    ∀ e ∈ M_U \ pathEdges P, ∀ w, w ∈ e → w ∈ insert v_star (U.erase t) := by
  intro e he w hw

  -- Unpack the set difference
  simp only [Finset.mem_sdiff] at he
  rcases he with ⟨he_MU, he_not_P⟩

  -- The edge is in M_U, so its vertices are in U
  have h_MU_deg := (IsPerfectMatchingOn_iff_degree U M_U).mp h_MU_perf
  have hw_in_U : w ∈ U := h_MU_deg.2.1 _ he_MU w hw

  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases h_w_eq_t : w = t
  · exfalso
    -- Retrieve the first edge of the path
    have h_first := AlternatingPath_first_edge h_alt h_nonempty h_head h_last
      (by intro h; rw [←h] at h_v_not_in_U; exact h_v_not_in_U h_t_in_U)
    rcases h_first with ⟨e1, he1_MU, he1_P, ht_in_e1⟩

    -- Substitute w for t
    have ht_in_e := h_w_eq_t ▸ hw

    -- By perfect matching, t has only one edge, so e1 = the current edge
    have h_e_eq_e1 := IsPerfectMatchingOn_unique_edge h_MU_perf h_t_in_U
      he_MU ht_in_e he1_MU ht_in_e1

    -- This contradicts e ∉ pathEdges P
    rw [h_e_eq_e1] at he_not_P
    exact he_not_P he1_P

  · -- Since w ∈ U and w ≠ t, it perfectly fits the shifted set
    exact Or.inr ⟨h_w_eq_t, hw_in_U⟩

-- Helper: edge containment case 2: edges from pathEdges P \ M_U
lemma swap_edges_closed_path {t v_star : V} {U : Finset V}
    {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_odd : Odd P.length)
    (h_MU_perf : IsPerfectMatchingOn U M_U)
    (h_nodup : P.Nodup)
    (h_nonempty : P ≠ [])
    (h_head : P.head h_nonempty = t)
    (h_last : P.getLast h_nonempty = v_star)
    (h_t_in_U : t ∈ U)
    (h_v_not_in_U : v_star ∉ U) :
    ∀ e ∈ pathEdges P \ M_U, ∀ w, w ∈ e → w ∈ insert v_star (U.erase t) := by
  intro e he w hw

  simp only [Finset.mem_sdiff] at he
  rcases he with ⟨he_P, he_not_MU⟩

  simp only [Finset.mem_insert, Finset.mem_erase]

  -- Unpack 'e' into 'Sym2.mk (x, y)' to extract path endpoints safely
  -- Reverting he_P and he_not_MU ensures they also get unpacked
  revert hw he_P he_not_MU
  refine Sym2.inductionOn e (fun x y => ?_)
  intro hw he_P he_not_MU

  have hw_in_P : w ∈ P := by
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact (mem_endpoints_of_mem_pathEdges he_P).1
    · exact (mem_endpoints_of_mem_pathEdges he_P).2

  by_cases h_w_eq_vstar : w = v_star
  · exact Or.inl h_w_eq_vstar
  · have h_len : 1 < P.length := path_length_gt_one_of_endpoints h_nonempty h_head h_t_in_U (by rwa [h_last])

    have h_w_neq_head : w ≠ t := by
      intro h_eq
      have h_not_t := pathEdges_sdiff_not_incident_head h_alt h_nodup h_nonempty h_len t h_head
      have h_t_in_e : t ∈ Sym2.mk (x, y) := h_eq ▸ hw
      have he_sdiff : Sym2.mk (x, y) ∈ pathEdges P \ M_U := Finset.mem_sdiff.mpr ⟨he_P, he_not_MU⟩
      exact h_not_t (Sym2.mk (x, y)) he_sdiff h_t_in_e

    have hw_in_U : w ∈ U := interior_vertex_in_U h_alt h_disjoint h_odd h_MU_perf h_nodup h_nonempty h_len w hw_in_P (by rwa [h_head]) (by rwa [h_last])
    exact Or.inr ⟨h_w_neq_head, hw_in_U⟩

/-- Combined edge containment -/
lemma swapPathEdges_edges_closed {t v_star : V} {U : Finset V}
    {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_odd : Odd P.length)
    (h_MU_perf : IsPerfectMatchingOn U M_U)
    (h_nodup : P.Nodup)
    (h_nonempty : P ≠ [])
    (h_head : P.head h_nonempty = t)
    (h_last : P.getLast h_nonempty = v_star)
    (h_t_in_U : t ∈ U)
    (h_v_not_in_U : v_star ∉ U) :
    ∀ e ∈ swapPathEdges M_U P, ∀ w, w ∈ e → w ∈ insert v_star (U.erase t) := by
  intro e he w hw

  -- Unfold the symmetric difference definition
  unfold swapPathEdges at he
  simp only [Finset.mem_union] at he

  -- Route to the appropriate helper based on which side of the union the edge is in
  rcases he with he_MU | he_P
  · -- Case 1: Edge is from M_U \ pathEdges P
    exact swap_edges_closed_MU h_alt h_MU_perf h_nonempty h_head h_last h_t_in_U h_v_not_in_U e he_MU w hw

  · -- Case 2: Edge is from pathEdges P \ M_U
    exact swap_edges_closed_path h_alt h_disjoint h_odd h_MU_perf h_nodup h_nonempty h_head h_last h_t_in_U h_v_not_in_U e he_P w hw

/-- no self-loops in swapPathEdges -/
lemma swapPathEdges_no_selfloops {U : Finset V}
    {M_U : Finset (Sym2 V)} {P : List V}
    (h_MU_perf : IsPerfectMatchingOn U M_U)
    (h_nodup : P.Nodup) :
    ∀ e ∈ swapPathEdges M_U P, ¬ e.IsDiag := by
  unfold swapPathEdges;
  intro e he
  simp [Finset.mem_union, Finset.mem_sdiff] at he
  cases he;
  · exact h_MU_perf.2.2 e ( by tauto );
  · have := pathEdges_no_selfloops h_nodup e; tauto;

/-- Master Surgery Lemma: Shifting the alternating path preserves
the perfect matching on the shifted vertex set. -/
lemma perfectMatching_swap_M_U {t v_star : V} {U : Finset V}
    {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_nodup : P.Nodup)
    (h_odd : Odd P.length)
    (h_MU : IsPerfectMatchingOn U M_U)
    (h_nonempty : P ≠ [])
    (h_head : P.head h_nonempty = t)
    (h_last : P.getLast h_nonempty = v_star)
    (h_t_in_U : t ∈ U)
    (h_v_not_in_U : v_star ∉ U) :
    IsPerfectMatchingOn (insert v_star (U.erase t)) (swapPathEdges M_U P) := by

  -- Convert the Perfect Matching definition to pure degree and edge constraints
  rw [IsPerfectMatchingOn_iff_degree]
  refine ⟨?_, ?_, ?_⟩

  -- 1. Prove the degrees of the shifted set are exactly 1
  · exact perfectMatching_swap_M_U_degrees h_alt h_disjoint h_nodup h_odd
      h_MU h_nonempty h_head h_last h_t_in_U h_v_not_in_U

  -- 2. Prove the edges strictly belong to the shifted set
  · exact swapPathEdges_edges_closed h_alt h_disjoint h_odd h_MU h_nodup h_nonempty h_head h_last h_t_in_U h_v_not_in_U

  -- 3. Prove there are no self-loops
  · intro v h_loop
    have h_no_diag := swapPathEdges_no_selfloops h_MU h_nodup _ h_loop
    exact h_no_diag (Sym2.mk_isDiag_iff.mpr rfl)

/-- Master Surgery Lemma, but now for M_V -/
lemma perfectMatching_swap_M_V {t v_star : V} {N : Finset V}
    {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_nodup : P.Nodup)
    (h_odd : Odd P.length)
    (h_MV : IsPerfectMatchingOn (N.erase t) M_V)
    (h_nonempty : P ≠ [])
    (h_head : P.head h_nonempty = t)
    (h_last : P.getLast h_nonempty = v_star)
    (h_t_in_N : t ∈ N)
    (h_v_in_N : v_star ∈ N)
    (h_t_neq_vstar : t ≠ v_star) :
    IsPerfectMatchingOn (N.erase v_star) (swapPathEdges M_V P) := by

  -- 1. Reverse the path. Because it's odd, M_V becomes the starting matching!
  have h_rev_alt := alternatingPath_reverse M_U M_V P h_alt h_odd
  have h_rev_nodup := List.nodup_reverse.mpr h_nodup
  have h_rev_nonempty : P.reverse ≠ [] := by simp [h_nonempty]

  -- 2. Flip the head and tail using the lemmas you already proved
  have h_rev_head : P.reverse.head h_rev_nonempty = v_star := by
    rw [head_reverse_eq_getLast P h_nonempty, h_last]
  have h_rev_last : P.reverse.getLast h_rev_nonempty = t := by
    rw [getLast_reverse_eq_head P h_nonempty, h_head]

  -- 3. Feed P.reverse into your Master Lemma for M_U!
  -- Mapping: M_U ↦ M_V, U ↦ N.erase t, t ↦ v_star, v_star ↦ t
  have h_swap := perfectMatching_swap_M_U
    h_rev_alt
    (by rw [pathEdges_reverse P]; exact h_disjoint.symm)
    h_rev_nodup
    (by rwa [List.length_reverse])
    h_MV
    h_rev_nonempty
    h_rev_head
    h_rev_last
    (Finset.mem_erase_of_ne_of_mem h_t_neq_vstar.symm h_v_in_N) -- v_star is in N \ {t}
    (by simp) -- t is obviously NOT in N \ {t}

  -- 4. Clean up the set theory and path edges
  rw [swapPathEdges_reverse] at h_swap

  -- The M_U lemma outputs: insert t ((N.erase t).erase v_star)
  -- This is definitionally equal to N.erase v_star
  have h_set_eq : insert t ((N.erase t).erase v_star) = N.erase v_star := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · -- Left to Right
      rintro (rfl | ⟨hx_neq_vstar, _, hx_in_N⟩)
      · -- Case 1: x = t. We use our context variables!
        exact ⟨h_t_neq_vstar, h_t_in_N⟩
      · -- Case 2: x is in the erased set
        exact ⟨hx_neq_vstar, hx_in_N⟩
    · -- Right to Left
      rintro ⟨hx_neq_vstar, hx_in_N⟩
      by_cases hx_eq_t : x = t
      · exact Or.inl hx_eq_t
      · exact Or.inr ⟨hx_neq_vstar, hx_eq_t, hx_in_N⟩

  rwa [h_set_eq] at h_swap

/-- Surgery Helper 4: Symmetric difference preserves localized disjointness. -/
lemma Disjoint_swapPathEdges {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath M_U M_V P) :
    Disjoint (swapPathEdges M_U P ∩ pathEdges P) (swapPathEdges M_V P ∩ pathEdges P) := by
  -- Disjoint A B means ∀ e ∈ A, e ∉ B
  rw [Finset.disjoint_left]
  intro e he_U he_V

  -- Unpack the intersections
  simp only [Finset.mem_inter] at he_U he_V
  have he_P : e ∈ pathEdges P := he_U.2

  -- Unfold the symmetric differences
  unfold swapPathEdges at he_U he_V
  simp only [Finset.mem_union, Finset.mem_sdiff] at he_U he_V

  -- If e is in the swap intersection, it must have come from P \ M_U (since e ∈ P)
  have he_not_MU : e ∉ M_U := by
    rcases he_U.1 with ⟨_, h_not_P⟩ | ⟨_, h_not_MU⟩
    · exact False.elim (h_not_P he_P)
    · exact h_not_MU

  -- Similarly, it must have come from P \ M_V
  have he_not_MV : e ∉ M_V := by
    rcases he_V.1 with ⟨_, h_not_P⟩ | ⟨_, h_not_MV⟩
    · exact False.elim (h_not_P he_P)
    · exact h_not_MV

  -- But because P is an alternating path, every edge MUST belong to M_U or M_V!
  have he_union := AlternatingPath_edges_subset h_alt he_P
  rw [Finset.mem_union] at he_union

  -- We extract the contradiction depending on which matching the edge actually belonged to
  rcases he_union with h_MU | h_MV
  · exact he_not_MU h_MU
  · exact he_not_MV h_MV

/--
Splits an algebraic product over the geometric symmetric difference of a matching `M`
and an alternating path `P`.

**Mathematical Context:**
The set `swapPathEdges M P` represents the edges of `M` after an alternating path
surgery, defined strictly as `(M \ P) ∪ (P \ M)`. This lemma distributes a product
over this union into two distinct factors:
1. The untouched edges: `M \ P`
2. The newly swapped edges: `P \ M`

**Architectural Purpose:**
This lemma serves as the strict API boundary ("firewall") between the geometric
set theory of graphs and the commutative algebra of the syzygy evaluation. By
absorbing the `Finset.disjoint_sdiff_sdiff` proof internally, it allows higher-level
algebraic proofs (like `evalTerm_w_invariant`) to split products without leaking
set-theoretic disjointness goals into the tactic state.
-/
lemma prod_swapPathEdges {V : Type*} [DecidableEq V]
    {β : Type*} [CommMonoid β]
    (M : Finset (Sym2 V)) (P : List V) (f : Sym2 V → β) :
    ∏ e ∈ swapPathEdges M P, f e =
    (∏ e ∈ M \ pathEdges P, f e) * (∏ e ∈ pathEdges P \ M, f e) := by
  unfold swapPathEdges
  exact Finset.prod_union (by
    -- A completely generic, set-theory proof for Disjoint (A \ B) (B \ A)
    rw [Finset.disjoint_left]
    intro e h_left h_right
    simp only [Finset.mem_sdiff] at h_left h_right
    exact h_left.2 h_right.1
  )

