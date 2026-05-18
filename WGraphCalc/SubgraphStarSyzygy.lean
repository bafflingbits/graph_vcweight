import WGraphCalc.Basic
import WGraphCalc.PerfectMatching
import WGraphCalc.StarSyzygy
import WGraphCalc.AlternatingPath

set_option linter.unusedSimpArgs false

/-!
# Generalized Subgraph-Star Syzygy Blueprint

This file contains the formalized statements, data objects, and proof stubs for
Theorem 6.3 (Generalized Subgraph-Star Syzygy). It follows a 5-phase decoupled
architecture designed to isolate geometric path surgery from commutative ring evaluations.
-/

open Classical
open Finset Sym2
open scoped BigOperators
open PerfectMatchingSum

variable {V C R S : Type*} [DecidableEq V] [Fintype V] [LinearOrder V]
  [DecidableEq C] [Fintype C] [CommRing R] [CommRing S]

-- ============================================================================
-- Phase 1: Base Algebra and Extended Generators
-- ============================================================================

/-- Extended T-edge evaluates all alternative color choices across the edge.
Lifts the variables into the target commutative ring S via the homomorphism ι. -/
noncomputable def extendedT (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (x : V → C) (e : Sym2 V) : S :=
  Sym2.lift ⟨
    fun u v =>
      ∑ a ∈ Finset.univ.filter (· ≠ x u),
        ∑ b ∈ Finset.univ.filter (· ≠ x v),
          vars.lam u (x u) a * vars.lam v (x v) b * ι (G.w u v a b),
    by
      intro u v
      convert sum_comm using 1;
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [ G.symm ] ; ring;
  ⟩ e

/-- The extended subgraph amplitude W^T(U, x) over all perfect matchings on U. -/
noncomputable def W_T (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (U : Finset V) (x : V → C) : S :=
  ∑ M ∈ PM U, ∏ e ∈ M, extendedT G ι vars x e

/-- The polynomial generator f_{2k}(x) for the Generalized Subgraph-Star Syzygy. -/
noncomputable def f_subgraph_star (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (k : ℕ) (x : V → C) : S :=
  let N := Finset.univ.erase s
  vars.z (x s) * ∑ U ∈ N.powerset.filter (fun U => U.card = 2 * k),
    W_T G ι vars U x * ∏ v ∈ N \ U, extendedR G ι vars s v x


-- ============================================================================
-- Phase 2: The Geometric Alternating Path Engine
-- (Strictly topological: no colors, no rings, no weights)
-- ============================================================================

-- implemented in AlternatingPath.lean

-- ============================================================================
-- Phase 3: The Decoupled State Architecture
-- ============================================================================

/-- Pure data structure representing a single algebraic term in the expansion. -/
structure TermData (V C : Type*) [DecidableEq V] [Fintype V] [LinearOrder V]
    [DecidableEq C] [Fintype C] (s : V) where
  -- Geometric Data
  U : Finset V
  M_U : Finset (Sym2 V)
  t : V
  M_V : Finset (Sym2 V)

  -- Coloring Data
  x : V → C
  -- The alternative choices y(v). We use a total function over all V.
  y : V → C
  -- The anchor choices d_v. We use a total function over all V.
  d : V → C

  -- A bundled path: a list 'val', and a proof 'property' that it has no duplicates
  -- This technically is redundant data given the above, but is convenient to have explicitly
  P : { l : List V // l.Nodup }

/-- Asserts that the TermData represents a unique alternating path. -/
def DefinesAlternatingPath {s : V} (tau : TermData V C s) : Prop :=
  AlternatingPath tau.M_U tau.M_V tau.P.val ∧
  ∃ (h_nonempty : tau.P.val ≠ []),
    tau.P.val.head h_nonempty = tau.t ∧
    tau.P.val.getLast h_nonempty ∈ (Finset.univ.erase s) \ tau.U ∧
    Odd tau.P.val.length

/-- Asserts that the TermData instance obeys all constraints of the expansion. -/
def IsValidTerm {s : V} (tau : TermData V C s) (k : ℕ) : Prop :=
  -- Geometric Constraints
  tau.U ⊆ Finset.univ.erase s ∧
  tau.U.card = 2 * k ∧
  tau.t ∈ tau.U ∧
  tau.M_U ∈ PM tau.U ∧
  tau.M_V ∈ PM ((Finset.univ.erase s).erase tau.t) ∧

  -- Localized Disjointness Constraint (Replacing global disjointness!)
  Disjoint (tau.M_U ∩ pathEdges tau.P.val) (tau.M_V ∩ pathEdges tau.P.val) ∧

  -- The Bundled Path Witness Constraint
  DefinesAlternatingPath tau ∧

  -- Coloring Constraints (Enforcing the inequality conditions)
  (∀ u ∈ tau.U, tau.y u ≠ tau.x u) ∧
  (∀ v ∈ (Finset.univ.erase s) \ tau.U, tau.y v ≠ tau.x v) ∧

  -- Cardinality / Default State Constraints
  (tau.y s = tau.x s) ∧
  (tau.d s = tau.x s) ∧
  (∀ u ∈ tau.U, tau.d u = tau.x s)

-- Because TermData is composed entirely of Fintypes, it is a Fintype.
noncomputable instance {s : V} : Fintype (TermData V C s) :=
  Fintype.ofEquiv
    (Finset V × Finset (Sym2 V) × V × Finset (Sym2 V) × (V → C) × (V → C) × (V → C) × { l : List V // l.Nodup })
    { toFun := fun ⟨U, M_U, t, M_V, x, y, d, P⟩ => { U := U, M_U := M_U, t := t, M_V := M_V, x := x, y := y, d := d, P := P }
      invFun := fun tau => ⟨tau.U, tau.M_U, tau.t, tau.M_V, tau.x, tau.y, tau.d, tau.P⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }

/-- The complete filtered set of valid configurations. -/
noncomputable def ValidTerms (s : V) (k : ℕ) : Finset (TermData V C s) :=
  (Finset.univ : Finset (TermData V C s)).filter (fun tau => IsValidTerm tau k)

/-- 1. Z-Coefficient: Global variables from the anchor and R-edges. -/
noncomputable def evalTerm_z {s : V} (tau : TermData V C s) (vars : SyzygyVars V C S) : S :=
  let N := Finset.univ.erase s
  vars.z (tau.x s) * ∏ v ∈ N \ tau.U, vars.z (tau.d v)

/-- 2. Lambda-Coefficient: Choice variables from T-edges and Star vertices. -/
noncomputable def evalTerm_lambda {s : V} (tau : TermData V C s) (vars : SyzygyVars V C S) : S :=
  let N := Finset.univ.erase s
  (∏ e ∈ tau.M_U, Sym2.lift ⟨
      fun u v => vars.lam u (tau.x u) (tau.y u) * vars.lam v (tau.x v) (tau.y v),
      by intro u v; simp; ring⟩ e) *
  (∏ v ∈ N \ tau.U, vars.lam v (tau.x v) (tau.y v))

/-- 3. W-Coefficient: Anchor target, T-edges, R-edges, and M_V edges. -/
noncomputable def evalTerm_w {s : V} (tau : TermData V C s)
    (G : VCGraph V C R) (ι : R →+* S) : S :=
  let N := Finset.univ.erase s
  ι (G.w s tau.t (tau.x s) (tau.x tau.t)) *
  (∏ e ∈ tau.M_U, Sym2.lift ⟨
      fun u v => ι (G.w u v (tau.y u) (tau.y v)),
      by intro u v; simp; rw [G.symm]⟩ e) *
  (∏ v ∈ N \ tau.U, ι (G.w s v (tau.d v) (tau.y v))) *
  (∏ e ∈ tau.M_V, ι (evalEdge G tau.x e))

/-- The composite algebraic term. -/
noncomputable def evalTerm {s : V} (tau : TermData V C s)
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) : S :=
  evalTerm_z tau vars * evalTerm_lambda tau vars * evalTerm_w tau G ι

-- ============================================================================
-- Structural Algebra Helpers
-- ============================================================================

/-- The anchor vertex 's' is never in the alternating path. -/
lemma anchor_notin_path {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    s ∉ tau.P.val := by
  rcases h with ⟨ hU, hP, hP' ⟩
  rcases hP'.2.2.2.2.1 with ⟨ hP₁, hP₂ ⟩
  grind +suggestions

omit [Fintype V] [LinearOrder V] in
/-- If an edge is in M_U but not in the alternating path, its endpoints are strictly disjoint from the path. -/
lemma edge_sdiff_path_disjoint_vertices_MU {U : Finset V} {M_U M_V : Finset (Sym2 V)} {P : List V}
    (h_perf : IsPerfectMatchingOn U M_U)
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_nodup : P.Nodup)
    (h_odd : Odd P.length)
    (h_nonempty : P ≠ [])
    (h_len : 1 < P.length)
    (h_tail_notin_U : P.getLast h_nonempty ∉ U)
    {e : Sym2 V} (he : e ∈ M_U \ pathEdges P)
    {v : V} (hv : v ∈ e) :
    v ∉ P := by
  intro hvP
  -- 1. Extract membership facts
  have he_MU : e ∈ M_U := (Finset.mem_sdiff.mp he).1
  have he_not_P : e ∉ pathEdges P := (Finset.mem_sdiff.mp he).2
  have hvU : v ∈ U := h_perf.2.1 e he_MU v hv

  -- 2. Since v ∈ U and tail ∉ U, v cannot be the tail
  have hv_neq_tail : v ≠ P.getLast h_nonempty := by
    intro h_eq
    rw [h_eq] at hvU
    exact h_tail_notin_U hvU

  -- 3. Retrieve the topological degrees of the path
  have h_deg_master := AlternatingPath_degrees h_alt h_disjoint h_nodup h_odd
  rcases h_deg_master with ⟨h_ne, h_deg_impl⟩
  have h_head_eq : P.head h_ne = P.head h_nonempty := rfl
  have h_last_eq : P.getLast h_ne = P.getLast h_nonempty := rfl
  have h_deg := h_deg_impl h_len

  -- 4. Prove that v must have exactly degree 1 in M_U ∩ P
  have h_deg_v : ((M_U ∩ pathEdges P).filter (fun e => v ∈ e)).card = 1 := by
    by_cases hv_head : v = P.head h_nonempty
    · rw [hv_head, ← h_head_eq]
      exact h_deg.1.1
    · rw [← h_head_eq] at hv_head
      rw [← h_last_eq] at hv_neq_tail
      exact (h_deg.2.2 v hvP hv_head hv_neq_tail).1

  -- 5. Extract the existing path edge e' that contains v
  have h_pos : 0 < ((M_U ∩ pathEdges P).filter (fun e => v ∈ e)).card := by omega
  obtain ⟨e', he'⟩ := Finset.card_pos.mp h_pos
  simp only [Finset.mem_filter, Finset.mem_inter] at he'
  rcases he' with ⟨⟨he'_MU, he'_P⟩, hv_in_e'⟩

  -- 6. Contradiction: Perfect matchings cannot have two distinct edges sharing v
  have h_eq : e = e' := IsPerfectMatchingOn_unique_edge h_perf hvU he_MU hv he'_MU hv_in_e'
  rw [h_eq] at he_not_P
  exact he_not_P he'_P

omit [Fintype V] [LinearOrder V] in
/-- If an edge is in M_V but not in the alternating path, its endpoints are strictly disjoint from the path. -/
lemma edge_sdiff_path_disjoint_vertices_MV {N : Finset V} {M_U M_V : Finset (Sym2 V)} {P : List V}
    {t : V}
    (h_perf : IsPerfectMatchingOn (N.erase t) M_V)
    (h_alt : AlternatingPath M_U M_V P)
    (h_disjoint : Disjoint (M_U ∩ pathEdges P) (M_V ∩ pathEdges P))
    (h_nodup : P.Nodup)
    (h_odd : Odd P.length)
    (h_nonempty : P ≠ [])
    (h_len : 1 < P.length)
    (h_head_eq_t : P.head h_nonempty = t)
    {e : Sym2 V} (he : e ∈ M_V \ pathEdges P)
    {v : V} (hv : v ∈ e) :
    v ∉ P := by
  intro hvP
  have he_MV : e ∈ M_V := (Finset.mem_sdiff.mp he).1
  have he_not_P : e ∉ pathEdges P := (Finset.mem_sdiff.mp he).2
  have hvN : v ∈ N.erase t := h_perf.2.1 e he_MV v hv

  have hv_neq_head : v ≠ P.head h_nonempty := by
    intro h_eq
    rw [h_head_eq_t] at h_eq
    have h_not_t : v ≠ t := Finset.ne_of_mem_erase hvN
    exact h_not_t h_eq

  have h_deg_master := AlternatingPath_degrees h_alt h_disjoint h_nodup h_odd
  rcases h_deg_master with ⟨h_ne, h_deg_impl⟩
  have h_head_eq : P.head h_ne = P.head h_nonempty := rfl
  have h_last_eq : P.getLast h_ne = P.getLast h_nonempty := rfl
  have h_deg := h_deg_impl h_len

  have h_deg_v : ((M_V ∩ pathEdges P).filter (fun e => v ∈ e)).card = 1 := by
    by_cases hv_tail : v = P.getLast h_nonempty
    · rw [hv_tail, ← h_last_eq]
      exact h_deg.2.1.2
    · rw [← h_head_eq] at hv_neq_head
      rw [← h_last_eq] at hv_tail
      exact (h_deg.2.2 v hvP hv_neq_head hv_tail).2

  have h_pos : 0 < ((M_V ∩ pathEdges P).filter (fun e => v ∈ e)).card := by omega
  obtain ⟨e', he'⟩ := Finset.card_pos.mp h_pos
  simp only [Finset.mem_filter, Finset.mem_inter] at he'
  rcases he' with ⟨⟨he'_MV, he'_P⟩, hv_in_e'⟩

  have h_eq : e = e' := IsPerfectMatchingOn_unique_edge h_perf hvN he_MV hv he'_MV hv_in_e'
  rw [h_eq] at he_not_P
  exact he_not_P he'_P

/-- Because V is finite, there exists a Nodup alternating path of maximum length. -/
lemma exists_maximal_alternating_path [Fintype V] {M_U M_V : Finset (Sym2 V)} {t : V}
    (ht_valid_start : ∃ P, AlternatingPath M_U M_V P ∧ P.Nodup ∧ P.head? = some t) :
    ∃ (P : List V), AlternatingPath M_U M_V P ∧ P.Nodup ∧ P.head? = some t ∧
    (∀ P' : List V, AlternatingPath M_U M_V P' → P'.Nodup → P'.head? = some t → P'.length ≤ P.length) := by
  sorry

/-- Degree/Cycle Helper 1: If an Odd-length path ends in U, we can extend it via M_U. -/
lemma alternating_path_extend_odd {U : Finset V} {M_U M_V : Finset (Sym2 V)}
    (h_perf_U : IsPerfectMatchingOn U M_U)
    {P : List V} {v : V}
    (h_alt : AlternatingPath M_U M_V P) (h_nodup : P.Nodup)
    (h_odd : Odd P.length) (h_last : P.getLast? = some v)
    (hv_in_U : v ∈ U) :
    ∃ (u : V), u ∉ P ∧ AlternatingPath M_U M_V (P ++ [u]) := by
  sorry

/-- Degree/Cycle Helper 2: If an Even-length path ends in V_set, we can extend it via M_V. -/
lemma alternating_path_extend_even {V_set : Finset V} {M_U M_V : Finset (Sym2 V)}
    (h_perf_V : IsPerfectMatchingOn V_set M_V)
    {P : List V} {v : V}
    (h_alt : AlternatingPath M_U M_V P) (h_nodup : P.Nodup)
    (h_even : Even P.length) (h_last : P.getLast? = some v)
    (hv_in_V : v ∈ V_set) :
    ∃ (u : V), u ∉ P ∧ AlternatingPath M_U M_V (P ++ [u]) := by
  sorry

omit [Fintype V] in
/--
Starting from a vertex `t` covered by `M_U` but not `M_V`, there exists
a simple, maximal alternating path terminating at some vertex `v` strictly
outside the domain of the *next* matching.
-/
lemma alternating_path_exists [Fintype V] {U V_set : Finset V} {M_U M_V : Finset (Sym2 V)}
    (h_perf_U : IsPerfectMatchingOn U M_U)
    (h_perf_V : IsPerfectMatchingOn V_set M_V)
    {t : V}
    (_ht_in_U : t ∈ U)
    (_ht_notin_V_set : t ∉ V_set) :
    ∃ (P : List V) (v : V),
      AlternatingPath M_U M_V P ∧
      P.Nodup ∧
      P.head? = some t ∧
      P.getLast? = some v ∧
      (Odd P.length → v ∉ U) ∧
      (Even P.length → v ∉ V_set) := by

  -- 1. Prove the set of valid paths is non-empty (the singleton path [t] is valid)
  have h_base_valid : ∃ P, AlternatingPath M_U M_V P ∧ P.Nodup ∧ P.head? = some t := by
    use [t]
    refine ⟨AlternatingPath.singleton M_U M_V t, List.nodup_singleton t, rfl⟩

  -- 2. Extract the maximal path
  obtain ⟨P_max, h_alt, h_nodup, h_head, h_max⟩ := exists_maximal_alternating_path h_base_valid

  -- 3. Extract the terminal vertex `v` safely
  have h_nonempty : P_max ≠ [] := by
    intro h_empty
    rw [h_empty] at h_head
    contradiction
  let v := P_max.getLast h_nonempty
  have h_last : P_max.getLast? = some v := List.getLast?_eq_some_getLast h_nonempty

  use P_max, v
  refine ⟨h_alt, h_nodup, h_head, h_last, ?_, ?_⟩

  -- 4. Prove termination conditions by contradicting maximality
  · -- Odd Parity Case
    intro h_odd hv_in_U
    obtain ⟨u, hu_notin, h_ext_alt⟩ := alternating_path_extend_odd h_perf_U h_alt h_nodup h_odd h_last hv_in_U

    -- Prove the extended path is Nodup using a clean 'by' block
    have h_ext_nodup : (P_max ++ [u]).Nodup := by
      rw [List.nodup_append]
      refine ⟨h_nodup, List.nodup_singleton u, ?_⟩
      intro x hx_in_P y hy_in_u h_eq
      simp only [List.mem_singleton] at hy_in_u
      -- Substitute the equalities to turn 'x ∈ P_max' into 'u ∈ P_max'
      rw [h_eq, hy_in_u] at hx_in_P
      exact hu_notin hx_in_P

    have h_ext_head : (P_max ++ [u]).head? = some t := by
      cases P_max
      · contradiction
      · exact h_head

    -- The extended path length contradicts maximality!
    have h_len_contra := h_max (P_max ++ [u]) h_ext_alt h_ext_nodup h_ext_head
    simp only [List.length_append, List.length_singleton] at h_len_contra
    omega

  · -- Even Parity Case
    intro h_even hv_in_V
    obtain ⟨u, hu_notin, h_ext_alt⟩ := alternating_path_extend_even h_perf_V h_alt h_nodup h_even h_last hv_in_V

    -- Prove the extended path is Nodup using the exact same robust pattern
    have h_ext_nodup : (P_max ++ [u]).Nodup := by
      rw [List.nodup_append]
      refine ⟨h_nodup, List.nodup_singleton u, ?_⟩
      intro x hx_in_P y hy_in_u h_eq
      simp only [List.mem_singleton] at hy_in_u
      rw [h_eq, hy_in_u] at hx_in_P
      exact hu_notin hx_in_P

    have h_ext_head : (P_max ++ [u]).head? = some t := by
      cases P_max
      · contradiction
      · exact h_head

    -- The extended path length contradicts maximality!
    have h_len_contra := h_max (P_max ++ [u]) h_ext_alt h_ext_nodup h_ext_head
    simp only [List.length_append, List.length_singleton] at h_len_contra
    omega

omit [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C] [CommRing R] [CommRing S] in
/-- An alternating path of length 1 starting and ending at t forces any other
    alternating path with the same endpoints to also be [t]. -/
lemma alternating_path_unique_singleton {U : Finset V} {M_U M_V : Finset (Sym2 V)}
    (h_perf_U : IsPerfectMatchingOn U M_U)
    {P : List V} {t : V}
    (h_alt : AlternatingPath M_U M_V P)
    (h_nodup : P.Nodup)
    (h_start : P.head? = some t)
    (h_end : P.getLast? = some t) :
    P = [t] := by
  have := List.nodup_iff_injective_get.mp h_nodup;
  rcases P with ( _ | ⟨ x, _ | ⟨ y, l ⟩ ⟩ ) <;> simp_all +decide;
  have := @this ⟨ 0, by simp +decide ⟩ ⟨ l.length + 1, by simp +decide ⟩ ; simp_all +decide ;
  grind

omit [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C] [CommRing R] [CommRing S] in
/-- Two alternating paths starting at the same vertex t must take the same first step,
    because the perfect matching uniquely determines the edge incident to t. -/
lemma alternating_path_unique_first_step {U : Finset V} {M_U M_V : Finset (Sym2 V)}
    (h_perf_U : IsPerfectMatchingOn U M_U)
    {w1 w2 : V} {rest1 rest2 : List V} {t : V}
    (h_alt1 : AlternatingPath M_U M_V (t :: w1 :: rest1))
    (h_alt2 : AlternatingPath M_U M_V (t :: w2 :: rest2))
    (h_nodup1 : (t :: w1 :: rest1).Nodup)
    (h_nodup2 : (t :: w2 :: rest2).Nodup) :
    w1 = w2 := by
  have h_edge1 : Sym2.mk (t, w1) ∈ M_U := by
    cases h_alt1 ; aesop
  have h_edge2 : Sym2.mk (t, w2) ∈ M_U := by
    exact alternatingPath_first_edge h_alt2
  have h_unique : ∀ e1 e2 : Sym2 V, e1 ∈ M_U → e1.IsDiag = false → e2 ∈ M_U → e2.IsDiag = false → t ∈ e1 → t ∈ e2 → e1 = e2 := by
    intros e1 e2 he1 he1_diag he2 he2_diag ht1 ht2
    have h_unique : ∀ v ∈ U, ∃! e ∈ M_U, v ∈ e := by
      exact h_perf_U.1;
    exact ExistsUnique.unique ( h_unique t ( h_perf_U.2.1 e1 he1 t ht1 ) ) ⟨ he1, ht1 ⟩ ⟨ he2, ht2 ⟩;
  specialize h_unique _ _ h_edge1 _ h_edge2 _ ; simp_all +decide;
  · simp +decide [ Sym2.IsDiag ];
    grind;
  · simp_all +decide [ Sym2.eq_iff ]

omit [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C] [CommRing R] [CommRing S] in
/--
Any two simple alternating paths with the same matchings that share
the same start and end vertices must be identical.
Proof by strong induction on the total length of P1.
-/
lemma alternating_path_unique {U V_set : Finset V} {M_U M_V : Finset (Sym2 V)}
    (h_perf_U : IsPerfectMatchingOn U M_U)
    (h_perf_V : IsPerfectMatchingOn V_set M_V)
    {P1 P2 : List V} {t v : V}
    (h_alt1 : AlternatingPath M_U M_V P1)
    (h_alt2 : AlternatingPath M_U M_V P2)
    (h_nodup1 : P1.Nodup)
    (h_nodup2 : P2.Nodup)
    (h_start1 : P1.head? = some t)
    (h_start2 : P2.head? = some t)
    (h_end1 : P1.getLast? = some v)
    (h_end2 : P2.getLast? = some v) :
    P1 = P2 := by
  revert h_nodup1 h_nodup2 h_start1 h_start2 h_end1 h_end2 h_alt1 h_alt2 M_V;
  intros M_V h_perf_V h_alt1 h_alt2 h_nodup1 h_nodup2 h_start1 h_start2 h_end1 h_end2
  induction' n : P1.length using Nat.strong_induction_on with n ih generalizing P1 P2 t v U V_set M_U M_V;
  rcases P1 with ( _ | ⟨ u, _ | ⟨ v, P1 ⟩ ⟩ ) <;> rcases P2 with ( _ | ⟨ u', _ | ⟨ v', P2 ⟩ ⟩ ) <;> norm_num at *;
  all_goals cases h_start1;
  any_goals tauto;
  · grind;
  · grind;
  · have h_unique_first_step : v = v' := by
      grind +suggestions;
    rcases h_alt1 with ( _ | ⟨ u, v, P1, he, hrest ⟩ ) ; rcases h_alt2 with ( _ | ⟨ u', v', P2, he', hrest' ⟩ ) ; simp_all +decide;
    grind


/-- Set theory helper: (P \ A) = B ∩ P when P ⊆ A ∪ B and they are disjoint on P. -/
lemma sdiff_eq_inter_of_subset_union {α : Type*} [DecidableEq α] {A B P : Finset α}
    (h_sub : P ⊆ A ∪ B) (h_disj : Disjoint (A ∩ P) (B ∩ P)) :
    P \ A = B ∩ P := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  constructor
  · intro ⟨hxP, hxA⟩
    have hx_union := h_sub hxP
    simp only [Finset.mem_union] at hx_union
    rcases hx_union with hA | hB
    · exact False.elim (hxA hA)
    · exact ⟨hB, hxP⟩
  · intro ⟨hxB, hxP⟩
    refine ⟨hxP, ?_⟩
    intro hxA
    have h1 : x ∈ A ∩ P := Finset.mem_inter.mpr ⟨hxA, hxP⟩
    have h2 : x ∈ B ∩ P := Finset.mem_inter.mpr ⟨hxB, hxP⟩
    exact Finset.disjoint_left.mp h_disj h1 h2

/-- Endpoint helper: Matchings do not contain the anchor `s`. -/
lemma endpoint_not_s {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (e : Sym2 V) (he : e ∈ tau.M_U ∪ tau.M_V) (v : V) (hv : v ∈ e) :
    v ≠ s := by
  intro hvs
  -- Safely replace v with s in `hv` without deleting `s` from the local context
  rw [hvs] at hv

  -- Explicitly convert the PM memberships to IsPerfectMatchingOn
  have hMU_perf := mem_PM.mp h.2.2.2.1
  have hMV_perf := mem_PM.mp h.2.2.2.2.1

  rcases Finset.mem_union.mp he with heU | heV
  · have h_in_U := (IsPerfectMatchingOn_iff_degree _ _).mp hMU_perf |>.2.1 e heU s hv
    have h_contra := h.1 h_in_U
    exact False.elim ((Finset.mem_erase.mp h_contra).1 rfl)
  · have h_in_N_t := (IsPerfectMatchingOn_iff_degree _ _).mp hMV_perf |>.2.1 e heV s hv
    have h_N_t_sub : (Finset.univ.erase s).erase tau.t ⊆ Finset.univ.erase s :=
      Finset.erase_subset tau.t (Finset.univ.erase s)
    have h_contra := h_N_t_sub h_in_N_t
    exact False.elim ((Finset.mem_erase.mp h_contra).1 rfl)

/-- Set theory helper: The Star Edges domain trades v_star for t. -/
lemma N_sdiff_Phi_U_eq {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty := h.2.2.2.2.2.2.1.2.choose
    let v_star := tau.P.val.getLast h_nonempty
    (Finset.univ.erase s) \ (insert v_star (tau.U.erase tau.t)) =
    insert tau.t (((Finset.univ.erase s) \ tau.U).erase v_star) := by
  intro h_nonempty v_star
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]

  -- Extract known facts from validity
  have ht_in_U := h.2.2.1
  have ht_neq_s : tau.t ≠ s := Finset.ne_of_mem_erase (h.1 ht_in_U)
  have hlast := h.2.2.2.2.2.2.1.2.choose_spec.2.1
  have hv_star_in_N : v_star ∈ Finset.univ.erase s := (Finset.mem_sdiff.mp hlast).1
  have hv_star_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp hlast).2

  have ht_neq_vstar : tau.t ≠ v_star := by
    intro h_eq
    rw [h_eq] at ht_in_U
    exact hv_star_notin_U ht_in_U

  constructor
  · -- Left to Right
    intro ⟨hx_neq_s, hx_not_U_prime⟩
    push_neg at hx_not_U_prime
    by_cases hx_t : x = tau.t
    · exact Or.inl hx_t
    · refine Or.inr ⟨hx_not_U_prime.1, hx_neq_s, ?_⟩
      exact hx_not_U_prime.2 hx_t
  · -- Right to Left
    intro h_RHS
    rcases h_RHS with hx_t | ⟨hx_neq_vstar, hx_neq_s, hx_notin_U⟩
    · rw [hx_t]
      refine ⟨ht_neq_s, ?_⟩
      push_neg
      refine ⟨ht_neq_vstar, ?_⟩
      intro h_contra
      -- h_contra is already `tau.t ≠ tau.t`, so we just feed it rfl!
      exact False.elim (h_contra rfl)
    · refine ⟨hx_neq_s, ?_⟩
      push_neg
      refine ⟨hx_neq_vstar, ?_⟩
      -- The goal here is `x ≠ tau.t → x ∉ tau.U`, so we introduce the inequality
      -- and pass the `hx_notin_U` fact we already have!
      intro _
      exact hx_notin_U

/-- Set theory helper: A product over A splits into A \ B and A ∩ B. -/
lemma prod_split_inter {α β : Type*} [DecidableEq α] [CommMonoid β] (A B : Finset α) (f : α → β) :
    ∏ x ∈ A, f x = (∏ x ∈ A \ B, f x) * (∏ x ∈ A ∩ B, f x) := by
  have h : A = (A \ B) ∪ (A ∩ B) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  conv_lhs => rw [h]
  exact Finset.prod_union (by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at h1 h2
    exact h1.2 h2.2
  )

-- ============================================================================
-- Phase 4: The Involution and Algebraic Evaluation
-- ============================================================================

/-- The Involution mapping Φ(τ) = τ'. Applies the path surgery and color swaps.

The key operations are:
1. Swap t ↔ v_star in U
2. Take symmetric difference of matchings with path edges
3. Reverse the path
4. Swap x and y along the path, with x(s) updated to d(v_star)
5. Adjust d to maintain validity constraints -/
noncomputable def Phi_Term {s : V} (tau : TermData V C s) (k : ℕ)
    (h : IsValidTerm tau k) : TermData V C s :=
  have h_path : DefinesAlternatingPath tau := h.2.2.2.2.2.2.1
  have h_nonempty : tau.P.val ≠ [] := h_path.2.choose
  let v_star := tau.P.val.getLast h_nonempty
  { U := insert v_star (tau.U.erase tau.t)
    t := v_star
    M_U := swapPathEdges tau.M_U tau.P.val
    M_V := swapPathEdges tau.M_V tau.P.val
    x := fun v =>
      if v = s then tau.d v_star
      else if v ∈ tau.P.val.toFinset then tau.y v
      else tau.x v
    y := fun v =>
      if v ∈ tau.P.val.toFinset then tau.x v
      else if v = s then tau.d v_star
      else tau.y v
    d := fun v =>
      if v = tau.t then tau.x s
      else if v ∈ insert v_star (tau.U.erase tau.t) then tau.d v_star
      else if v = s then tau.d v_star
      else tau.d v
    P := ⟨tau.P.val.reverse, List.nodup_reverse.mpr tau.P.property⟩ }

omit [Fintype V] [LinearOrder V] in
/-- Helper: Alternating paths are structurally preserved under valid edge supersets. -/
lemma AlternatingPath_mono {A B A' B' : Finset (Sym2 V)} {P : List V}
    (h_alt : AlternatingPath A B P)
    (hA : ∀ e ∈ pathEdges P, e ∈ A → e ∈ A')
    (hB : ∀ e ∈ pathEdges P, e ∈ B → e ∈ B') :
    AlternatingPath A' B' P := by
  -- Tell Lean to allow A' and B' to swap during the recursion
  induction h_alt generalizing A' B' with
  | singleton M1 M2 v =>
    exact AlternatingPath.singleton A' B' v
  | step M1 M2 u v vs he hrest ih =>
    have h_edges : pathEdges (u :: v :: vs) = insert (Sym2.mk (u, v)) (pathEdges (v :: vs)) := rfl
    apply AlternatingPath.step
    · apply hA (Sym2.mk (u, v)) (by rw [h_edges]; exact Finset.mem_insert_self _ _) he
    · -- Lean will now automatically instantiate ih with B' and A' swapped!
      apply ih
      · intro e he_P he_B
        apply hB e (by rw [h_edges]; exact Finset.mem_insert_of_mem he_P) he_B
      · intro e he_P he_A
        apply hA e (by rw [h_edges]; exact Finset.mem_insert_of_mem he_P) he_A

/-- Proves the Involution strictly yields a valid Alternating Path. -/
lemma DefinesAlternatingPath_Phi {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    DefinesAlternatingPath (Phi_Term tau k h) := by
  -- Unpack tau's path properties
  have h_path := h.2.2.2.2.2.2.1
  have h_alt := h_path.1
  have h_nonempty := h_path.2.choose
  have h_head := h_path.2.choose_spec.1
  have h_last := h_path.2.choose_spec.2.1
  have h_odd := h_path.2.choose_spec.2.2
  have h_disj := h.2.2.2.2.2.1

  let tau' := Phi_Term tau k h
  let v_star := tau.P.val.getLast h_nonempty

  -- The reversed path is trivially non-empty if the original was non-empty
  have h_rev_nonempty : tau'.P.val ≠ [] := by
    change tau.P.val.reverse ≠ []
    intro h_nil
    exact h_nonempty (List.reverse_eq_nil_iff.mp h_nil)

  -- Break down DefinesAlternatingPath into its 5 structural components
  refine ⟨?h_alt_new, h_rev_nonempty, ?h_head_new, ?h_last_new, ?h_odd_new⟩

  case h_alt_new =>
    change AlternatingPath tau'.M_U tau'.M_V tau.P.val.reverse

    -- Because P was odd, reversing it flawlessly swaps the starting matchings!
    have h_rev_alt := alternatingPath_reverse tau.M_U tau.M_V tau.P.val h_alt h_odd

    -- Now we just use our monotonic helper to upgrade the edge affiliations
    apply AlternatingPath_mono h_rev_alt
    · intro e he_P he_MV
      -- Expose the definition of M_U inside Phi_Term
      change e ∈ swapPathEdges tau.M_U tau.P.val
      unfold swapPathEdges
      rw [Finset.mem_union]
      right
      rw [Finset.mem_sdiff] -- Expand the sdiff AFTER choosing the right branch
      have h_e_P : e ∈ pathEdges tau.P.val := by
        rwa [pathEdges_reverse] at he_P
      refine ⟨h_e_P, ?_⟩
      intro he_MU
      -- If e is in M_U, it violates disjointness of (M_U ∩ P) and (M_V ∩ P)
      have h1 : e ∈ tau.M_U ∩ pathEdges tau.P.val := Finset.mem_inter.mpr ⟨he_MU, h_e_P⟩
      have h2 : e ∈ tau.M_V ∩ pathEdges tau.P.val := Finset.mem_inter.mpr ⟨he_MV, h_e_P⟩
      exact Finset.disjoint_left.mp h_disj h1 h2

    · intro e he_P he_MU
      -- Expose the definition of M_V inside Phi_Term
      change e ∈ swapPathEdges tau.M_V tau.P.val
      unfold swapPathEdges
      rw [Finset.mem_union]
      right
      rw [Finset.mem_sdiff] -- Expand the sdiff AFTER choosing the right branch
      have h_e_P : e ∈ pathEdges tau.P.val := by
        rwa [pathEdges_reverse] at he_P
      refine ⟨h_e_P, ?_⟩
      intro he_MV
      have h1 : e ∈ tau.M_U ∩ pathEdges tau.P.val := Finset.mem_inter.mpr ⟨he_MU, h_e_P⟩
      have h2 : e ∈ tau.M_V ∩ pathEdges tau.P.val := Finset.mem_inter.mpr ⟨he_MV, h_e_P⟩
      exact Finset.disjoint_left.mp h_disj h1 h2

  case h_head_new =>
    change tau.P.val.reverse.head h_rev_nonempty = v_star
    exact head_reverse_eq_getLast tau.P.val h_nonempty

  case h_last_new =>
    have h_t_in_U := h.2.2.1
    have h_U_sub := h.1
    have h_t_in_N : tau.t ∈ Finset.univ.erase s := h_U_sub h_t_in_U

    have h_last_val : tau'.P.val.getLast h_rev_nonempty = tau.t := by
      change tau.P.val.reverse.getLast h_rev_nonempty = tau.t
      rw [getLast_reverse_eq_head tau.P.val h_nonempty]
      exact h_head

    rw [h_last_val]
    rw [Finset.mem_sdiff]
    refine ⟨h_t_in_N, ?_⟩
    intro h_in
    change tau.t ∈ insert v_star (tau.U.erase tau.t) at h_in
    rw [Finset.mem_insert, Finset.mem_erase] at h_in
    rcases h_in with h_eq | ⟨h_neq, _⟩
    · -- If tau.t = v_star, we extract a contradiction from our initial conditions
      have hv_star_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp h_last).2
      rw [← h_eq] at hv_star_notin_U
      exact hv_star_notin_U h_t_in_U
    · -- If tau.t ≠ tau.t
      exact h_neq rfl

  case h_odd_new =>
    change Odd tau.P.val.reverse.length
    rw [List.length_reverse]
    exact h_odd

lemma Phi_Term_coloring_valid {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let tau' := Phi_Term tau k h
    (∀ u ∈ tau'.U, tau'.y u ≠ tau'.x u) ∧
    (∀ v ∈ (Finset.univ.erase s) \ tau'.U, tau'.y v ≠ tau'.x v) ∧
    (tau'.y s = tau'.x s) ∧
    (tau'.d s = tau'.x s) ∧
    (∀ u ∈ tau'.U, tau'.d u = tau'.x s) := by

  -- Extract path properties for easier access
  have h_path := h.2.2.2.2.2.2.1
  have h_nonempty := h_path.2.choose
  let v_star := tau.P.val.getLast h_nonempty
  have hv_star_sdiff := h_path.2.choose_spec.2.1
  have hv_star_N : v_star ∈ Finset.univ.erase s := (Finset.mem_sdiff.mp hv_star_sdiff).1
  have ht_N : tau.t ∈ Finset.univ.erase s := h.1 h.2.2.1

  -- Centralize the fact that y ≠ x for ALL vertices in N
  have h_y_neq_x_N : ∀ v ∈ Finset.univ.erase s, tau.y v ≠ tau.x v := by
    intro v hv
    by_cases h_in : v ∈ tau.U
    · exact h.2.2.2.2.2.2.2.1 v h_in
    · exact h.2.2.2.2.2.2.2.2.1 v (Finset.mem_sdiff.mpr ⟨hv, h_in⟩)

  -- Topologically, s cannot be in P because all P vertices are in N
  have hs_not_P : s ∉ tau.P.val.toFinset := by
    intro hs_in
    rw [List.mem_toFinset] at hs_in
    exact anchor_notin_path tau k h hs_in

  refine ⟨?h1, ?h2, ?h3, ?h4, ?h5⟩

  case h1 =>
    intro u hu
    have hu_N : u ∈ Finset.univ.erase s := by
      simp only [Phi_Term, Finset.mem_insert, Finset.mem_erase] at hu
      rcases hu with rfl | ⟨_, hu_U⟩
      · exact hv_star_N
      · exact h.1 hu_U
    have hu_neq_s : u ≠ s := Finset.ne_of_mem_erase hu_N
    have h_base := h_y_neq_x_N u hu_N

    simp only [Phi_Term]
    -- The if-then-else cleanly resolves based on path membership
    by_cases hP : u ∈ tau.P.val.toFinset
    · simp [hu_neq_s, hP]
      exact Ne.symm h_base
    · simp [hu_neq_s, hP]
      exact h_base

  case h2 =>
    intro v hv
    have hv_N : v ∈ Finset.univ.erase s := (Finset.mem_sdiff.mp hv).1
    have hv_neq_s : v ≠ s := Finset.ne_of_mem_erase hv_N
    have h_base := h_y_neq_x_N v hv_N

    simp only [Phi_Term]
    by_cases hP : v ∈ tau.P.val.toFinset
    · simp [hv_neq_s, hP]
      exact Ne.symm h_base
    · simp [hv_neq_s, hP]
      exact h_base

  case h3 =>
    simp only [Phi_Term]
    simp [hs_not_P]

  case h4 =>
    simp only [Phi_Term]
    -- Finset.mem_erase.mp gives us (tau.t ≠ s ∧ tau.t ∈ univ).
    -- We just extract the first half (.1) and flip it!
    have hs_neq_t : s ≠ tau.t := Ne.symm (Finset.mem_erase.mp ht_N).1
    have hs_neq_vstar : s ≠ v_star := Ne.symm (Finset.mem_erase.mp hv_star_N).1
    simp [hs_neq_t]

  case h5 =>
    intro u hu
    -- 1. Expose the definitions but DO NOT expand the set logic yet
    simp only [Phi_Term] at hu ⊢

    -- 2. Prove u ≠ tau.t to bypass the first `if` branch
    have hu_neq_t : u ≠ tau.t := by
      intro h_eq
      rw [h_eq] at hu
      simp only [Finset.mem_insert, Finset.mem_erase] at hu
      rcases hu with h_vstar | ⟨h_neq, _⟩
      · have ht_in_U := h.2.2.1
        have hv_star_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp hv_star_sdiff).2
        have h_in := ht_in_U
        rw [h_vstar] at h_in
        exact hv_star_notin_U h_in
      · exact h_neq rfl

    -- 3. Force Lean to step through the exact if-then-else paths we want:
    --    - eq_self_iff_true resolves `if s = s` on the RHS to true
    --    - if_neg bypasses the `if u = tau.t` on the LHS
    --    - if_pos triggers the `if u ∈ U'` on the LHS
    simp only [if_true, if_neg hu_neq_t, if_pos hu]

/-- Vertex color mapping logic on matchings based on path membership. -/
lemma x_eval_matching {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (v : V) (hv_not_s : v ≠ s) :
    (Phi_Term tau k h).x v = if v ∈ tau.P.val.toFinset then tau.y v else tau.x v := by
  unfold Phi_Term
  simp only [hv_not_s, if_false]

lemma y_eval_matching {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (v : V) (hv_not_s : v ≠ s) :
    (Phi_Term tau k h).y v = if v ∈ tau.P.val.toFinset then tau.x v else tau.y v := by
  unfold Phi_Term
  simp only [hv_not_s, if_false]


/- The Pillar Lemmas for Finset.sum_involution -/

/-- Pillar 1: The involution preserves the term's validity. -/
lemma Phi_Term_valid {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    IsValidTerm (Phi_Term tau k h) k := by
  -- 1. Unpack all validity hypotheses into the local context
  have hU_sub := h.1
  have hU_card := h.2.1
  have ht_in_U := h.2.2.1
  have hMU_perf := h.2.2.2.1
  have hMV_perf := h.2.2.2.2.1
  have hdisj := h.2.2.2.2.2.1
  have hpath := h.2.2.2.2.2.2.1

  -- Unpack the path witness data
  have hnonempty := hpath.2.choose
  have hhead := hpath.2.choose_spec.1
  have hlast := hpath.2.choose_spec.2.1
  have hodd := hpath.2.choose_spec.2.2

  let v_star := tau.P.val.getLast hnonempty

  -- Extract set exclusions directly from sdiff definition
  have hv_star_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp hlast).2
  have hv_star_in_N : v_star ∈ Finset.univ.erase s := (Finset.mem_sdiff.mp hlast).1
  have ht_in_N : tau.t ∈ Finset.univ.erase s := hU_sub ht_in_U

  have h_t_neq_vstar : tau.t ≠ v_star := by
    intro h_eq
    rw [h_eq] at ht_in_U
    exact hv_star_notin_U ht_in_U

  -- 2. Break apart the goal into its core conjuncts
  refine ⟨?h_U_sub, ?h_card, ?h_t_in, ?h_MU, ?h_MV, ?h_disj, ?h_path_def, ?h_color⟩

  case h_U_sub =>
    intro v hv
    simp only [Phi_Term, Finset.mem_insert, Finset.mem_erase] at hv
    rcases hv with rfl | ⟨_, hv_in_U⟩
    · exact hv_star_in_N
    · exact hU_sub hv_in_U

  case h_card =>
    simp only [Phi_Term]
    rw [Finset.card_insert_of_notMem (by intro h_contra; exact hv_star_notin_U (Finset.mem_of_mem_erase h_contra))]
    rw [Finset.card_erase_of_mem ht_in_U]
    -- Give omega the context that card > 0 so it can safely do subtraction
    have h_pos : 0 < tau.U.card := Finset.card_pos.mpr ⟨tau.t, ht_in_U⟩
    omega

  case h_t_in =>
    simp only [Phi_Term]
    exact Finset.mem_insert_self _ _

  case h_MU =>
    simp only [Phi_Term]
    rw [mem_PM] at hMU_perf ⊢
    exact perfectMatching_swap_M_U hpath.1 hdisj tau.P.property hodd hMU_perf
      hnonempty hhead rfl ht_in_U hv_star_notin_U

  case h_MV =>
    simp only [Phi_Term]
    rw [mem_PM] at hMV_perf ⊢
    exact perfectMatching_swap_M_V hpath.1 hdisj tau.P.property hodd hMV_perf
      hnonempty hhead rfl ht_in_N hv_star_in_N h_t_neq_vstar

  case h_disj =>
    simp only [Phi_Term]
    rw [pathEdges_reverse]
    exact Disjoint_swapPathEdges hpath.1

  case h_path_def =>
    exact DefinesAlternatingPath_Phi tau k h

  case h_color =>
    exact Phi_Term_coloring_valid tau k h

/-
Pillar 2: The transformation is a strict involution.
-/
lemma Phi_Term_involutive {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    Phi_Term (Phi_Term tau k h) k (Phi_Term_valid tau k h) = tau := by
  revert h;
  intro h
  -- Make a photocopy of `h` before `obtain` destroys it!
  have h_valid := h

  obtain ⟨hU, hM_U, ht, hM_V, hx, hy, hd, hP⟩ := h;
  obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hd

  -- Name the generalized proof so we can safely clear it later!
  generalize_proofs at *;

  unfold Phi_Term at *; simp_all +decide ;
  congr! 1;
  · convert swapPathEdges_involutive tau.M_U tau.P.val using 1;
    unfold swapPathEdges; simp +decide [ pathEdges_reverse ] ;
  · convert swapPathEdges_involutive tau.M_V tau.P.val using 1;
    unfold swapPathEdges; simp +decide [ pathEdges_reverse ] ;
  · grind;
  · ext v
    have hs_not_P := anchor_notin_path tau k h_valid
    have h_ys : tau.y s = tau.x s := hP.2.2.1
    split_ifs <;> simp_all
  · grind

/-
Pillar 3: The transformation has no fixed points.
-/
lemma Phi_Term_fixed_point_free {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    Phi_Term tau k h ≠ tau := by
  grind +locals

/-
Pillar 4: The involution perfectly negates the algebraic weight.
    a) the z factor (evalTerm_z) is invariant
    b) the edge weight factor (evalTerm_w) is invariant
    c) the lambda factor (evalTerm_lambda) flips sign
-/

lemma evalTerm_z_invariant {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (vars : SyzygyVars V C S) :
    evalTerm_z (Phi_Term tau k h) vars = evalTerm_z tau vars := by
  sorry

lemma evalTerm_w_invariant {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (G : VCGraph V C R) (ι : R →+* S) :
    evalTerm_w (Phi_Term tau k h) G ι = evalTerm_w tau G ι := by

  -- 0. Extract heavily used path facts to avoid deeply nested `.choose` calls
  have h_path := h.2.2.2.2.2.2.1
  have h_nonempty := h_path.2.choose
  have h_head := h_path.2.choose_spec.1
  have h_last := h_path.2.choose_spec.2.1
  have h_odd := h_path.2.choose_spec.2.2
  have h_disj := h.2.2.2.2.2.1
  have h_perf_U := mem_PM.mp h.2.2.2.1
  have h_perf_V := mem_PM.mp h.2.2.2.2.1
  have ht_in_U := h.2.2.1
  have h_nodup := tau.P.property
  have h_alt := h_path.1
  let v_star := tau.P.val.getLast h_nonempty
  have hv_star_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp h_last).2
  have h_len : 1 < tau.P.val.length := path_length_gt_one_of_endpoints h_nonempty h_head ht_in_U hv_star_notin_U

  -- 1. Unfold evaluation & geometric swaps
  unfold evalTerm_w
  dsimp only [Phi_Term]

  -- 2. Deploy the Matchings Firewall
  rw [prod_swapPathEdges tau.M_U tau.P.val]
  rw [prod_swapPathEdges tau.M_V tau.P.val]

  -- 3. Deploy the Star Edge Domain Firewall
  rw [N_sdiff_Phi_U_eq tau k h]

  -- Pull `tau.t` out of the new LHS product
  have h_t_notin : tau.t ∉ ((Finset.univ.erase s) \ tau.U).erase v_star := by
    simp only [Finset.mem_erase, Finset.mem_sdiff, not_and]
    intro _ _ hU
    exact hU ht_in_U
  rw [Finset.prod_insert h_t_notin]

  -- Pull `v_star` out of the old RHS product
  have hv_star_in : v_star ∈ (Finset.univ.erase s) \ tau.U := by
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h_last).1, hv_star_notin_U⟩

  have h_rhs_star_prod : ∏ v ∈ (Finset.univ.erase s) \ tau.U, ι (G.w s v (tau.d v) (tau.y v)) =
    ι (G.w s v_star (tau.d v_star) (tau.y v_star)) * ∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, ι (G.w s v (tau.d v) (tau.y v)) := by
    rw [← Finset.mul_prod_erase _ _ hv_star_in]
  rw [h_rhs_star_prod]

  -- 4. Set up the Cross-Matching Intersections
  have h_PMU_eq_MVP : pathEdges tau.P.val \ tau.M_U = tau.M_V ∩ pathEdges tau.P.val := by
    apply sdiff_eq_inter_of_subset_union (AlternatingPath_edges_subset h_alt) h_disj

  have h_PMV_eq_MUP : pathEdges tau.P.val \ tau.M_V = tau.M_U ∩ pathEdges tau.P.val := by
    have h_disj_symm : Disjoint (tau.M_V ∩ pathEdges tau.P.val) (tau.M_U ∩ pathEdges tau.P.val) := Disjoint.symm h_disj
    have h_sub_symm : pathEdges tau.P.val ⊆ tau.M_V ∪ tau.M_U := by
      rw [Finset.union_comm]
      exact AlternatingPath_edges_subset h_alt
    apply sdiff_eq_inter_of_subset_union h_sub_symm h_disj_symm

  -- Rewrite the crossed matching domains
  rw [h_PMU_eq_MVP, h_PMV_eq_MUP]

  -- 5. Block Congruence Helpers

  -- A: Untouched M_U
  have h_MU_untouched :
    (∏ e ∈ tau.M_U \ pathEdges tau.P.val, Sym2.lift ⟨fun u v => ι (G.w u v (if u ∈ tau.P.val.toFinset then tau.x u else if u = s then tau.d v_star else tau.y u) (if v ∈ tau.P.val.toFinset then tau.x v else if v = s then tau.d v_star else tau.y v)), by intro u v; simp; rw [G.symm]⟩ e) =
    (∏ e ∈ tau.M_U \ pathEdges tau.P.val, Sym2.lift ⟨fun u v => ι (G.w u v (tau.y u) (tau.y v)), by intro u v; simp; rw [G.symm]⟩ e) := by
    apply Finset.prod_congr rfl
    intro e he
    revert he
    refine Sym2.inductionOn e (fun u v => ?_)
    intro he
    have hu_not_P := edge_sdiff_path_disjoint_vertices_MU h_perf_U h_alt h_disj h_nodup h_odd h_nonempty h_len hv_star_notin_U he (Sym2.mem_mk_left u v)
    have hv_not_P := edge_sdiff_path_disjoint_vertices_MU h_perf_U h_alt h_disj h_nodup h_odd h_nonempty h_len hv_star_notin_U he (Sym2.mem_mk_right u v)
    have hu_not_s := endpoint_not_s tau k h _ (Finset.mem_union_left _ ((Finset.mem_sdiff.mp he).1)) u (Sym2.mem_mk_left u v)
    have hv_not_s := endpoint_not_s tau k h _ (Finset.mem_union_left _ ((Finset.mem_sdiff.mp he).1)) v (Sym2.mem_mk_right u v)
    simp [hu_not_P, hv_not_P, hu_not_s, hv_not_s]

  -- B: Untouched M_V
  have h_MV_untouched :
    (∏ e ∈ tau.M_V \ pathEdges tau.P.val, ι (evalEdge G (fun v => if v = s then tau.d v_star else if v ∈ tau.P.val.toFinset then tau.y v else tau.x v) e)) =
    (∏ e ∈ tau.M_V \ pathEdges tau.P.val, ι (evalEdge G tau.x e)) := by
    apply Finset.prod_congr rfl
    intro e he
    revert he
    refine Sym2.inductionOn e (fun u v => ?_)
    intro he
    have hu_not_P := edge_sdiff_path_disjoint_vertices_MV h_perf_V h_alt h_disj h_nodup h_odd h_nonempty h_len h_head he (Sym2.mem_mk_left u v)
    have hv_not_P := edge_sdiff_path_disjoint_vertices_MV h_perf_V h_alt h_disj h_nodup h_odd h_nonempty h_len h_head he (Sym2.mem_mk_right u v)
    have hu_not_s := endpoint_not_s tau k h _ (Finset.mem_union_right _ ((Finset.mem_sdiff.mp he).1)) u (Sym2.mem_mk_left u v)
    have hv_not_s := endpoint_not_s tau k h _ (Finset.mem_union_right _ ((Finset.mem_sdiff.mp he).1)) v (Sym2.mem_mk_right u v)
    have hu_eval : (if u = s then tau.d v_star else if u ∈ tau.P.val.toFinset then tau.y u else tau.x u) = tau.x u := by
      simp [hu_not_s, hu_not_P]
    have hv_eval : (if v = s then tau.d v_star else if v ∈ tau.P.val.toFinset then tau.y v else tau.x v) = tau.x v := by
      simp [hv_not_s, hv_not_P]
    rw [evalEdge_mk, evalEdge_mk]
    rw [hu_eval, hv_eval]

  -- C: Crossed M_V (New M_U edges)
  have h_crossed_MV :
    (∏ e ∈ tau.M_V ∩ pathEdges tau.P.val, Sym2.lift ⟨fun u v => ι (G.w u v (if u ∈ tau.P.val.toFinset then tau.x u else if u = s then tau.d v_star else tau.y u) (if v ∈ tau.P.val.toFinset then tau.x v else if v = s then tau.d v_star else tau.y v)), by intro u v; simp; rw [G.symm]⟩ e) =
    (∏ e ∈ tau.M_V ∩ pathEdges tau.P.val, ι (evalEdge G tau.x e)) := by
    apply Finset.prod_congr rfl
    intro e he
    revert he
    refine Sym2.inductionOn e (fun u v => ?_)
    intro he
    have he_P := (Finset.mem_inter.mp he).2
    have h_eps := mem_endpoints_of_mem_pathEdges he_P
    have hu_not_s := endpoint_not_s tau k h _ (Finset.mem_union_right _ ((Finset.mem_inter.mp he).1)) u (Sym2.mem_mk_left u v)
    have hv_not_s := endpoint_not_s tau k h _ (Finset.mem_union_right _ ((Finset.mem_inter.mp he).1)) v (Sym2.mem_mk_right u v)
    simp [h_eps.1, h_eps.2, hu_not_s, hv_not_s]
    change ι (G.w u v (tau.x u) (tau.x v)) = ι (evalEdge G tau.x s(u, v))
    rfl

  -- D: Crossed M_U (New M_V edges)
  have h_crossed_MU :
    (∏ e ∈ tau.M_U ∩ pathEdges tau.P.val, ι (evalEdge G (fun v => if v = s then tau.d v_star else if v ∈ tau.P.val.toFinset then tau.y v else tau.x v) e)) =
    (∏ e ∈ tau.M_U ∩ pathEdges tau.P.val, Sym2.lift ⟨fun u v => ι (G.w u v (tau.y u) (tau.y v)), by intro u v; simp; rw [G.symm]⟩ e) := by
    apply Finset.prod_congr rfl
    intro e he
    revert he
    refine Sym2.inductionOn e (fun u v => ?_)
    intro he
    have he_P := (Finset.mem_inter.mp he).2
    have h_eps := mem_endpoints_of_mem_pathEdges he_P
    have hu_not_s := endpoint_not_s tau k h _ (Finset.mem_union_left _ ((Finset.mem_inter.mp he).1)) u (Sym2.mem_mk_left u v)
    have hv_not_s := endpoint_not_s tau k h _ (Finset.mem_union_left _ ((Finset.mem_inter.mp he).1)) v (Sym2.mem_mk_right u v)
    have hu_eval : (if u = s then tau.d v_star else if u ∈ tau.P.val.toFinset then tau.y u else tau.x u) = tau.y u := by
      simp [hu_not_s, h_eps.1]
    have hv_eval : (if v = s then tau.d v_star else if v ∈ tau.P.val.toFinset then tau.y v else tau.x v) = tau.y v := by
      simp [hv_not_s, h_eps.2]
    rw [evalEdge_mk]
    rw [hu_eval, hv_eval]
    rfl

  -- E: Untouched Star Edges
  have h_star_untouched :
    (∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, ι (G.w s v (if v = tau.t then tau.x s else if v ∈ insert v_star (tau.U.erase tau.t) then tau.d v_star else if v = s then tau.d v_star else tau.d v) (if v ∈ tau.P.val.toFinset then tau.x v else if v = s then tau.d v_star else tau.y v))) =
    (∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, ι (G.w s v (tau.d v) (tau.y v))) := by
    apply Finset.prod_congr rfl
    intro v hv
    have hv_neq_vstar : v ≠ v_star := (Finset.mem_erase.mp hv).1
    have hv_notin_U : v ∉ tau.U := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
    have hv_neq_s : v ≠ s := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).1
    have hv_neq_t : v ≠ tau.t := by
      intro h_eq; rw [h_eq] at hv_notin_U; exact hv_notin_U ht_in_U
    have hv_notin_insert : v ∉ insert v_star (tau.U.erase tau.t) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      refine ⟨hv_neq_vstar, fun _ => hv_notin_U⟩
    have hv_not_P : v ∉ tau.P.val := by
      intro h_in
      have hv_neq_head : v ≠ tau.P.val.head h_nonempty := by
        intro h_eq
        rw [h_head] at h_eq
        exact hv_neq_t h_eq
      have h_in_U := interior_vertex_in_U h_alt h_disj h_odd h_perf_U h_nodup h_nonempty h_len v h_in hv_neq_head hv_neq_vstar
      exact hv_notin_U h_in_U
    simp [hv_neq_t, hv_notin_insert, hv_neq_s, hv_not_P]

  -- F: Evaluate Transposed Anchor Target
  have h_new_anchor :
    ι (G.w s v_star (if s = s then tau.d v_star else if s ∈ tau.P.val.toFinset then tau.y s else tau.x s) (if v_star = s then tau.d v_star else if v_star ∈ tau.P.val.toFinset then tau.y v_star else tau.x v_star)) =
    ι (G.w s v_star (tau.d v_star) (tau.y v_star)) := by
    have hv_star_in_P : v_star ∈ tau.P.val.toFinset := List.mem_toFinset.mpr (List.getLast_mem h_nonempty)
    have hv_star_neq_s : v_star ≠ s := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp h_last).1
    simp [hv_star_in_P, hv_star_neq_s]

  -- G: Evaluate Transposed Star Edge
  have h_new_star :
    ι (G.w s tau.t (if tau.t = tau.t then tau.x s else if tau.t ∈ insert v_star (tau.U.erase tau.t) then tau.d v_star else if tau.t = s then tau.d v_star else tau.d tau.t) (if tau.t ∈ tau.P.val.toFinset then tau.x tau.t else if tau.t = s then tau.d v_star else tau.y tau.t)) =
    ι (G.w s tau.t (tau.x s) (tau.x tau.t)) := by
    have ht_neq_s : tau.t ≠ s := Finset.ne_of_mem_erase (h.1 ht_in_U)
    have ht_in_P : tau.t ∈ tau.P.val.toFinset := by
      rw [← h_head]
      exact List.mem_toFinset.mpr (List.head_mem h_nonempty)
    simp [ht_neq_s, ht_in_P]

  -- 6. Evaluate Discrete Points and Reorder (CommRing handles this automatically)

  -- Apply all congruences!
  rw [h_MU_untouched, h_MV_untouched, h_crossed_MV, h_crossed_MU, h_star_untouched, h_new_anchor, h_new_star]

  -- Split the RHS matchings so they structurally match the LHS pieces
  rw [prod_split_inter tau.M_U (pathEdges tau.P.val)]
  rw [prod_split_inter tau.M_V (pathEdges tau.P.val)]

  -- The LHS and RHS now contain the exact same 7 algebraic factors. Let the CommRing sort them out!
  ring

lemma evalTerm_lambda_sign_flip {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (vars : SyzygyVars V C S) :
    evalTerm_lambda (Phi_Term tau k h) vars = - (evalTerm_lambda tau vars) := by
  sorry

lemma Phi_Term_cancels {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) :
    evalTerm (Phi_Term tau k h) G ι vars = - (evalTerm tau G ι vars) := by
  -- 1. Unfold only the high-level composite definition
  unfold evalTerm

  -- 2. Substitute the invariant and sign-flip lemmas
  rw [evalTerm_z_invariant tau k h vars]
  rw [evalTerm_w_invariant tau k h G ι]
  rw [evalTerm_lambda_sign_flip tau k h vars]

  -- 3. Z * (-L) * W = -(Z * L * W)
  ring

-- ============================================================================
-- Phase 5: The Expansion Partitioning
-- ============================================================================

/-- The portion of the generalized syzygy expansion where the anchor target t is NOT in the subgraph U.
These are the "Star Target" configurations which should algebraically collapse to zero. -/
noncomputable def star_target_expansion (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (k : ℕ) : S :=
  let N := Finset.univ.erase s
  ∑ x : V → C,
    vars.z (x s) * ∑ U ∈ N.powerset.filter (fun U => U.card = 2 * k),
      W_T G ι vars U x *
      (∏ v ∈ N \ U, extendedR G ι vars s v x) *
      -- The W(x) expansion strictly for targets t ∉ U (i.e. t ∈ N \ U)
      (∑ t ∈ N \ U, ι (G.w s t (x s) (x t)) * ι (W G ((Finset.univ.erase s).erase t) x))

/-- The portion of the generalized syzygy expansion where the anchor target t IS in the subgraph U.
These are the "Alternating Path" configurations that map to ValidTerms. -/
noncomputable def path_target_expansion (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (k : ℕ) : S :=
  let N := Finset.univ.erase s
  ∑ x : V → C,
    vars.z (x s) * ∑ U ∈ N.powerset.filter (fun U => U.card = 2 * k),
      W_T G ι vars U x *
      (∏ v ∈ N \ U, extendedR G ι vars s v x) *
      -- The W(x) expansion strictly for targets t ∈ U
      (∑ t ∈ U, ι (G.w s t (x s) (x t)) * ι (W G ((Finset.univ.erase s).erase t) x))

/-- Expanding W(x) on the anchor `s` partitions the summation into
the t ∉ U targets (Star Targets) and the t ∈ U targets (Path Targets). -/
lemma expansion_partition (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (s : V) (k : ℕ) :
    (∑ x : V → C, f_subgraph_star G ι vars s k x * ι (W G Finset.univ x)) =
    path_target_expansion G ι vars s k + star_target_expansion G ι vars s k := by
  sorry

/-- The Star Target Collapse Lemma.
Proves that the sum of all terms where the expansion target t ∉ U identically vanishes
due to the Subset Column Collapse mechanism on the R-edges. -/
lemma star_target_expansion_eq_zero (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (k : ℕ) :
    star_target_expansion G ι vars s k = 0 := by
  sorry

/--
Maps the raw geometric edge evaluations from the expansion into the bundled
`evalTerm` algebra. (You will adjust the LHS to match the inner term of your expansion).
-/
lemma path_target_eval_eq_evalTerm {s : V} {k : ℕ} (tau : TermData V C s)
    (h_valid : IsValidTerm tau k) (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) :
    -- TODO: Replace LHS with the actual inner summand of path_target_expansion
    evalTerm tau G ι vars = evalTerm tau G ι vars := by
  sorry

-- ============================================================================
-- The Main Sum Bijection
-- ============================================================================

/--
The Path Target to ValidTerms Bridge.
Proves that the surviving t ∈ U terms perfectly unpack into the discrete sum over ValidTerms.
-/
lemma path_target_eq_valid_term_sum (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (k : ℕ) :
    path_target_expansion G ι vars s k = ∑ tau ∈ ValidTerms s k, evalTerm tau G ι vars := by

  -- 1. Unfold the raw definition of the graph expansion
  unfold path_target_expansion

  -- 2. Use Finset.sum_bij to map the nested indices to the bundled `ValidTerms`
  apply Finset.sum_bij

    -- A. THE MAPPING (i): Build a TermData `tau` from the raw summation variables
    (fun raw_idx h_mem =>
      sorry
    )

    -- B. VALIDITY (hi): Prove the constructed `tau` belongs to `ValidTerms s k`
    (fun raw_idx h_mem => by
      sorry
    )

    -- C. INJECTIVITY (i_inj): Prove mapping is 1-to-1
    (fun idx1 h_mem1 idx2 h_mem2 h_eq => by
      sorry
    )

    -- D. SURJECTIVITY (i_surj): Prove every `ValidTerm` is hit by some raw index
    (fun tau h_tau_mem => by
      sorry
    )

    -- E. EQUIVALENCE (h): Prove the raw summand equals `evalTerm tau`
    (fun raw_idx h_mem => by
      -- Use `path_target_eval_eq_evalTerm` here
      sorry
    )



/-- The Master Expansion Bridge.
Proves that expanding W(x) and applying Subset Column Collapse to the t ∉ U targets
leaves a summation that exactly matches the flat sum over ValidTerms. -/
lemma master_expansion_eq_valid_term_sum
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (s : V) (k : ℕ) :
    (∑ x : V → C, f_subgraph_star G ι vars s k x * ι (W G Finset.univ x)) =
    ∑ tau ∈ ValidTerms s k, evalTerm tau G ι vars := by
  rw [expansion_partition]
  rw [star_target_expansion_eq_zero]
  rw [add_zero]
  exact path_target_eq_valid_term_sum G ι vars s k

-- ============================================================================
-- Phase 6: The Subgraph-Star Syzgy Theorem
-- ============================================================================

/--
  Theorem 6.3 (Generalized Subgraph-Star Syzygy).
  The summation of the polynomial generator f_{2k}(x) against W(x) identically vanishes.
-/
theorem generalized_subgraph_star_syzygy
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (s : V) (k : ℕ) :
    ∑ x : V → C, f_subgraph_star G ι vars s k x * ι (W G Finset.univ x) = 0 := by
  -- 1. Bridge from the polynomials to the discrete ValidTerm space
  rw [master_expansion_eq_valid_term_sum G ι vars s k]

  -- 2. Execute the involution via Mathlib's sum_involution!
  have mem_valid : ∀ tau, tau ∈ ValidTerms s k ↔ tau ∈ (Finset.univ : Finset (TermData V C s)) ∧ IsValidTerm tau k := by
    intro tau; simp [ValidTerms]
  refine Finset.sum_involution
    (fun tau h_mem => Phi_Term tau k ((mem_valid tau).mp h_mem).2) ?_ ?_ ?_ ?_

  · -- Sum cancels (Pillar 4)
    intro tau h_mem
    have h_valid := ((mem_valid tau).mp h_mem).2
    rw [Phi_Term_cancels tau k h_valid G ι vars]
    ring

  · -- No fixed points (Pillar 3)
    intro tau h_mem _
    exact Phi_Term_fixed_point_free tau k ((mem_valid tau).mp h_mem).2

  · -- Image is valid (Pillar 1)
    intro tau h_mem
    rw [mem_valid]
    exact ⟨Finset.mem_univ _, Phi_Term_valid tau k ((mem_valid tau).mp h_mem).2⟩

  · -- Is an involution (Pillar 2)
    intro tau h_mem
    exact Phi_Term_involutive tau k ((mem_valid tau).mp h_mem).2


