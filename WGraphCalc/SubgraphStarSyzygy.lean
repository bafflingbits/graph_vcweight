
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

-- ====== alternating path ont M_U, M_V, starting at t in U, exists

omit [Fintype V] [LinearOrder V] in
/-- Removing a non-diagonal edge from a perfect matching gives a PM on the reduced set. -/
lemma pm_erase_edge {U : Finset V} {M : Finset (Sym2 V)} {u v : V}
    (hM : IsPerfectMatchingOn U M) (he : s(u, v) ∈ M) (huv : u ≠ v) :
    IsPerfectMatchingOn (U.erase u |>.erase v) (M.erase s(u, v)) := by
  unfold IsPerfectMatchingOn at *;
  refine' ⟨ _, _, _ ⟩ <;> simp_all +decide [ ExistsUnique, and_assoc ];
  · grind;
  · grind +revert

omit [Fintype V] [LinearOrder V] in
/-- Given a PM on U with v ∈ U, there exists a partner w ≠ v with s(v,w) ∈ M and w ∈ U. -/
lemma pm_partner_exists {U : Finset V} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatchingOn U M) (v : V) (hv : v ∈ U) :
    ∃ w, w ∈ U ∧ w ≠ v ∧ s(v, w) ∈ M := by
  grind +suggestions

omit [Fintype V] [LinearOrder V] in
/-- Vertices in edges of a reduced matching are not t or u. -/
lemma pm_erase_vertex_not_in {U : Finset V} {M : Finset (Sym2 V)} {t u : V}
    (hM : IsPerfectMatchingOn U M) (he_tu : s(t, u) ∈ M) (htu : t ≠ u)
    (e : Sym2 V) (he : e ∈ M.erase s(t, u)) (w : V) (hw : w ∈ e) :
    w ≠ t ∧ w ≠ u := by
  grind +suggestions

omit [DecidableEq V] [Fintype V] [LinearOrder V] in
/-- All vertices of an alternating path for reduced matchings avoid t and u,
    provided the path head also avoids them. -/
lemma alt_path_vertices_avoid {M_U' M_V' : Finset (Sym2 V)}
    (hMU_closed : ∀ e ∈ M_U', ∀ w, w ∈ e → w ≠ t ∧ w ≠ u)
    (hMV_closed : ∀ e ∈ M_V', ∀ w, w ∈ e → w ≠ t ∧ w ≠ u)
    {P : List V}
    (h_alt : AlternatingPath M_U' M_V' P)
    (h_head : ∀ v, P.head? = some v → v ≠ t ∧ v ≠ u) :
    ∀ v ∈ P, v ≠ t ∧ v ≠ u := by
  induction' h_alt with a b vs he hrest ih_V';
  · grind;
  · grind

omit [Fintype V] [LinearOrder V] in
/-- Base case: construct a length-3 alternating path [t, u, v] with v ∉ U. -/
lemma alt_path_base {U N : Finset V} {M_U M_V : Finset (Sym2 V)} {t u v : V}
    (hMU : IsPerfectMatchingOn U M_U) (hMV : IsPerfectMatchingOn (N.erase t) M_V)
    (ht : t ∈ U) (hU : U ⊆ N)
    (hu_U : u ∈ U) (hu_ne_t : u ≠ t) (h_tu : s(t, u) ∈ M_U)
    (hv_Nt : v ∈ N.erase t) (hv_ne_u : v ≠ u) (h_uv : s(u, v) ∈ M_V)
    (hv_notin_U : v ∉ U) :
    ∃ (P : { l : List V // l.Nodup }),
      AlternatingPath M_U M_V P.val ∧
      ∃ (h : P.val ≠ []),
        P.val.head h = t ∧
        P.val.getLast h ∈ N \ U ∧
        Odd P.val.length ∧
        Disjoint (M_U ∩ pathEdges P.val) (M_V ∩ pathEdges P.val) := by
  refine' ⟨ ⟨ [ t, u, v ], _ ⟩, _, _, _, _, _ ⟩ <;> simp_all +decide [ AlternatingPath ];
  · grind;
  · constructor;
    · exact h_tu;
    · constructor;
      · exact h_uv;
      · constructor;
  · exact Finset.mem_of_mem_erase hv_Nt;
  · simp +decide [ pathEdges ];
    simp +decide [ Finset.disjoint_left, * ];
    grind +suggestions

omit [Fintype V] [LinearOrder V] in
/-
The vertices of P' (alternating path in reduced matchings) avoid t and u.
-/
lemma alt_path_extend_avoid {U N : Finset V} {M_U M_V : Finset (Sym2 V)} {t u v : V}
    (hMU : IsPerfectMatchingOn U M_U) (hMV : IsPerfectMatchingOn (N.erase t) M_V)
    (hu_ne_t : u ≠ t) (h_tu : s(t, u) ∈ M_U)
    (hv_Nt : v ∈ N.erase t) (hv_ne_u : v ≠ u) (h_uv : s(u, v) ∈ M_V)
    {P' : List V}
    (hP'_alt : AlternatingPath (M_U.erase s(t, u)) (M_V.erase s(u, v)) P')
    (hP'_ne : P' ≠ [])
    (hP'_head : P'.head hP'_ne = v) :
    ∀ w ∈ P', w ≠ t ∧ w ≠ u := by
  apply alt_path_vertices_avoid;
  any_goals assumption;
  · exact fun e a w a_1 => pm_erase_vertex_not_in hMU h_tu (id (Ne.symm hu_ne_t)) e a w a_1
  · intro e he w hw;
    have := pm_erase_vertex_not_in hMV h_uv ( Ne.symm hv_ne_u ) e he w hw; simp_all +decide ;
    have := hMV.2.1 e he.2 w hw; aesop;
  · cases P' <;> simp_all +decide [ List.head? ]

omit [Fintype V] [LinearOrder V] in
/-
Inductive step: extend a path P' from v to v* by prepending [t, u].
-/
lemma alt_path_extend {U N : Finset V} {M_U M_V : Finset (Sym2 V)} {t u v : V}
    (hMU : IsPerfectMatchingOn U M_U) (hMV : IsPerfectMatchingOn (N.erase t) M_V)
    (ht : t ∈ U) (hU : U ⊆ N)
    (hu_U : u ∈ U) (hu_ne_t : u ≠ t) (h_tu : s(t, u) ∈ M_U)
    (hv_Nt : v ∈ N.erase t) (hv_ne_u : v ≠ u) (h_uv : s(u, v) ∈ M_V)
    (hv_in_U : v ∈ U)
    (P' : { l : List V // l.Nodup })
    (hP'_alt : AlternatingPath (M_U.erase s(t, u)) (M_V.erase s(u, v)) P'.val)
    (hP'_ne : P'.val ≠ [])
    (hP'_head : P'.val.head hP'_ne = v)
    (hP'_last : P'.val.getLast hP'_ne ∈ N \ U)
    (hP'_odd : Odd P'.val.length)
    (hP'_disj : Disjoint ((M_U.erase s(t, u)) ∩ pathEdges P'.val)
                          ((M_V.erase s(u, v)) ∩ pathEdges P'.val)) :
    ∃ (P : { l : List V // l.Nodup }),
      AlternatingPath M_U M_V P.val ∧
      ∃ (h : P.val ≠ []),
        P.val.head h = t ∧
        P.val.getLast h ∈ N \ U ∧
        Odd P.val.length ∧
        Disjoint (M_U ∩ pathEdges P.val) (M_V ∩ pathEdges P.val) := by
  refine' ⟨ ⟨ t :: u :: P'.val, _ ⟩, _, _, _, _, _ ⟩ <;> simp_all +decide [ AlternatingPath ];
  · have h_avoid : ∀ w ∈ P'.val, w ≠ t ∧ w ≠ u := by
      apply_rules [ alt_path_extend_avoid ];
      exact Finset.mem_erase_of_ne_of_mem hv_Nt.1 hv_Nt.2;
    exact ⟨ ⟨ Ne.symm hu_ne_t, fun h => h_avoid t h |>.1 rfl ⟩, fun h => h_avoid u h |>.2 rfl, P'.2 ⟩;
  · constructor;
    · exact h_tu;
    · cases P' ; simp_all +decide [ AlternatingPath ];
      cases ‹List V› <;> simp_all +decide [ AlternatingPath ];
      constructor;
      · assumption;
      · have h_alt_mono : ∀ {M1 M2 M1' M2' : Finset (Sym2 V)} {P : List V}, M1' ⊆ M1 → M2' ⊆ M2 → AlternatingPath M1' M2' P → AlternatingPath M1 M2 P := by
          intros M1 M2 M1' M2' P hM1 hM2 hP; exact (by
          induction' hP with M1' M2' v hP ih generalizing M1 M2;
          · exact AlternatingPath.singleton M1 M2 v;
          · exact AlternatingPath.step _ _ _ _ _ ( hM1 ‹_› ) ( by solve_by_elim ));
        exact h_alt_mono ( Finset.erase_subset _ _ ) ( Finset.erase_subset _ _ ) hP'_alt;
  · simp_all +decide [ Finset.disjoint_left, pathEdges ];
    refine' ⟨ _, _ ⟩;
    · grind +suggestions;
    · intro a ha ha' ha''; rcases eq_or_ne a s(t, u) with rfl | ha_ne_tu <;> simp_all +decide ;
      · have := hMV.1 t; simp_all +decide [ IsPerfectMatchingOn ] ;
        exact hMV.2.1 _ ha'' _ ( Sym2.mem_iff.mpr ( Or.inl rfl ) ) |>.1 rfl;
      · cases eq_or_ne a s(u, v) <;> simp_all +decide [ pathEdges ];
        · grind +suggestions;
        · cases P' ; simp_all +decide [ pathEdges ];
          cases ‹List V› <;> simp_all +decide [ pathEdges ]

omit [Fintype V] [LinearOrder V] in
/-
The core existence theorem for alternating paths.
-/
theorem alternating_path_exists
    {U N : Finset V} {M_U M_V : Finset (Sym2 V)} {t : V}
    (hMU : IsPerfectMatchingOn U M_U)
    (hMV : IsPerfectMatchingOn (N.erase t) M_V)
    (ht : t ∈ U)
    (hU : U ⊆ N) :
    ∃ (P : { l : List V // l.Nodup }),
      AlternatingPath M_U M_V P.val ∧
      ∃ (h : P.val ≠ []),
        P.val.head h = t ∧
        P.val.getLast h ∈ N \ U ∧
        Odd P.val.length ∧
        Disjoint (M_U ∩ pathEdges P.val) (M_V ∩ pathEdges P.val) := by
  -- By strong induction on U.card.
  induction' n : U.card using Nat.strong_induction_on with n ih generalizing U N M_U M_V t;
  obtain ⟨u, hu_U, hu_ne_t, h_tu⟩ : ∃ u, u ∈ U ∧ u ≠ t ∧ s(t, u) ∈ M_U := by
    exact pm_partner_exists hMU t ht
  obtain ⟨v, hv_Nt, hv_ne_u, h_uv⟩ : ∃ v, v ∈ N.erase t ∧ v ≠ u ∧ s(u, v) ∈ M_V := by
    have := pm_partner_exists hMV u ( Finset.mem_erase_of_ne_of_mem hu_ne_t ( hU hu_U ) ) ; aesop;
  by_cases hv_in_U : v ∈ U;
  · -- Let M_U' = M_U.erase s(t,u), M_V' = M_V.erase s(u,v), U' = (U.erase t).erase u, N' = (N.erase t).erase u.
    set M_U' := M_U.erase s(t, u)
    set M_V' := M_V.erase s(u, v)
    set U' := (U.erase t).erase u
    set N' := (N.erase t).erase u;
    -- By the induction hypothesis, there exists an alternating path P' from v to v* in M_U' and M_V'.
    obtain ⟨P', hP'_alt, hP'_ne, hP'_head, hP'_last, hP'_odd, hP'_disj⟩ : ∃ P' : { l : List V // l.Nodup },
      AlternatingPath M_U' M_V' P'.val ∧
      ∃ (h : P'.val ≠ []),
        P'.val.head h = v ∧
        P'.val.getLast h ∈ N' \ U' ∧
        Odd P'.val.length ∧
        Disjoint (M_U' ∩ pathEdges P'.val) (M_V' ∩ pathEdges P'.val) := by
          apply ih (U'.card);
          grind;
          · convert pm_erase_edge hMU h_tu ( Ne.symm hu_ne_t ) using 1;
          · convert pm_erase_edge hMV h_uv ( by tauto ) using 1;
          · grind +splitIndPred;
          · exact Finset.erase_subset_erase _ ( Finset.erase_subset_erase _ hU );
          · rfl;
    apply alt_path_extend hMU hMV ht hU hu_U hu_ne_t h_tu hv_Nt hv_ne_u h_uv hv_in_U P' hP'_alt hP'_ne hP'_head (by
    grind +revert) hP'_odd (by
    grind +qlia);
  · apply alt_path_base hMU hMV ht hU hu_U hu_ne_t h_tu hv_Nt hv_ne_u h_uv hv_in_U

-- ====== alternating path on M_U, M_V, from t -> v, is unique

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

omit [DecidableEq V] [Fintype V] [LinearOrder V]
     [DecidableEq C] [Fintype C] [CommRing R] [CommRing S] in
/-- Two alternating paths with the same matchings, same start, endpoints not in U,
    and odd length must be identical. Generalized version that works with induction
    because the matching domain V_set is independent of the starting vertex. -/
lemma alternating_path_agree_gen
    {M_U M_V : Finset (Sym2 V)} {U V_set : Finset V}
    (h_perf_U : IsPerfectMatchingOn U M_U)
    (h_perf_V : IsPerfectMatchingOn V_set M_V)
    (P1 P2 : List V)
    (h_alt1 : AlternatingPath M_U M_V P1)
    (h_alt2 : AlternatingPath M_U M_V P2)
    (h_nodup1 : P1.Nodup)
    (h_nodup2 : P2.Nodup)
    (h_ne1 : P1 ≠ [])
    (h_ne2 : P2 ≠ [])
    (h_head : P1.head h_ne1 = P2.head h_ne2)
    (h_last1 : P1.getLast h_ne1 ∉ U)
    (h_last2 : P2.getLast h_ne2 ∉ U)
    (h_odd1 : Odd P1.length)
    (h_odd2 : Odd P2.length) :
    P1 = P2 := by
  induction' hn : P1.length using Nat.strong_induction_on with n ih generalizing P1 P2 M_U M_V U V_set
  rcases P1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest1⟩⟩⟩
  · exact absurd rfl h_ne1
  · rcases P2 with _ | ⟨d, _ | ⟨e, rest2⟩⟩
    · exact absurd rfl h_ne2
    · simp at h_head; subst h_head; rfl
    · simp at h_head; subst h_head
      exact absurd (h_perf_U.2.1 _ (alternatingPath_first_edge h_alt2) a (Sym2.mem_mk_left a e)) h_last1
  · exact absurd h_odd1 (by simp [Nat.odd_iff])
  · rcases P2 with _ | ⟨d, _ | ⟨e, _ | ⟨f, rest2⟩⟩⟩
    · exact absurd rfl h_ne2
    · simp at h_head; subst h_head
      exact absurd (h_perf_U.2.1 _ (alternatingPath_first_edge h_alt1) a (Sym2.mem_mk_left a b)) h_last2
    · exact absurd h_odd2 (by simp [Nat.odd_iff])
    · simp at h_head; subst h_head
      have hbe := alternating_path_unique_first_step h_perf_U h_alt1 h_alt2 h_nodup1 h_nodup2
      subst hbe
      have h_bc : s(b, c) ∈ M_V := by
        cases h_alt1 with | step _ _ _ _ _ _ hrest => cases hrest with | step _ _ _ _ _ he _ => exact he
      have h_bf : s(b, f) ∈ M_V := by
        cases h_alt2 with | step _ _ _ _ _ _ hrest => cases hrest with | step _ _ _ _ _ he _ => exact he
      have hb_V : b ∈ V_set := h_perf_V.2.1 _ h_bc b (Sym2.mem_mk_left b c)
      have h_eq_edge := IsPerfectMatchingOn_unique_edge h_perf_V hb_V h_bc (Sym2.mem_mk_left b c) h_bf (Sym2.mem_mk_left b f)
      have hcf : c = f := by
        rcases Sym2.eq_iff.mp h_eq_edge with ⟨_, hcf⟩ | ⟨_, hcb⟩
        · exact hcf
        · exfalso
          exact (List.nodup_cons.mp (List.nodup_cons.mp h_nodup1).2).1 (by rw [hcb]; exact .head _)
      subst hcf
      have sub_alt1 : AlternatingPath M_U M_V (c :: rest1) := by
        cases h_alt1 with | step _ _ _ _ _ _ hr => cases hr with | step _ _ _ _ _ _ hr => exact hr
      have sub_alt2 : AlternatingPath M_U M_V (c :: rest2) := by
        cases h_alt2 with | step _ _ _ _ _ _ hr => cases hr with | step _ _ _ _ _ _ hr => exact hr
      have sub_nd1 := (List.nodup_cons.mp (List.nodup_cons.mp h_nodup1).2).2
      have sub_nd2 := (List.nodup_cons.mp (List.nodup_cons.mp h_nodup2).2).2
      have sub_len : (c :: rest1).length < n := by simp only [List.length_cons] at hn ⊢; omega
      have h_last1' : (c :: rest1).getLast (List.cons_ne_nil _ _) ∉ U := by
        have : (a :: b :: c :: rest1).getLast h_ne1 = (c :: rest1).getLast (List.cons_ne_nil _ _) := by
          simp [List.getLast_cons]
        rwa [← this]
      have h_last2' : (c :: rest2).getLast (List.cons_ne_nil _ _) ∉ U := by
        have : (a :: b :: c :: rest2).getLast h_ne2 = (c :: rest2).getLast (List.cons_ne_nil _ _) := by
          simp [List.getLast_cons]
        rwa [← this]
      have sub_odd1 : Odd (c :: rest1).length := by
        simp only [List.length_cons, Nat.odd_iff] at h_odd1 ⊢; omega
      have sub_odd2 : Odd (c :: rest2).length := by
        simp only [List.length_cons, Nat.odd_iff] at h_odd2 ⊢; omega
      have sub_eq := ih _ sub_len h_perf_U h_perf_V _ _ sub_alt1 sub_alt2 sub_nd1 sub_nd2
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) rfl h_last1' h_last2' sub_odd1 sub_odd2 rfl
      simp [sub_eq]

omit [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C] [CommRing R] [CommRing S] in
/-- Two alternating paths from the same start vertex with the same matchings
    satisfying the alternating_path_exists output conditions must be identical. -/
lemma alternating_path_det
    {U N : Finset V} {M_U M_V : Finset (Sym2 V)} {t : V}
    (h_perf_U : IsPerfectMatchingOn U M_U)
    (h_perf_V : IsPerfectMatchingOn (N.erase t) M_V)
    (ht : t ∈ U) (hU : U ⊆ N)
    (P1 P2 : { l : List V // l.Nodup })
    (h_alt1 : AlternatingPath M_U M_V P1.val)
    (h_ne1 : P1.val ≠ [])
    (h_head1 : P1.val.head h_ne1 = t)
    (h_last1 : P1.val.getLast h_ne1 ∈ N \ U)
    (h_odd1 : Odd P1.val.length)
    (h_alt2 : AlternatingPath M_U M_V P2.val)
    (h_ne2 : P2.val ≠ [])
    (h_head2 : P2.val.head h_ne2 = t)
    (h_last2 : P2.val.getLast h_ne2 ∈ N \ U)
    (h_odd2 : Odd P2.val.length) :
    P1 = P2 := by
  apply Subtype.ext
  exact alternating_path_agree_gen h_perf_U h_perf_V P1.val P2.val h_alt1 h_alt2 P1.property P2.property
    h_ne1 h_ne2 (by rw [h_head1, h_head2])
    (fun h => (Finset.mem_sdiff.mp h_last1).2 h) (fun h => (Finset.mem_sdiff.mp h_last2).2 h)
    h_odd1 h_odd2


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
  unfold evalTerm_z;
  -- By definition of `Phi_Term`, we know that `N \ U' = insert tau.t ((N \ U).erase v_star)`.
  have hN_sdiff_U' : (Finset.univ.erase s) \ (Phi_Term tau k h).U = insert tau.t ((Finset.univ.erase s) \ tau.U |>.erase (tau.P.val.getLast (h.2.2.2.2.2.2.1.2.choose))) := by
    convert N_sdiff_Phi_U_eq tau k h using 1;
  simp +decide [ hN_sdiff_U', Finset.prod_insert, Finset.prod_erase ];
  have h_prod_erase : ∏ v ∈ (Finset.univ.erase s \ tau.U), vars.z (tau.d v) = vars.z (tau.d (tau.P.val.getLast (h.2.2.2.2.2.2.1.2.choose))) * ∏ v ∈ ((Finset.univ.erase s \ tau.U).erase (tau.P.val.getLast (h.2.2.2.2.2.2.1.2.choose))), vars.z (tau.d v) := by
    rw [ ← Finset.mul_prod_erase _ _ ( show ( tau.P.val.getLast ( h.2.2.2.2.2.2.1.2.choose ) ) ∈ Finset.univ.erase s \ tau.U from ?_ ) ];
    grind +locals;
  rw [ Finset.prod_insert ];
  · rw [ h_prod_erase, mul_left_comm ];
    rw [ show ( Phi_Term tau k h ).d tau.t = tau.x s from ?_, show ( Phi_Term tau k h ).x s = tau.d ( tau.P.val.getLast ( h.2.2.2.2.2.2.1.2.choose ) ) from ?_ ];
    · refine' congr rfl ( congr rfl ( Finset.prod_congr rfl fun v hv => _ ) );
      grind +locals;
    · grind +locals;
    · exact if_pos rfl;
  · simp +decide [ h.2.2.1 ]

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

omit [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C] [CommRing R] [CommRing S] in
/-- For a perfect matching M on U, the edge product of g(u)*g(v) equals the vertex product of g. -/
lemma pm_edge_prod_eq_vertex_prod
    {S' : Type*} [CommMonoid S']
    {U : Finset V} {M : Finset (Sym2 V)} (hM : IsPerfectMatchingOn U M)
    (g : V → S') :
    ∏ e ∈ M, Sym2.lift ⟨fun u v => g u * g v, by intro u v; exact mul_comm (g u) (g v)⟩ e = ∏ v ∈ U, g v := by
  have h_cover : U = M.biUnion (fun e => e.toFinset) := by
    ext v; simp [Sym2.mem_toFinset]
    constructor
    · intro hv; obtain ⟨e, ⟨he, hve⟩, _⟩ := hM.1 v hv; exact ⟨e, he, hve⟩
    · intro ⟨e, he, hve⟩; exact hM.2.1 e he v hve
  have h_disjoint : Set.PairwiseDisjoint (↑M : Set (Sym2 V)) (fun e => e.toFinset) := by
    intro e (he : e ∈ M) f (hf : f ∈ M) hne
    show Disjoint (e.toFinset) (f.toFinset)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp [Sym2.mem_toFinset] at hv1 hv2
    have := hM.1 v (hM.2.1 e he v hv1)
    exact hne (this.unique ⟨he, hv1⟩ ⟨hf, hv2⟩)
  rw [h_cover, Finset.prod_biUnion h_disjoint]
  apply Finset.prod_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hnd : ¬ Sym2.IsDiag s(u,v) := hM.2.2 _ he
    rw [Sym2.mk_isDiag_iff] at hnd
    simp [Sym2.toFinset, Sym2.toMultiset, hnd]

/-- evalTerm_lambda factors as a product over all non-anchor vertices. -/
lemma evalTerm_lambda_eq_vertex_prod {s : V} (tau : TermData V C s) (k : ℕ)
    (h : IsValidTerm tau k) (vars : SyzygyVars V C S) :
    evalTerm_lambda tau vars = ∏ v ∈ Finset.univ.erase s, vars.lam v (tau.x v) (tau.y v) := by
  unfold evalTerm_lambda
  have hMU := mem_PM.mp h.2.2.2.1
  rw [pm_edge_prod_eq_vertex_prod hMU (fun v => vars.lam v (tau.x v) (tau.y v))]
  rw [← Finset.prod_union]
  · congr 1
    exact Finset.union_sdiff_of_subset h.1
  · exact Finset.disjoint_sdiff

lemma evalTerm_lambda_sign_flip {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (vars : SyzygyVars V C S) :
    evalTerm_lambda (Phi_Term tau k h) vars = - (evalTerm_lambda tau vars) := by
  -- By definition of `Phi_Term`, we know that `Phi_Term tau k h` is a valid term.
  have h_valid : IsValidTerm (Phi_Term tau k h) k := by
    -- Apply the lemma that states the validity of the Phi_Term.
    apply Phi_Term_valid tau k h;
  have h_eval : evalTerm_lambda (Phi_Term tau k h) vars = ∏ v ∈ (Finset.univ.erase s), vars.lam v ((Phi_Term tau k h).x v) ((Phi_Term tau k h).y v) := by
    exact evalTerm_lambda_eq_vertex_prod (Phi_Term tau k h) k h_valid vars
  have h_eval : evalTerm_lambda tau vars = ∏ v ∈ (Finset.univ.erase s), vars.lam v (tau.x v) (tau.y v) := by
    exact evalTerm_lambda_eq_vertex_prod tau k h vars
  have h_eval : ∏ v ∈ (Finset.univ.erase s), vars.lam v ((Phi_Term tau k h).x v) ((Phi_Term tau k h).y v) = ∏ v ∈ (Finset.univ.erase s), vars.lam v (if v ∈ tau.P.val.toFinset then tau.y v else tau.x v) (if v ∈ tau.P.val.toFinset then tau.x v else tau.y v) := by
    refine' Finset.prod_congr rfl fun v hv => _;
    by_cases hv' : v = s <;> simp_all +decide [ Phi_Term ];
  have h_eval : ∏ v ∈ (Finset.univ.erase s), vars.lam v (if v ∈ tau.P.val.toFinset then tau.y v else tau.x v) (if v ∈ tau.P.val.toFinset then tau.x v else tau.y v) = (-1) ^ (Finset.card (tau.P.val.toFinset)) * ∏ v ∈ (Finset.univ.erase s), vars.lam v (tau.x v) (tau.y v) := by
    have h_eval : ∏ v ∈ (Finset.univ.erase s), vars.lam v (if v ∈ tau.P.val.toFinset then tau.y v else tau.x v) (if v ∈ tau.P.val.toFinset then tau.x v else tau.y v) = ∏ v ∈ (Finset.univ.erase s), (-1) ^ (if v ∈ tau.P.val.toFinset then 1 else 0) * vars.lam v (tau.x v) (tau.y v) := by
      apply Finset.prod_congr rfl
      intro v hv
      by_cases hv_path : v ∈ tau.P.val.toFinset <;> simp [hv_path];
      exact vars.lam_antisymm v ( tau.y v ) ( tau.x v ) ▸ by ring;
    rw [ h_eval, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum ];
    simp +decide [ Finset.sum_ite ];
    rw [ show ( Finset.filter ( fun x => x ∈ ( tau.P : List V ) ) ( Finset.univ.erase s ) ) = ( tau.P : List V ).toFinset from ?_ ];
    grind +suggestions;
  have h_odd : Odd (Finset.card (tau.P.val.toFinset)) := by
    have := h.2.2.2.2.2.2.1.2.choose_spec.2.2;
    rwa [ List.toFinset_card_of_nodup tau.P.2 ];
  simp_all +decide [ Odd.neg_one_pow ]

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

omit [LinearOrder V] in
/-
Expanding W(x) on the anchor `s` partitions the summation into
the t ∉ U targets (Star Targets) and the t ∈ U targets (Path Targets).
-/
lemma expansion_partition (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (s : V) (k : ℕ) :
    (∑ x : V → C, f_subgraph_star G ι vars s k x * ι (W G Finset.univ x)) =
    path_target_expansion G ι vars s k + star_target_expansion G ι vars s k := by
  unfold f_subgraph_star path_target_expansion star_target_expansion;
  simp +decide only [W_expand, map_sum, map_mul, Finset.mul_sum _ _ _];
  simp +decide only [mul_assoc, Finset.sum_mul];
  simp +decide only [W_expand, map_sum, map_mul, ← Finset.sum_add_distrib];
  refine' Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun U hU => _;
  rw [ ← Finset.sum_union ];
  · rw [ Finset.union_sdiff_of_subset ( Finset.mem_powerset.mp ( Finset.mem_filter.mp hU |>.1 ) ) ];
    rw [ ← Finset.mul_sum _ _ _, ← Finset.mul_sum _ _ _, W_expand ];
    simp +decide only [map_sum, map_mul, Finset.mul_sum _ _ _];
    congr! 1;
  · exact Finset.disjoint_sdiff

omit [LinearOrder V] in
/-- Generalized single column vanishing: allows an extra factor K(x) independent of x(s) and x(u). -/
lemma single_column_vanishes_with_factor
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (U : Finset V)
    (u : V) (hu : u ∈ U) (hU : U ⊆ Finset.univ.erase s)
    (K : (V → C) → S)
    (hK_s : ∀ x c, K (Function.update x s c) = K x)
    (hK_u : ∀ x c, K (Function.update x u c) = K x) :
    ∑ x : V → C,
      subsetTestFn G ι vars s U x *
        (ι (G.w s u (x s) (x u)) * ι (W G ((Finset.univ.erase s).erase u) x)) * K x = 0 := by
  -- Factor out R_u from the product
  have hR : ∀ x : V → C, subsetTestFn G ι vars s U x = (extendedR G ι vars s u x) * (∏ v ∈ U.erase u, extendedR G ι vars s v x) * vars.z (x s) := by
    intro x
    simp [subsetTestFn]
    rw [← Finset.mul_prod_erase _ _ hu, mul_comm]
  set g : C → C → S := fun c i =>
    vars.z c *
      (∑ d : C, vars.z d *
        (∑ y ∈ (Finset.univ.filter (· ≠ i)), vars.lam u i y * ι (G.w s u d y))) *
      ι (G.w s u c i)
  set K' : (V → C) → S := fun x =>
    (∏ v ∈ U.erase u, extendedR G ι vars s v x) *
      ι (W G ((Finset.univ.erase s).erase u) x) * K x
  have hK'_s : ∀ x c, K' (Function.update x s c) = K' x := by
    intro x c
    simp [K', extendedR]
    congr! 1
    congr! 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      rw [Function.update_of_ne (by intro h; have := hU (Finset.mem_of_mem_erase hv); aesop)]
    · refine congr_arg _ (Finset.sum_congr rfl fun M hM => ?_)
      refine Finset.prod_congr rfl fun e he => evalEdge_congr _ _ _ _ ?_
      intro v hv; by_cases h : v = s <;> simp_all +decide [Function.update_apply]
      have := hM.2.1 e he s hv; aesop
    · exact hK_s x c
  have hK'_u : ∀ x c, K' (Function.update x u c) = K' x := by
    intro x c
    simp [K', extendedR]
    refine congrArg₂ _ (congrArg₂ _ (Finset.prod_congr rfl fun v hv => ?_) (congr_arg _ ?_)) (hK_u x c)
    · simp +decide [show v ≠ u from by aesop]
    · refine Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => ?_
      apply evalEdge_congr
      intro v hv; by_cases hv' : v = u <;> simp_all +decide [Function.update_apply]
      have := hM.2.1 e he u hv; aesop
  have hg : ∑ c : C, ∑ i : C, g c i = 0 := by
    convert column_full_sum_eq_zero G ι vars s u using 1
    simp +decide only [Finset.mul_sum _ _ _, mul_comm, mul_left_comm, mul_assoc, g]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have h_sum : ∑ x : V → C, g (x s) (x u) * K' x = 0 := by
    apply sum_independent_factor_vanishes s u (by
      exact fun h => by simpa [h] using hU hu) g K' hK'_s hK'_u hg
  convert h_sum using 2
  simp +decide [hR, g, K']
  ring_nf
  unfold extendedR; ring

/-
The Star Target Collapse Lemma.
Proves that the sum of all terms where the expansion target t ∉ U identically vanishes
due to the Subset Column Collapse mechanism on the R-edges.
-/
omit [LinearOrder V] in
lemma star_target_expansion_eq_zero (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (k : ℕ) :
    star_target_expansion G ι vars s k = 0 := by
  -- Apply the Subset Column Collapse mechanism on the R-edges.
  have h_zero : ∀ U : Finset V, U ⊆ Finset.univ.erase s → U.card = 2 * k → ∀ t ∈ Finset.univ.erase s \ U, ∑ x : V → C, subsetTestFn G ι vars s (Finset.univ.erase s \ U) x * (ι (G.w s t (x s) (x t)) * ι (W G ((Finset.univ.erase s).erase t) x)) * W_T G ι vars U x = 0 := by
    intro U hU hU_card t ht
    apply single_column_vanishes_with_factor G ι vars s (Finset.univ.erase s \ U) t (by
    exact ht) (by
    grind) (fun x => W_T G ι vars U x) (fun x c => by
      refine' Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => _;
      unfold extendedT;
      rcases e with ⟨ u, v ⟩ ; simp +decide [ Function.update_apply ] ;
      have := hU ( show u ∈ U from ?_ ) ; have := hU ( show v ∈ U from ?_ ) ; aesop;
      · have := Finset.mem_filter.mp hM |>.2; simp_all +decide [ IsPerfectMatchingOn ] ;
        exact this _ he _ ( Sym2.mem_iff.mpr ( Or.inr rfl ) );
      · have := hM; simp_all +decide [ PM ] ;
        have := hM.2.1 ( Quot.mk ( Sym2.Rel V ) ( u, v ) ) he u; aesop;) (fun x c => by
      exact Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => by
        unfold extendedT; simp +decide [ Function.update_apply ] ;
        rcases e with ⟨ u, v ⟩ ; simp +decide [ Sym2.lift ] ;
        split_ifs <;> simp_all +decide [ Finset.mem_erase, Finset.subset_iff ];
        · grind +suggestions;
        · have := hM.2.1 ( Quot.mk ( Sym2.Rel V ) ( t, v ) ) he; simp_all +decide [ Finset.mem_erase, Finset.subset_iff ] ;
        · grind +suggestions;);
  -- By definition of star_target_expansion, we can rewrite it as a sum over U and t.
  have h_star_target_expansion : star_target_expansion G ι vars s k = ∑ U ∈ (Finset.univ.erase s).powerset.filter (fun U => U.card = 2 * k), ∑ t ∈ Finset.univ.erase s \ U, ∑ x : V → C, subsetTestFn G ι vars s (Finset.univ.erase s \ U) x * (ι (G.w s t (x s) (x t)) * ι (W G ((Finset.univ.erase s).erase t) x)) * W_T G ι vars U x := by
    unfold star_target_expansion subsetTestFn; simp +decide [ Finset.sum_mul _ _ _ ] ;
    simp +decide only [mul_comm, Finset.mul_sum _ _ _, mul_assoc, mul_left_comm];
    exact Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_comm );
  exact h_star_target_expansion.trans ( Finset.sum_eq_zero fun U hU => Finset.sum_eq_zero fun t ht => h_zero U ( Finset.mem_powerset.mp ( Finset.mem_filter.mp hU |>.1 ) ) ( Finset.mem_filter.mp hU |>.2 ) t ht )



-- ============================================================================
-- The Main Sum Bijection
-- ============================================================================

-- ====== Step 1. Flattening the Nested Sum

/-- A composite index holding all the variables generated by the nested sums in the expansion. -/
structure RawPathData (V C : Type*) (s : V) where
  U : Finset V
  M_U : Finset (Sym2 V)
  t : V
  M_V : Finset (Sym2 V)
  x : V → C
  y : V → C
  d : V → C

/-- Predicate for a raw index belonging to the fully expanded nested sums. -/
def IsValidRawPath {V C : Type*} [DecidableEq V] [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    {s : V} (data : RawPathData V C s) (k : ℕ) : Prop :=
  -- Geometric Constraints
  data.U ⊆ Finset.univ.erase s ∧
  data.U.card = 2 * k ∧
  data.M_U ∈ PM data.U ∧
  data.t ∈ data.U ∧
  data.M_V ∈ PM ((Finset.univ.erase s).erase data.t) ∧
  -- Color Constraints (Generated when distributing the extended products)
  (∀ u ∈ data.U, data.y u ≠ data.x u) ∧
  (∀ v ∈ (Finset.univ.erase s) \ data.U, data.y v ≠ data.x v) ∧
  (data.y s = data.x s) ∧
  (data.d s = data.x s) ∧
  (∀ u ∈ data.U, data.d u = data.x s)

-- Because RawPathData is composed entirely of Fintypes, we can declare it a Fintype.
noncomputable instance {V C : Type*} [DecidableEq V] [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    {s : V} : Fintype (RawPathData V C s) :=
  Fintype.ofEquiv
    (Finset V × Finset (Sym2 V) × V × Finset (Sym2 V) × (V → C) × (V → C) × (V → C))
    { toFun := fun ⟨U, M_U, t, M_V, x, y, d⟩ => { U := U, M_U := M_U, t := t, M_V := M_V, x := x, y := y, d := d }
      invFun := fun d => ⟨d.U, d.M_U, d.t, d.M_V, d.x, d.y, d.d⟩
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

/-- The Finset of all valid raw indices. -/
noncomputable def RawPathIndices {V C : Type*}
    [DecidableEq V] [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    (s : V) (k : ℕ) : Finset (RawPathData V C s) :=
  (Finset.univ : Finset (RawPathData V C s)).filter (fun data => IsValidRawPath data k)

/-- The algebraic evaluation of a single RawPathData term. -/
noncomputable def raw_path_eval {V C R S : Type*} [CommRing R] [CommRing S]
    [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C]
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) (s : V)
    (data : RawPathData V C s) : S :=
  let N := Finset.univ.erase s
  (vars.z (data.x s) * ∏ v ∈ N \ data.U, vars.z (data.d v)) *
  ((∏ e ∈ data.M_U, Sym2.lift ⟨fun u v => vars.lam u (data.x u) (data.y u) * vars.lam v (data.x v) (data.y v),
      by intro u v; simp; ring⟩ e) *
   (∏ v ∈ N \ data.U, vars.lam v (data.x v) (data.y v))) *
  (ι (G.w s data.t (data.x s) (data.x data.t)) *
   (∏ e ∈ data.M_U, Sym2.lift ⟨fun u v => ι (G.w u v (data.y u) (data.y v)),
      by intro u v; simp; rw [G.symm]⟩ e) *
   (∏ v ∈ N \ data.U, ι (G.w s v (data.d v) (data.y v))) *
   (∏ e ∈ data.M_V, ι (evalEdge G data.x e)))

-- ============================================================================
-- The T-Edge Bijections and Topological Mappings
-- ============================================================================

/-- Safely extracts the unique matching edge for a given vertex. -/
noncomputable def get_pm_edge {U : Finset V} {M_U : Finset (Sym2 V)}
    (hPM : IsPerfectMatchingOn U M_U) (v : V) (hv : v ∈ U) : {e // e ∈ M_U} :=
  ⟨(hPM.1 v hv).choose, (hPM.1 v hv).choose_spec.1.1⟩

/-- FORWARD MAP: Converts oriented edge-pair choices into a global vertex coloring y_U. -/
noncomputable def edge_choices_to_y (x : V → C) {U : Finset V} {M_U : Finset (Sym2 V)}
    (hPM : IsPerfectMatchingOn U M_U) (F : (e : Sym2 V) → e ∈ M_U → C × C) : V → C :=
  fun v =>
    if hv : v ∈ U then
      let e := get_pm_edge hPM v hv
      -- Use Quot.out to deterministically grab the underlying ordered tuple (u,v)
      let rep := Quot.out e.val
      if v = rep.1 then (F e.val e.property).1 else (F e.val e.property).2
    else
      x v

/-- BACKWARD MAP: Converts a global vertex coloring back into oriented edge-pair choices. -/
noncomputable def y_to_edge_choices (y : V → C) {M_U : Finset (Sym2 V)} :
    (e : Sym2 V) → e ∈ M_U → C × C :=
  fun e _he =>
    let rep := Quot.out e
    (y rep.1, y rep.2)

/-
Proves the Forward Map guarantees y_U falls into the filtered target domain.
-/
lemma edge_choices_to_y_valid (x : V → C) {U : Finset V} {M_U : Finset (Sym2 V)}
    (hPM : IsPerfectMatchingOn U M_U) (F : (e : Sym2 V) → e ∈ M_U → C × C)
    (hF : ∀ (e : Sym2 V) (he : e ∈ M_U),
      let rep := Quot.out e;
      (F e he).1 ≠ x rep.1 ∧ (F e he).2 ≠ x rep.2) :
    (∀ u ∈ U, edge_choices_to_y x hPM F u ≠ x u) ∧
    (∀ v ∉ U, edge_choices_to_y x hPM F v = x v) := by
  refine' ⟨ fun u hu => _, fun v hv => _ ⟩;
  · -- Let $e$ be the unique edge in $M_U$ containing $u$.
    obtain ⟨e, he⟩ : ∃ e ∈ M_U, u ∈ e := by
      exact hPM.1 u hu |> ExistsUnique.exists;
    have h_unique : get_pm_edge hPM u hu = ⟨e, he.1⟩ := by
      have := hPM.1 u hu;
      exact Subtype.ext ( this.unique ( hPM.1 u hu |> Exists.choose_spec |> And.left ) ⟨ he.1, he.2 ⟩ );
    have h_rep : u = (Quot.out e).1 ∨ u = (Quot.out e).2 := by
      have h_rep : e = Sym2.mk (Quot.out e) := by
        exact Eq.symm ( Quot.out_eq e );
      grind;
    unfold edge_choices_to_y; simp +decide [ h_unique, h_rep ] ;
    grind;
  · unfold edge_choices_to_y; aesop;

/-
Proves the Backward Map respects the bounds required by the edge choices.
-/
lemma y_to_edge_choices_valid (x : V → C) {U : Finset V} {M_U : Finset (Sym2 V)}
    (hPM : IsPerfectMatchingOn U M_U) (y : V → C)
    (hy : (∀ u ∈ U, y u ≠ x u) ∧ ∀ v ∉ U, y v = x v) :
    ∀ (e : Sym2 V) (he : e ∈ M_U),
      let rep := Quot.out e;
      (y_to_edge_choices y e he).1 ≠ x rep.1 ∧ (y_to_edge_choices y e he).2 ≠ x rep.2 := by
  intros e he
  set rep := Quot.out e with hrep;
  have h_rep1 : rep.1 ∈ e := by
    have := Quot.out_eq e;
    grind +locals
  have h_rep2 : rep.2 ∈ e := by
    have h_rep2 : e = Sym2.mk (rep.1, rep.2) := by
      exact Eq.symm ( Quot.out_eq e );
    exact h_rep2.symm ▸ Sym2.mem_iff.mpr ( Or.inr rfl );
  exact ⟨ hy.1 _ ( hPM.2.1 _ he _ h_rep1 ), hy.1 _ ( hPM.2.1 _ he _ h_rep2 ) ⟩

/-
Proves evaluating the algebraic term on the F(e) edges exactly matches evaluating it via the vertex mapping.
-/
lemma edge_eval_eq_vertex_eval (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (x : V → C) {U : Finset V} {M_U : Finset (Sym2 V)}
    (hPM : IsPerfectMatchingOn U M_U) (F : (e : Sym2 V) → e ∈ M_U → C × C) :
    (∏ e ∈ M_U.attach,
      let rep := Quot.out e.val;
      vars.lam rep.1 (x rep.1) (F e.val e.property).1 * vars.lam rep.2 (x rep.2) (F e.val e.property).2 * ι (G.w rep.1 rep.2 (F e.val e.property).1 (F e.val e.property).2)) =
    (∏ e ∈ M_U, Sym2.lift ⟨fun u v =>
        vars.lam u (x u) (edge_choices_to_y x hPM F u) * vars.lam v (x v) (edge_choices_to_y x hPM F v) * ι (G.w u v (edge_choices_to_y x hPM F u) (edge_choices_to_y x hPM F v)),
      by intro u v; simp only []; rw [G.symm]; ring⟩ e) := by
  apply Finset.prod_bij (fun e _ => e.val) _ _ _ _ <;> simp +decide [ Finset.mem_attach, edge_choices_to_y ];
  intro e he
  have h_rep : (Quot.out e).1 ∈ U ∧ (Quot.out e).2 ∈ U := by
    have := hPM.2.1 e he;
    grind +suggestions;
  have h_rep : get_pm_edge hPM (Quot.out e).1 h_rep.1 = ⟨e, he⟩ ∧ get_pm_edge hPM (Quot.out e).2 h_rep.2 = ⟨e, he⟩ := by
    have := hPM.1 ( Quot.out e |>.1 ) h_rep.1; have := hPM.1 ( Quot.out e |>.2 ) h_rep.2; simp_all +decide [ get_pm_edge ] ;
    grind +suggestions;
  rcases e with ⟨ u, v ⟩ ; simp +decide [ h_rep ] ;
  grind +suggestions

/-
Proves the Left Inverse: Converting an edge choice into a coloring and back yields the exact same edge choice.
-/
lemma edge_choices_left_inv (x : V → C) {U : Finset V} {M_U : Finset (Sym2 V)}
    (hPM : IsPerfectMatchingOn U M_U) (F : (e : Sym2 V) → e ∈ M_U → C × C) :
    (fun e he => y_to_edge_choices (edge_choices_to_y x hPM F) e he) = F := by
  funext e he;
  -- By definition of `edge_choices_to_y`, we know that `edge_choices_to_y x hPM F` assigns colors based on the edge choices.
  have h_edge_choices : ∀ v ∈ e, edge_choices_to_y x hPM F v = if v = (Quot.out e).1 then (F e he).1 else (F e he).2 := by
    intro v hv
    have h_v_in_U : v ∈ U := by
      exact hPM.2.1 e he v hv;
    have h_get_pm_edge : get_pm_edge hPM v h_v_in_U = ⟨e, he⟩ := by
      have := hPM.1 v h_v_in_U;
      exact Subtype.ext ( this.unique ⟨ this.choose_spec.1.1, this.choose_spec.1.2 ⟩ ⟨ he, hv ⟩ );
    unfold edge_choices_to_y; aesop;
  unfold y_to_edge_choices;
  grind +suggestions

/-
Proves the Right Inverse: Converting a valid coloring into edge choices and back yields the exact same coloring.
-/
lemma edge_choices_right_inv (x : V → C) {U : Finset V} {M_U : Finset (Sym2 V)}
    (hPM : IsPerfectMatchingOn U M_U) (y : V → C)
    (hy : (∀ u ∈ U, y u ≠ x u) ∧ ∀ v ∉ U, y v = x v) :
    edge_choices_to_y x hPM (y_to_edge_choices y) = y := by
  funext v;
  unfold edge_choices_to_y y_to_edge_choices;
  split_ifs with hv;
  · have := Quot.out_eq ( get_pm_edge hPM v hv ).val;
    grind +locals;
  · rw [ hy.2 v hv ]

lemma extendedT_prod_eq_filtered_sum (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (x : V → C) (U : Finset V) (M_U : Finset (Sym2 V)) (hPM : IsPerfectMatchingOn U M_U) :
    (∏ e ∈ M_U, extendedT G ι vars x e) =
    ∑ y_U ∈ (Finset.univ : Finset (V → C)).filter (fun y => (∀ u ∈ U, y u ≠ x u) ∧ ∀ v ∉ U, y v = x v),
      ∏ e ∈ M_U, Sym2.lift ⟨fun u v =>
        vars.lam u (x u) (y_U u) * vars.lam v (x v) (y_U v) * ι (G.w u v (y_U u) (y_U v)),
        by intro u v; simp only []; rw [G.symm]; ring⟩ e := by
  have h_extend : ∏ e ∈ M_U, extendedT G ι vars x e = ∑ f ∈ Finset.pi M_U (fun e => Finset.univ.filter (fun p : C × C => p.1 ≠ x (Quot.out e).1 ∧ p.2 ≠ x (Quot.out e).2)), ∏ e ∈ M_U.attach, (let rep := Quot.out e.val; vars.lam rep.1 (x rep.1) (f e e.property).1 * vars.lam rep.2 (x rep.2) (f e e.property).2 * ι (G.w rep.1 rep.2 (f e e.property).1 (f e e.property).2)) := by
    rw [ Finset.prod_congr rfl ];
    rotate_right;
    use fun e => ∑ p ∈ Finset.univ.filter (fun p : C × C => p.1 ≠ x (Quot.out e).1 ∧ p.2 ≠ x (Quot.out e).2), vars.lam (Quot.out e).1 (x (Quot.out e).1) p.1 * vars.lam (Quot.out e).2 (x (Quot.out e).2) p.2 * ι (G.w (Quot.out e).1 (Quot.out e).2 p.1 p.2);
    · rw [ Finset.prod_sum ];
    · intro e he
      simp [extendedT, Sym2.lift];
      rw [ ← Quot.out_eq e ];
      simp +decide [ Finset.sum_filter, Finset.sum_product ];
      simp +decide [ Finset.sum_ite, Function.uncurry ];
      rw [ ← Finset.sum_product' ];
      rcongr ⟨ a, b ⟩ ; aesop;
  rw [ h_extend, ← Finset.sum_subset ( show Finset.image ( fun f : ( e : Sym2 V ) → e ∈ M_U → C × C => edge_choices_to_y x hPM f ) ( Finset.pi M_U fun e => Finset.univ.filter ( fun p : C × C => p.1 ≠ x ( Quot.out e ).1 ∧ p.2 ≠ x ( Quot.out e ).2 ) ) ⊆ ( Finset.univ.filter fun y_U : V → C => ( ∀ u ∈ U, y_U u ≠ x u ) ∧ ∀ v ∉ U, y_U v = x v ) from ?_ ) ];
  · rw [ Finset.sum_image ];
    · refine' Finset.sum_congr rfl fun f hf => _;
      convert edge_eval_eq_vertex_eval G ι vars x hPM f using 1;
    · intro f hf g hg hfg;
      exact funext fun e => funext fun he => by have := edge_choices_left_inv x hPM f; have := edge_choices_left_inv x hPM g; aesop;
  · intro y hy hxy;
    contrapose! hxy;
    simp +zetaDelta at *;
    exact ⟨ y_to_edge_choices y, y_to_edge_choices_valid x hPM y hy, edge_choices_right_inv x hPM y hy ⟩;
  · simp +decide [ Finset.subset_iff ];
    exact fun f hf => edge_choices_to_y_valid x hPM f fun e he => hf e he

-- ========= extendedR flatenning

lemma extendedR_prod_eq_filtered_sum (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (s : V) (x : V → C) (U : Finset V) :
    (∏ v ∈ (Finset.univ.erase s) \ U, extendedR G ι vars s v x) =
    ∑ y_N ∈ (Finset.univ : Finset (V → C)).filter (fun y => (∀ v ∈ (Finset.univ.erase s) \ U, y v ≠ x v) ∧ ∀ v ∉ (Finset.univ.erase s) \ U, y v = x v),
      ∑ d ∈ (Finset.univ : Finset (V → C)).filter (fun d => d s = x s ∧ ∀ u ∈ U, d u = x s),
        ∏ v ∈ (Finset.univ.erase s) \ U, vars.z (d v) * vars.lam v (x v) (y_N v) * ι (G.w s v (d v) (y_N v)) := by
  rw [ Finset.prod_congr rfl ];
  rotate_right;
  use fun v => ∑ y ∈ Finset.univ.filter ( · ≠ x v ), ∑ d : C, vars.z d * vars.lam v ( x v ) y * ι ( G.w s v d y );
  · rw [ Finset.prod_sum ];
    refine' Finset.sum_bij _ _ _ _ _;
    use fun a ha v => if hv : v ∈ Finset.univ.erase s \ U then a v hv else x v;
    · grind +revert;
    · simp +contextual [ funext_iff ];
      grind;
    · intro b hb;
      refine' ⟨ fun v hv => b v, _, _ ⟩ <;> simp_all +decide [ funext_iff ];
    · intro a ha;
      rw [ Finset.prod_sum ];
      refine' Finset.sum_bij _ _ _ _ _;
      use fun a ha v => if hv : v ∈ Finset.univ.erase s \ U then a ⟨ v, hv ⟩ ( Finset.mem_attach _ _ ) else x s;
      · grind;
      · intro a₁ ha₁ a₂ ha₂ h; ext ⟨ v, hv ⟩ ; replace h := congr_fun h v; aesop;
      · intro b hb;
        refine' ⟨ fun v _ => b v, _, _ ⟩ <;> simp_all +decide [ funext_iff ];
        grind;
      · intro a_1 ha_1;
        refine' Finset.prod_bij ( fun v hv => v.val ) _ _ _ _ <;> simp +decide;
  · intro v hv; unfold extendedR; simp +decide [ mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _ ] ;
    exact Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring )

/-
Reorders the nested summation components into a strictly left-to-right topological order.
-/
omit [LinearOrder V] in
lemma path_target_sum_comm_helper (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) (s : V)
    (x : V → C) (U : Finset V) :
    (((∑ M_U ∈ PM U, ∏ e ∈ M_U, extendedT G ι vars x e) *
      (∏ v ∈ (Finset.univ.erase s) \ U, extendedR G ι vars s v x)) *
      (∑ t ∈ U, ι (G.w s t (x s) (x t)) * ∑ M_V ∈ PM ((Finset.univ.erase s).erase t), ∏ e ∈ M_V, ι (evalEdge G x e))) =
    (∑ M_U ∈ PM U, ∑ t ∈ U, ∑ M_V ∈ PM ((Finset.univ.erase s).erase t),
      (((∏ e ∈ M_U, extendedT G ι vars x e) *
        (∏ v ∈ (Finset.univ.erase s) \ U, extendedR G ι vars s v x)) *
        ι (G.w s t (x s) (x t))) *
      (∏ e ∈ M_V, ι (evalEdge G x e))) := by
  simp +decide only [sum_mul, Finset.mul_sum _ _ _, mul_assoc];
  exact Eq.symm ( Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_comm ) )

/-
When the product depends on `d v` only for `v ∈ S`, and the filter constrains `d`
at positions disjoint from `S`, the filtered sum factors as a product of local sums.
Specifically, if S is disjoint from `{s} ∪ U` and `{s} ∪ U ∪ S = univ`, then
`∑_{d ∈ filter} ∏_{v ∈ S} f v (d v) = ∏_{v ∈ S} ∑_c f v c`.
-/
omit [LinearOrder V] in
lemma d_filter_prod_factor (NmU : Finset V) (s : V) (U : Finset V) (c_s : C)
    (hNmU_disj : ∀ v ∈ NmU, v ≠ s ∧ v ∉ U)
    (hcover : ∀ v : V, v ∈ NmU ∨ v = s ∨ v ∈ U)
    (f : V → C → S) :
    ∑ d ∈ (Finset.univ : Finset (V → C)).filter (fun d => d s = c_s ∧ ∀ u ∈ U, d u = c_s),
      ∏ v ∈ NmU, f v (d v) =
    ∏ v ∈ NmU, ∑ c : C, f v c := by
  -- By definition of $d$, we can rewrite the sum as a product of sums.
  have h_sum_prod : ∑ d : V → C, (∏ v ∈ NmU, f v (d v)) * (if d s = c_s ∧ ∀ u ∈ U, d u = c_s then 1 else 0) = ∏ v ∈ NmU, ∑ c, f v c := by
    simp +decide only [mul_boole, prod_sum];
    rw [ ← Finset.sum_filter ];
    refine' Finset.sum_bij ( fun d hd => fun v hv => d v ) _ _ _ _ <;> simp +decide;
    · intro a₁ ha₁ ha₂ a₂ ha₃ ha₄ h; ext v; by_cases hv : v = s <;> by_cases hv' : v ∈ U <;> simp_all +decide ;
      exact congr_fun ( congr_fun h v ) ( by specialize hcover v; aesop );
    · intro b;
      refine' ⟨ fun v => if hv : v ∈ NmU then b v hv else if hv' : v = s then c_s else if hv'' : v ∈ U then c_s else Classical.choose ( show ∃ c, True from ⟨ c_s, trivial ⟩ ), _, _ ⟩ <;> simp +decide [ funext_iff ];
      · grind;
      · grind;
  simp_all +decide [ Finset.sum_ite ]

/-
Factoring a sum over globally-filtered functions into a product of per-vertex sums.
When the product ∏_{v ∈ A} f(v, y(v)) depends on y only through individual vertices,
and the filter constrains y at every vertex independently, the sum factors.
-/
omit [LinearOrder V] in
lemma sum_filter_eq_prod_sum_vertex (s : V) (x : V → C) (f : V → C → S) :
    ∑ y ∈ (Finset.univ : Finset (V → C)).filter
        (fun y => (∀ v ∈ Finset.univ.erase s, y v ≠ x v) ∧ y s = x s),
      ∏ v ∈ Finset.univ.erase s, f v (y v) =
    ∏ v ∈ Finset.univ.erase s, ∑ c ∈ Finset.univ.filter (· ≠ x v), f v c := by
  rw [ Finset.prod_sum ];
  refine' Finset.sum_bij ( fun y hy => fun v hv => y v ) _ _ _ _ <;> simp_all +decide;
  · simp +contextual [ funext_iff ];
    exact fun a₁ ha₁ ha₂ a₂ ha₃ ha₄ ha₅ v => if hv : v = s then hv.symm ▸ ha₂.trans ha₄.symm else ha₅ v hv;
  · intro b hb;
    refine' ⟨ fun v => if h : v = s then x s else b v ( by simpa using h ), _, _ ⟩ <;> simp +decide [ hb ];
    · aesop;
    · grind

-- Isolates the `sum_bij` required to glue the disjoint y_U and y_N functions into a global y
lemma split_y_sum_over_partition (s : V) (x : V → C) (U : Finset V)
    (F : (V → C) → S) (H : (V → C) → S)
    (hF : ∀ y1 y2, (∀ u ∈ U, y1 u = y2 u) → F y1 = F y2)
    (hH : ∀ y1 y2, (∀ v ∈ (Finset.univ.erase s) \ U, y1 v = y2 v) → H y1 = H y2)
    (hs : s ∉ U) :
    (∑ y ∈ (Finset.univ : Finset (V → C)).filter (fun y => (∀ u ∈ U, y u ≠ x u) ∧ (∀ v ∈ (Finset.univ.erase s) \ U, y v ≠ x v) ∧ y s = x s), F y * H y) =
    (∑ y_U ∈ (Finset.univ : Finset (V → C)).filter (fun y => (∀ u ∈ U, y u ≠ x u) ∧ ∀ v ∉ U, y v = x v), F y_U) *
    (∑ y_N ∈ (Finset.univ : Finset (V → C)).filter (fun y => (∀ v ∈ (Finset.univ.erase s) \ U, y v ≠ x v) ∧ ∀ v ∉ (Finset.univ.erase s) \ U, y v = x v), H y_N) := by
  symm
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_nbij (fun p => fun v => if v ∈ U then p.1 v else p.2 v)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨⟨hU_neq, hU_eq⟩, ⟨hN_neq, hN_eq⟩⟩ := hp
    refine ⟨fun u hu => ?_, fun v hv => ?_, ?_⟩
    · simp [hu]; exact hU_neq u hu
    · simp [(Finset.mem_sdiff.mp hv).2]; exact hN_neq v hv
    · simp [hs]; exact hN_eq s (by simp [Finset.mem_sdiff, Finset.mem_erase])
  · intro ⟨a₁, b₁⟩ ha₁ ⟨a₂, b₂⟩ ha₂ h_eq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have h_ptwise : ∀ v, (if v ∈ U then a₁ v else b₁ v) = (if v ∈ U then a₂ v else b₂ v) :=
      fun v => congr_fun h_eq v
    ext v
    · by_cases hv : v ∈ U
      · specialize h_ptwise v; simp [hv] at h_ptwise; exact h_ptwise
      · exact (ha₁.1.2 v hv).trans (ha₂.1.2 v hv).symm
    · by_cases hv : v ∈ (Finset.univ.erase s) \ U
      · specialize h_ptwise v; simp [(Finset.mem_sdiff.mp hv).2] at h_ptwise; exact h_ptwise
      · exact (ha₁.2.2 v hv).trans (ha₂.2.2 v hv).symm
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hU_neq, hN_neq, hs_eq⟩ := hy
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
               Finset.mem_univ, true_and, Prod.exists]
    refine ⟨fun v => if v ∈ U then y v else x v,
            fun v => if v ∈ (Finset.univ.erase s) \ U then y v else x v, ?_, ?_⟩
    · constructor
      · exact ⟨fun u hu => by simp [hu]; exact hU_neq u hu, fun v hv => by simp [hv]⟩
      · exact ⟨fun v hv => by simp [hv]; exact hN_neq v hv, fun v hv => by simp [hv]⟩
    · ext v
      by_cases hv : v ∈ U
      · simp [hv]
      · simp [hv]
        intro h; subst h; exact hs_eq.symm
  · intro ⟨y_U, y_N⟩ hp
    congr 1
    · apply hF; intro u hu; simp [hu]
    · apply hH; intro v hv
      simp [(Finset.mem_sdiff.mp hv).2]

lemma y_d_sum_eq_prods (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (s : V) (x : V → C) (U : Finset V) (M_U : Finset (Sym2 V))
    (hPM : IsPerfectMatchingOn U M_U) (hs : s ∉ U) :
    (∑ y ∈ (Finset.univ : Finset (V → C)).filter
        (fun y => (∀ u ∈ U, y u ≠ x u) ∧ (∀ v ∈ (Finset.univ.erase s) \ U, y v ≠ x v) ∧ y s = x s),
      ∑ d ∈ (Finset.univ : Finset (V → C)).filter (fun d => d s = x s ∧ ∀ u ∈ U, d u = x s),
        (∏ e ∈ M_U, Sym2.lift ⟨fun u v => vars.lam u (x u) (y u) * vars.lam v (x v) (y v) * ι (G.w u v (y u) (y v)), by intro u v; simp only []; rw [G.symm]; ring⟩ e) *
        (∏ v ∈ (Finset.univ.erase s) \ U, vars.z (d v) * vars.lam v (x v) (y v) * ι (G.w s v (d v) (y v)))) =
    (∏ e ∈ M_U, extendedT G ι vars x e) *
    (∏ v ∈ (Finset.univ.erase s) \ U, extendedR G ι vars s v x) := by

  -- 1. The T-edge product does not depend on d, so pull it out of the d sum
  simp_rw [← Finset.mul_sum]

  -- 2. Define the isolated T and R evaluation functions for the partition stitcher
  -- (Provide explicit (y : V → C) signatures so Lean knows it's a function)
  let F := fun (y : V → C) => ∏ e ∈ M_U, Sym2.lift ⟨fun u v => vars.lam u (x u) (y u) * vars.lam v (x v) (y v) * ι (G.w u v (y u) (y v)), by intro u v; simp only []; rw [G.symm]; ring⟩ e

  let H := fun (y : V → C) => ∑ d ∈ (Finset.univ : Finset (V → C)).filter (fun d => d s = x s ∧ ∀ u ∈ U, d u = x s),
                      ∏ v ∈ (Finset.univ.erase s) \ U, vars.z (d v) * vars.lam v (x v) (y v) * ι (G.w s v (d v) (y v))

  -- 3. Apply the Set-Theoretic Partition Stitcher to cleanly factor the y summation
  have h_stitch := split_y_sum_over_partition s x U F H
    (by
      -- Prove F only queries values inside U
      intro y1 y2 hy
      apply Finset.prod_congr rfl
      intro e he
      revert he
      refine Sym2.inductionOn e (fun u v => ?_)
      intro he
      have hu : u ∈ U := hPM.2.1 _ he _ (Sym2.mem_mk_left u v)
      have hv : v ∈ U := hPM.2.1 _ he _ (Sym2.mem_mk_right u v)
      simp [hy u hu, hy v hv]
    )
    (by
      -- Prove H only queries values inside N \ U
      intro y1 y2 hy
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.prod_congr rfl
      intro v hv
      simp [hy v hv]
    )
    hs

  -- 4. Rewrite the LHS using the stitcher
  rw [h_stitch]

  -- 4.5. Unfold the local `let` bindings so `rw` can see the underlying products!
  dsimp only [F, H]

  -- 5. The two resulting sums are EXACTLY the RHS of our T and R helpers.
  -- We just rewrite them backwards to collapse into the final extended products!
  rw [← extendedT_prod_eq_filtered_sum G ι vars x U M_U hPM]
  rw [← extendedR_prod_eq_filtered_sum G ι vars s x U]

/-
Flattens the local choice functions out of the deepest core product and stitches them
into global domain functions mapping to raw_path_eval.
Requires M_U to be a perfect matching on U so that the T-edge product distribution
is correct (each vertex in U appears in exactly one edge).
-/
lemma path_target_inner_flatten_and_stitch_sum (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) (s : V)
    (x : V → C) (U : Finset V) (M_U : Finset (Sym2 V)) (t : V) (M_V : Finset (Sym2 V))
    (hPM : IsPerfectMatchingOn U M_U) (hs : s ∉ U) :
    vars.z (x s) * ((((∏ e ∈ M_U, extendedT G ι vars x e) *
        (∏ v ∈ (Finset.univ.erase s) \ U, extendedR G ι vars s v x)) *
        ι (G.w s t (x s) (x t))) *
      (∏ e ∈ M_V, ι (evalEdge G x e))) =
    (∑ y ∈ (Finset.univ : Finset (V → C)).filter (fun y => (∀ u ∈ U, y u ≠ x u) ∧ (∀ v ∈ (Finset.univ.erase s) \ U, y v ≠ x v) ∧ y s = x s),
      ∑ d ∈ (Finset.univ : Finset (V → C)).filter (fun d => d s = x s ∧ ∀ u ∈ U, d u = x s),
        raw_path_eval G ι vars s ⟨U, M_U, t, M_V, x, y, d⟩) := by
  -- We need to show that the left-hand side can be rewritten by factoring out terms.
  simp only [raw_path_eval];
  have := y_d_sum_eq_prods G ι vars s x U M_U hPM hs;
  convert congr_arg ( fun z => z * ( vars.z ( x s ) * ι ( G.w s t ( x s ) ( x t ) ) * ∏ e ∈ M_V, ι ( evalEdge G x e ) ) ) this.symm using 1;
  · ring;
  · simp +decide only [mul_assoc, Finset.sum_mul _ _ _];
    refine' Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z hz => _;
    simp +decide [ Finset.prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm, Finset.prod_ite ];
    simp +decide only [← mul_assoc, ← Finset.prod_mul_distrib];
    congr! 2;
    rename_i e he;
    rcases e with ⟨ u, v ⟩ ; simp +decide [ mul_assoc ] ;

/-
Maps the expanded 7-deep nested sums directly to the RawPathIndices Finset.
-/
lemma nested_sum_eq_raw_path_indices (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) (s : V) (k : ℕ)
    (F : (V → C) → Finset V → Finset (Sym2 V) → V → Finset (Sym2 V) → (V → C) → (V → C) → S) :
    (∑ x : V → C,
      ∑ U ∈ (Finset.univ.erase s).powerset.filter (fun U => U.card = 2 * k),
        ∑ M_U ∈ PM U,
          ∑ t ∈ U,
            ∑ M_V ∈ PM ((Finset.univ.erase s).erase t),
              ∑ y ∈ (Finset.univ : Finset (V → C)).filter (fun y => (∀ u ∈ U, y u ≠ x u) ∧ (∀ v ∈ (Finset.univ.erase s) \ U, y v ≠ x v) ∧ y s = x s),
                ∑ d ∈ (Finset.univ : Finset (V → C)).filter (fun d => d s = x s ∧ ∀ u ∈ U, d u = x s),
                  F x U M_U t M_V y d) =
    ∑ data ∈ RawPathIndices s k, F data.x data.U data.M_U data.t data.M_V data.y data.d := by
  simp +decide only [RawPathIndices, Finset.sum_sigma'];
  apply Finset.sum_bij (fun x _ => ⟨x.snd.fst, x.snd.snd.fst, x.snd.snd.snd.fst, x.snd.snd.snd.snd.fst, x.fst, x.snd.snd.snd.snd.snd.fst, x.snd.snd.snd.snd.snd.snd⟩);
  · simp +decide [ IsValidRawPath ];
    tauto;
  · grind;
  · simp +decide [ IsValidRawPath ];
    exact fun b hb₁ hb₂ hb₃ hb₄ hb₅ hb₆ hb₇ hb₈ hb₉ hb₁₀ => ⟨ b.x, b.U, b.M_U, b.t, b.M_V, b.y, b.d, ⟨ ⟨ hb₁, hb₂ ⟩, hb₃, hb₄, hb₅, ⟨ hb₆, hb₇, hb₈ ⟩, hb₉, hb₁₀ ⟩, rfl ⟩;
  · exact fun a ha => (congrArg (F a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd.fst a.snd.snd.snd.snd.fst a.snd.snd.snd.snd.snd.fst) ∘ congrFun rfl) s

/-- FLATTENING LEMMA: The nested path_target_expansion is exactly equal to a single flat sum over RawPathData. -/
lemma path_target_expansion_eq_flat {V C R S : Type*} [CommRing R] [CommRing S]
    [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C] [LinearOrder V]
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) (s : V) (k : ℕ) :
    path_target_expansion G ι vars s k = ∑ data ∈ RawPathIndices s k, raw_path_eval G ι vars s data := by

  -- 1. Expose the base summations
  dsimp only [path_target_expansion, W_T, W]

  -- 2. Push the ring homomorphism ι deeply into the W(x) matching sums.
  -- WARNING: Do NOT include `Finset.mul_sum` here!
  simp_rw [map_sum, map_prod]

  -- 3. Reorder the geometric matching sums to strict depth.
  simp_rw [path_target_sum_comm_helper G ι vars s]

  -- 4. NOW we pull vars.z(x s) deeply inside the U, M_U, t, and M_V sums.
  -- simp_rw applies it recursively, bringing it to the core product!
  simp_rw [Finset.mul_sum]

  -- 5. Flatten the local color choices and stitch them into global states.
  --    We use explicit sum_congr to bring the PM hypothesis into scope.
  refine (Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun U hU =>
      have hs_notin_U : s ∉ U := fun h =>
        absurd (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h) (by simp)
      Finset.sum_congr rfl fun M_U hM_U =>
        Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun M_V _ =>
            path_target_inner_flatten_and_stitch_sum G ι vars s x U M_U t M_V (mem_PM.mp hM_U) hs_notin_U).trans ?_

  -- 6. Map the 7-deep nested sum perfectly onto the RawPathIndices flat domain.
  exact nested_sum_eq_raw_path_indices G ι vars s k (fun x U M_U t M_V y d => raw_path_eval G ι vars s ⟨U, M_U, t, M_V, x, y, d⟩)

-- ====== Step 2: The Bijection Stubs

-- A. THE MAPPING
/-- Uses `alternating_path_exists` to build the path, construct the new colors, and bundle it. -/
noncomputable def raw_to_valid_mapping {V C : Type*}
    [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C]
    {s : V} {k : ℕ}
    (data : RawPathData V C s) (h_mem : data ∈ RawPathIndices s k) : TermData V C s :=
  -- 1. Unpack the raw validity facts
  let h_valid : IsValidRawPath data k := (Finset.mem_filter.mp h_mem).2

  -- 2. Extract the exact geometric proofs needed for the existence theorem
  let hU_sub := h_valid.1
  let hMU_perf := mem_PM.mp h_valid.2.2.1
  let ht_in_U := h_valid.2.2.2.1
  let hMV_perf := mem_PM.mp h_valid.2.2.2.2.1

  -- 3. Invoke the existence theorem and extract the bundled Nodup path
  let h_exists := alternating_path_exists hMU_perf hMV_perf ht_in_U hU_sub
  let P_bundled := Classical.choose h_exists

  -- 4. Assemble the final TermData bundle
  { U := data.U
    M_U := data.M_U
    t := data.t
    M_V := data.M_V
    x := data.x
    y := data.y
    d := data.d
    P := P_bundled }

/-
B. VALIDITY (hi)

Proves the constructed TermData satisfies IsValidTerm (including the Nodup path property).
-/
lemma raw_to_valid_is_valid {V C : Type*}
    [DecidableEq V] [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    {s : V} {k : ℕ}
    (data : RawPathData V C s) (h_mem : data ∈ RawPathIndices s k) :
    raw_to_valid_mapping data h_mem ∈ ValidTerms s k := by
  unfold raw_to_valid_mapping;
  grind +locals

/-
C. INJECTIVITY (i_inj)

Proves that if two mapped TermData bundles are equal, their raw data was identical.
-/
lemma raw_to_valid_inj {V C : Type*}
    [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C]
    {s : V} {k : ℕ}
    (d1 : RawPathData V C s) (hd1 : d1 ∈ RawPathIndices s k)
    (d2 : RawPathData V C s) (hd2 : d2 ∈ RawPathIndices s k)
    (h_eq : raw_to_valid_mapping d1 hd1 = raw_to_valid_mapping d2 hd2) :
    d1 = d2 := by
  cases d1 ; cases d2 ; simp_all +decide [ raw_to_valid_mapping ]

/-
D. SURJECTIVITY (i_surj)

Proves that every ValidTerm can be un-bundled into a valid RawPathData.
-/
lemma raw_to_valid_surj {V C : Type*} [DecidableEq V] [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]
    {s : V} {k : ℕ}
    (tau : TermData V C s) (htau : tau ∈ ValidTerms s k) :
    ∃ (d : RawPathData V C s) (hd : d ∈ RawPathIndices s k), raw_to_valid_mapping d hd = tau := by

  -- 1. Safely unpack ValidTerms and IsValidTerm into exactly 12 hypotheses
  have h_valid := (Finset.mem_filter.mp htau).2
  obtain ⟨hU_sub, hU_card, ht_in_U, hMU_PM, hMV_PM, h_disj, h_path,
          h_y_neq_x_U, h_y_neq_x_N, h_ys, h_ds, h_du⟩ := h_valid

  -- 2. Construct the raw data equivalent
  let d : RawPathData V C s := ⟨tau.U, tau.M_U, tau.t, tau.M_V, tau.x, tau.y, tau.d⟩

  -- 3. Prove the raw data is valid
  have hd : d ∈ RawPathIndices s k := by
    simp only [RawPathIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hU_sub, hU_card, hMU_PM, ht_in_U, hMV_PM,
           h_y_neq_x_U, h_y_neq_x_N, h_ys, h_ds, h_du⟩

  use d, hd

  -- 4. Extract path properties for the determinism theorem
  obtain ⟨h_alt_tau, ⟨h_ne_tau, h_head_tau, h_last_tau, h_odd_tau⟩⟩ := h_path
  have h_perf_U := mem_PM.mp hMU_PM
  have h_perf_V := mem_PM.mp hMV_PM
  have h_exists := alternating_path_exists h_perf_U h_perf_V ht_in_U hU_sub
  have h_spec := Classical.choose_spec h_exists
  obtain ⟨h_alt_raw, ⟨h_ne_raw, h_head_raw, h_last_raw, h_odd_raw, h_disj_raw⟩⟩ := h_spec

  -- 5. Prove that the internally generated path matches tau's path
  have h_path_eq : Classical.choose h_exists = tau.P :=
    alternating_path_det h_perf_U h_perf_V ht_in_U hU_sub
      (Classical.choose h_exists) tau.P
      h_alt_raw h_ne_raw h_head_raw h_last_raw h_odd_raw
      h_alt_tau h_ne_tau h_head_tau h_last_tau h_odd_tau

  -- 6. Resolve the structure equality
  unfold raw_to_valid_mapping
  rcases tau with ⟨tau_U, tau_M_U, tau_t, tau_M_V, tau_x, tau_y, tau_d, tau_P⟩
  dsimp only
  congr


/-
E. EQUIVALENCE (h)

Proves the algebraic evaluation of the raw data equals the `evalTerm` of the mapped bundle.
-/
lemma raw_to_valid_eval {V C R S : Type*}
    [CommRing R] [CommRing S] [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C]
    {s : V} {k : ℕ} (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (data : RawPathData V C s) (h_mem : data ∈ RawPathIndices s k) :
    raw_path_eval G ι vars s data = evalTerm (raw_to_valid_mapping data h_mem) G ι vars := by
  exact (congrArg (raw_path_eval G ι vars s) ∘ congrFun rfl) s

-- ====== Step 3: The Main Sum Bijection

lemma path_target_eq_valid_term_sum {V C R S : Type*} [CommRing R] [CommRing S]
    [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C]
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) (s : V) (k : ℕ) :
    path_target_expansion G ι vars s k = ∑ tau ∈ ValidTerms s k, evalTerm tau G ι vars := by

  -- 1. Flatten the LHS nested sums into a single sum over RawPathData
  rw [path_target_expansion_eq_flat]

  -- 2. Apply the bijection between RawPathData and ValidTerms
  apply Finset.sum_bij raw_to_valid_mapping

  -- 3. Feed the stubs to the respective Finset.sum_bij goals
  · exact raw_to_valid_is_valid
  · exact raw_to_valid_inj
  · exact raw_to_valid_surj
  · intro data h_mem
    exact raw_to_valid_eval G ι vars data h_mem

-- ====== Step 4: The Master Expansion Bridge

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

