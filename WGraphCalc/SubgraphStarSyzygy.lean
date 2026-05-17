import WGraphCalc.Basic
import WGraphCalc.PerfectMatching
import WGraphCalc.StarSyzygy
import WGraphCalc.AlternatingPath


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
    sorry -- (Trivial graph walk lemma: e ∈ P → endpoints ∈ N)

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


/-- Explicit calculation of the algebraic weight of a TermData configuration.

The evaluation factors into:
1. Global Z-variables: z(d(t)) · z(x(s)) · ∏_{v ∈ N\U} z(d(v))
2. T-edge (M_U) contribution: ∏_{e ∈ M_U} λ_u · λ_v · w(u,v,y(u),y(v))
3. R-edge (N\U) contribution: ∏_{v ∈ N\U} λ_v · w(s,v,d(v),y(v))
4. M_V matching weights: ∏_{e ∈ M_V} w(u,v,x(u),x(v)) -/
noncomputable def evalTerm {s : V} (tau : TermData V C s)
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) : S :=
  let N := Finset.univ.erase s
  -- 1. Z-variable contributions
  (vars.z (tau.d tau.t) * vars.z (tau.x s)) *
  (∏ v ∈ N \ tau.U, vars.z (tau.d v)) *
  -- 2. T-edge (M_U): Lambda factors and edge weights with y-coloring
  (∏ e ∈ tau.M_U, Sym2.lift ⟨
    fun u v => vars.lam u (tau.x u) (tau.y u) * vars.lam v (tau.x v) (tau.y v) *
      ι (G.w u v (tau.y u) (tau.y v)),
    by intro u v; simp only; rw [G.symm]; ring⟩ e) *
  -- 3. R-edge (N\U): Lambda factors and edge weights from anchor
  (∏ v ∈ N \ tau.U, vars.lam v (tau.x v) (tau.y v) * ι (G.w s v (tau.d v) (tau.y v))) *
  -- 4. M_V matching weights with x-coloring
  (∏ e ∈ tau.M_V, ι (evalEdge G tau.x e))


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
  -- Unpack with descriptive names to prevent type cross-wiring!
  obtain ⟨hU_sub, hU_card, ht_in_U, hMU_perf, hMV_perf, hdisj, hpath, hcolors⟩ := h
  obtain ⟨hcol1, hcol2, hcol3, hcol4, hcol5⟩ := hcolors
  generalize_proofs at *
  
  -- Setup geometric boundary facts for the if-then-else evaluations
  have h_nonempty : tau.P.val ≠ [] := hpath.2.choose
  let v_star := tau.P.val.getLast h_nonempty
  have hv_star_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp hpath.2.choose_spec.2.1).2
  have h_t_neq_vstar : tau.t ≠ v_star := by intro h_eq; rw [h_eq] at ht_in_U; exact hv_star_notin_U ht_in_U
  have h_vstar_neq_t : v_star ≠ tau.t := Ne.symm h_t_neq_vstar
  
  -- Expose the reversed path properties so `simp_all` knows how to evaluate tau''.d
  have h_rev_nonempty : tau.P.val.reverse ≠ [] := by simp_all
  have h_last_rev : tau.P.val.reverse.getLast h_rev_nonempty = tau.t := by
    rw [getLast_reverse_eq_head tau.P.val h_nonempty, hpath.2.choose_spec.1]

  unfold Phi_Term at *; simp_all +decide ;
  congr! 1;

  -- Goal 1: Prove tau''.U = tau.U
  · ext v
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hv1 : v = tau.t <;> by_cases hv2 : v = tau.P.val.getLast h_nonempty <;> simp_all 

  -- Goal 2: Prove tau''.M_U = tau.M_U
  · rw [swapPathEdges_reverse]
    exact swapPathEdges_involutive tau.M_U tau.P.val

  -- Goal 3: Prove tau''.M_V = tau.M_V
  · rw [swapPathEdges_reverse]
    exact swapPathEdges_involutive tau.M_V tau.P.val
  
  -- Goal 4: Prove tau''.y v = tau.y v
  · ext v
    simp only [List.mem_toFinset, List.mem_reverse, Finset.mem_insert, Finset.mem_erase]
    by_cases hv1 : v ∈ tau.P.val.toFinset <;> by_cases hv2 : v = s <;> simp_all
  
  -- Goal 5: Prove tau''.d v = tau.d v
  · ext v
    simp only [List.mem_toFinset, List.mem_reverse, Finset.mem_insert, Finset.mem_erase]
    by_cases hv1 : v = v_star
    · simp_all
    · by_cases hv2 : v ∈ tau.U
      · -- If v ∈ U, we use the constraint that tau.d v = tau.x s
        have hd_v : tau.d v = tau.x s := hcol5 v hv2
        simp_all
      · by_cases hv3 : v = s
        · -- If v = s, we use the constraint that tau.d s = tau.x s
          have hd_s : tau.d s = tau.x s := hcol4
          simp_all
        · simp_all


/-
Pillar 3: The transformation has no fixed points.
-/
lemma Phi_Term_fixed_point_free {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    Phi_Term tau k h ≠ tau := by
  grind +locals

/-
The Z-variable product is invariant under the involution.
-/
lemma evalTerm_z_invariant {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (vars : SyzygyVars V C S) :
    let tau' := Phi_Term tau k h
    let N := Finset.univ.erase s
    (vars.z (tau'.d tau'.t) * vars.z (tau'.x s)) * (∏ v ∈ N \ tau'.U, vars.z (tau'.d v)) =
    (vars.z (tau.d tau.t) * vars.z (tau.x s)) * (∏ v ∈ N \ tau.U, vars.z (tau.d v)) := by
  rcases h with ⟨hU, hcard, ht, hMU, hMV, hdisj, hpath, hy, hd⟩;
  rcases hpath with ⟨hpath₁, hpath₂⟩;
  rcases hpath₂ with ⟨ h_nonempty, ht, hv_star, h_odd ⟩;
  simp +decide [ Phi_Term ];
  rw [ show ( Finset.univ.erase s \ insert ( ( tau.P : List V ).getLast h_nonempty ) ( tau.U.erase tau.t ) ) = ( Finset.univ.erase s \ tau.U ) \ { ( tau.P : List V ).getLast h_nonempty } ∪ { tau.t } from ?_, Finset.prod_union ] <;> norm_num;
  · rw [ Finset.prod_eq_prod_diff_singleton_mul hv_star ];
    rw [ Finset.prod_congr rfl ];
    rotate_right;
    use fun v => vars.z ( tau.d v );
    · grind;
    · grind;
  · grind;
  · grind

/-- The weight products (graph weights) are invariant under the involution. -/
lemma evalTerm_weights_invariant {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) :
    let tau' := Phi_Term tau k h
    let N := Finset.univ.erase s
    (∏ e ∈ tau'.M_U, Sym2.lift ⟨fun u v =>
      ι (G.w u v (tau'.y u) (tau'.y v)), by intro u v; simp only; rw [G.symm]⟩ e) *
    (∏ v ∈ N \ tau'.U, ι (G.w s v (tau'.d v) (tau'.y v))) *
    (∏ e ∈ tau'.M_V, ι (evalEdge G tau'.x e)) =
    (∏ e ∈ tau.M_U, Sym2.lift ⟨fun u v =>
      ι (G.w u v (tau.y u) (tau.y v)), by intro u v; simp only; rw [G.symm]⟩ e) *
    (∏ v ∈ N \ tau.U, ι (G.w s v (tau.d v) (tau.y v))) *
    (∏ e ∈ tau.M_V, ι (evalEdge G tau.x e)) := by
  sorry

/-- The Lambda product picks up a factor of -1 under the involution.
    This is the heart of the cancellation: each path vertex contributes a -1 from
    lam_antisymm, and there are an odd number of path vertices. -/
lemma evalTerm_lambda_sign_flip {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (vars : SyzygyVars V C S) :
    let tau' := Phi_Term tau k h
    let N := Finset.univ.erase s
    (∏ e ∈ tau'.M_U, Sym2.lift ⟨fun u v =>
      vars.lam u (tau'.x u) (tau'.y u) * vars.lam v (tau'.x v) (tau'.y v),
      by intro u v; ring⟩ e) *
    (∏ v ∈ N \ tau'.U, vars.lam v (tau'.x v) (tau'.y v)) =
    - ((∏ e ∈ tau.M_U, Sym2.lift ⟨fun u v =>
      vars.lam u (tau.x u) (tau.y u) * vars.lam v (tau.x v) (tau.y v),
      by intro u v; ring⟩ e) *
    (∏ v ∈ N \ tau.U, vars.lam v (tau.x v) (tau.y v))) := by
  sorry

/-
Pillar 4: The involution perfectly negates the algebraic weight.
This relies heavily on the odd length of the path generating a (-1) from lam_antisymm.
-/
lemma Phi_Term_cancels {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S) :
    evalTerm (Phi_Term tau k h) G ι vars = - (evalTerm tau G ι vars) := by
  sorry

-- ============================================================================
-- Phase 5: The Expansion Bridge & Master Theorem
-- ============================================================================

/-- The Master Expansion Bridge.
Proves that expanding W(x) and applying Subset Column Collapse to the t ∉ U targets
leaves a summation that exactly matches the flat sum over ValidTerms. -/
lemma master_expansion_eq_valid_term_sum
    (G : VCGraph V C R) (ι : R →+* S) (vars : SyzygyVars V C S)
    (s : V) (k : ℕ) :
    (∑ x : V → C, f_subgraph_star G ι vars s k x * ι (W G Finset.univ x)) =
    ∑ tau ∈ ValidTerms s k, evalTerm tau G ι vars := by
  sorry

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


