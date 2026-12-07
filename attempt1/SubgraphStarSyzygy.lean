

import GraphBase

-- quiet linter while developing
set_option linter.unusedVariables false

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable section

/-! ### Category 3: Algebraic Evaluation and Cancellation -/

/-- Algebra Lemma 1: The global anchor variables z are invariant under the involution. -/
lemma evalTerm_z_invariant {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (z : C → ℂ) :
    let tau' := Phi_Term tau k h
    -- The new comprehensive Z-product for Phi(tau)
    (z (tau'.x s) * ∏ v ∈ (Finset.univ.erase s) \ tau'.U, z (tau'.d v))
    =
    -- The comprehensive Z-product for tau
    (z (tau.x s) * ∏ v ∈ (Finset.univ.erase s) \ tau.U, z (tau.d v)) := by
  intro tau'

  -- 1. Extract path boundaries and setup subsets
  have h_path_def := h.right.right.right.right.right.right.left
  have h_nonempty : tau.P.val ≠ [] := h_path_def.2.fst
  have h_t_prime : tau'.t = tau.P.val.getLast h_nonempty := rfl

  let v_star := tau.P.val.getLast h_nonempty
  have h_U_prime : tau'.U = insert v_star (tau.U.erase tau.t) := rfl
  have h_t_in_U : tau.t ∈ tau.U := h.right.right.left
  have h_vstar_prop := h_path_def.2.snd.2.1
  have h_vstar_in_NU : v_star ∈ (Finset.univ.erase s) \ tau.U := h_vstar_prop
  have h_vstar_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp h_vstar_prop).2
  have h_t_neq_vstar : tau.t ≠ v_star := by
    intro h_eq; rw [h_eq] at h_t_in_U; exact h_vstar_notin_U h_t_in_U

  -- 2. Prove the Finset shift: N \ U' = insert t ((N \ U) \ v_star)
  have h_N_U_prime : (Finset.univ.erase s) \ tau'.U = insert tau.t (((Finset.univ.erase s) \ tau.U).erase v_star) := by
    ext v
    rw [h_U_prime]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hv_N, h_notin_U'⟩
      have hv_neq_vstar : v ≠ v_star := fun h => h_notin_U' (Or.inl h)
      have hv_notin_U_erase : ¬(v ≠ tau.t ∧ v ∈ tau.U) := fun h => h_notin_U' (Or.inr h)
      by_cases h_v_t : v = tau.t
      · exact Or.inl h_v_t
      · exact Or.inr ⟨hv_neq_vstar, ⟨hv_N, fun hv_U => hv_notin_U_erase ⟨h_v_t, hv_U⟩⟩⟩
    · rintro (rfl | ⟨hv_neq_vstar, ⟨hv_N, hv_notin_U⟩⟩)
      · exact ⟨Finset.mem_erase.mp (h.1 h_t_in_U), fun h_contra => h_contra.elim h_t_neq_vstar (fun h_neq => h_neq.1 rfl)⟩
      · exact ⟨hv_N, fun h_contra => h_contra.elim hv_neq_vstar (fun h_and => hv_notin_U h_and.2)⟩

  -- 3. Extract the product over the new tau'.U subset
  have h_t_notin : tau.t ∉ ((Finset.univ.erase s) \ tau.U).erase v_star := by
    simp only [Finset.mem_erase, Finset.mem_sdiff, not_and]
    intro _ _ h_U
    exact h_U h_t_in_U

  have h_prod_tau_prime : (∏ v ∈ (Finset.univ.erase s) \ tau'.U, z (tau'.d v)) =
      z (tau'.d tau.t) * ∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau'.d v) := by
    rw [h_N_U_prime, Finset.prod_insert h_t_notin]

  -- 4. Evaluate the mapped functions under the Involution
  have h_x_s : tau'.x s = tau.d v_star := by
    change (Phi_Term tau k h).x s = tau.d v_star
    dsimp [Phi_Term]
    rw [if_pos rfl]

  have h_d_t : tau'.d tau.t = tau.x s := by
    change (Phi_Term tau k h).d tau.t = tau.x s
    dsimp [Phi_Term]
    rw [if_pos rfl]

  have h_d_v : ∀ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, tau'.d v = tau.d v := by
    intro v hv
    simp only [Finset.mem_erase, Finset.mem_sdiff] at hv
    have h_v_neq_vstar : v ≠ v_star := hv.1
    have h_v_neq_s : v ≠ s := hv.2.1.1
    have h_v_notin_U : v ∉ tau.U := hv.2.2
    have h_v_neq_t : v ≠ tau.t := fun h_eq => h_v_notin_U (h_eq ▸ h_t_in_U)
    change (Phi_Term tau k h).d v = tau.d v
    dsimp [Phi_Term]
    
    -- Handles the new bulk-update rule in Phi_Term safely!
    have h_not_or : ¬(v ∈ tau.U ∨ v = v_star ∨ v = s) := by
      push_neg
      exact ⟨h_v_notin_U, h_v_neq_vstar, h_v_neq_s⟩
    rw [if_neg h_v_neq_t, if_neg h_not_or]

  -- 5. Fold the evaluations back into the products
  have h_prod_eq : (∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau'.d v)) =
                   (∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau.d v)) := by
    refine Finset.prod_congr rfl (fun v hv => by rw [h_d_v v hv])

  -- 6. Reconstruct LHS
  have h_LHS : z (tau'.x s) * ∏ v ∈ (Finset.univ.erase s) \ tau'.U, z (tau'.d v) =
      z (tau.d v_star) * (z (tau.x s) * ∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau.d v)) := by
    rw [h_x_s, h_prod_tau_prime, h_d_t, h_prod_eq]

  -- 7. Reconstruct RHS
  have h_RHS_prod : (∏ v ∈ (Finset.univ.erase s) \ tau.U, z (tau.d v)) =
      z (tau.d v_star) * ∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau.d v) := by
    have h_insert := Finset.insert_erase h_vstar_in_NU
    nth_rw 1 [← h_insert]
    have h_vstar_notin : v_star ∉ ((Finset.univ.erase s) \ tau.U).erase v_star := by
      intro h_in
      rw [Finset.mem_erase] at h_in
      exact h_in.1 rfl
    rw [Finset.prod_insert h_vstar_notin]

  -- 8. Combine and crush with ring
  rw [h_LHS, h_RHS_prod]
  ring

/-- Algebra Lemma 2: The edge weights w(a,b) are invariant under the path swap.
    This extracts the T-edge weights from M_U, the standard weights from M_V,
    and the R-edge weights from the star vertices, proving their combined product is preserved. -/
lemma evalTerm_weights_invariant {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w) :
    let tau' := Phi_Term tau k h
    -- The weight product for Phi(tau)
    (∏ e ∈ tau'.M_U, Sym2.lift ⟨fun u v => w u v (tau'.y u) (tau'.y v), fun u v => hw u v _ _⟩ e) *
    (∏ v ∈ (Finset.univ.erase s) \ tau'.U, w s v (tau'.d v) (tau'.y v)) *
    (∏ e ∈ tau'.M_V, Sym2.lift ⟨fun u v => w u v (tau'.x u) (tau'.x v), fun u v => hw u v _ _⟩ e)
    =
    -- The weight product for tau
    (∏ e ∈ tau.M_U, Sym2.lift ⟨fun u v => w u v (tau.y u) (tau.y v), fun u v => hw u v _ _⟩ e) *
    (∏ v ∈ (Finset.univ.erase s) \ tau.U, w s v (tau.d v) (tau.y v)) *
    (∏ e ∈ tau.M_V, Sym2.lift ⟨fun u v => w u v (tau.x u) (tau.x v), fun u v => hw u v _ _⟩ e) := by
  sorry

/-- Algebra Lemma 2.5: Lambda Product Factorization.
    Extracts all Λ variables from the T-edges (M_U) and R-edges (N \ U) and
    re-indexes them as a single product over the neighborhood N.
    Because M_U is a perfect matching on U, the product over M_U perfectly covers U.
    Combined with the product over N \ U, this perfectly covers N exactly once per vertex. -/
lemma lambda_product_factorization {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (Λ : OrientedChoiceVars V C) :
    -- The split product (from evalTerm)
    (∏ e ∈ tau.M_U, Sym2.lift ⟨
      fun u v => Λ.val u (tau.x u) (tau.y u) * Λ.val v (tau.x v) (tau.y v),
      fun u v => mul_comm _ _
    ⟩ e) *
    (∏ v ∈ (Finset.univ.erase s) \ tau.U, Λ.val v (tau.x v) (tau.y v))
    =
    -- The unified product over ALL neighbors
    (∏ v ∈ Finset.univ.erase s, Λ.val v (tau.x v) (tau.y v)) := by
  -- Proof strategy:
  -- 1. Split the RHS into `∏ v ∈ U` and `∏ v ∈ N \ U` using Finset.prod_sdiff.
  -- 2. The `N \ U` term matches perfectly.
  -- 3. Use the perfect matching property of M_U to rewrite `∏ v ∈ U` into `∏ e ∈ M_U`.
  sorry

/-- Algebra Lemma 3: The Lambda choice variables accumulate a (-1).
    Because the alternating path has an odd number of vertices, and every vertex v ∈ P
    swaps its choice from λ_{x→y} to λ_{y→x} = -λ_{x→y}, exactly one negative sign survives. -/
lemma evalTerm_lambda_sign_flip {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (Λ : OrientedChoiceVars V C) :
    let tau' := Phi_Term tau k h
    -- The Lambda product for Phi(tau)
    (∏ e ∈ tau'.M_U, Sym2.lift ⟨
      fun u v => Λ.val u (tau'.x u) (tau'.y u) * Λ.val v (tau'.x v) (tau'.y v),
      fun u v => mul_comm _ _
    ⟩ e) *
    (∏ v ∈ (Finset.univ.erase s) \ tau'.U, Λ.val v (tau'.x v) (tau'.y v))
    =
    -- Negative 1 times the Lambda product for tau
    - (
      (∏ e ∈ tau.M_U, Sym2.lift ⟨
        fun u v => Λ.val u (tau.x u) (tau.y u) * Λ.val v (tau.x v) (tau.y v),
        fun u v => mul_comm _ _
      ⟩ e) *
      (∏ v ∈ (Finset.univ.erase s) \ tau.U, Λ.val v (tau.x v) (tau.y v))
    ) := by
  sorry

/-- Pillar 4: The involution perfectly negates the algebraic weight. -/
lemma Phi_Term_cancels {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w) (Λ : OrientedChoiceVars V C) (z : C → ℂ) :
    evalTerm (Phi_Term tau k h) w hw Λ z = - (evalTerm tau w hw Λ z) := by

  -- 1. Factorize both the new term and the old term into their 3 components
  rw [evalTerm_factorized (Phi_Term tau k h) w hw Λ z]
  rw [evalTerm_factorized tau w hw Λ z]

  -- 2. Apply your three component-level invariance lemmas!
  rw [evalTerm_z_invariant tau k h z]
  rw [evalTerm_weights_invariant tau k h w hw]
  rw [evalTerm_lambda_sign_flip tau k h Λ]

  -- 3. We are left with (Z * (-Λ) * W) = - (Z * Λ * W), which `ring` easily solves!
  ring

/-! ### 2. The Verification Lemmas (The "Proofs") -/


/-- Helper 2: The reversed and swapped path is a valid alternating path for the new configuration. -/
lemma Phi_Term_defines_path {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    DefinesAlternatingPath (Phi_Term tau k h) := by
  sorry

/-- Helper 3: The default state coloring constraints are preserved. -/
lemma Phi_Term_default_states {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    (Phi_Term tau k h).y s = (Phi_Term tau k h).x s ∧
    (Phi_Term tau k h).d s = (Phi_Term tau k h).x s ∧
    (∀ u ∈ (Phi_Term tau k h).U, (Phi_Term tau k h).d u = (Phi_Term tau k h).x s) := by
  sorry

/-- Helper 4: Swapping the path edges inherently produces locally disjoint matchings. -/
lemma Phi_Term_local_disjoint {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    Disjoint ((Phi_Term tau k h).M_U ∩ pathEdges (Phi_Term tau k h).P.val)
             ((Phi_Term tau k h).M_V ∩ pathEdges (Phi_Term tau k h).P.val) := by
  -- Proof strategy:
  -- 1. Phi_Term.P.val is reversed, but pathEdges is invariant under reversal.
  -- 2. swapPathEdges M P ∩ P simplifies algebraically to P \ M.
  -- 3. Since P is an AlternatingPath between M_U and M_V, every edge in P belongs to either M_U or M_V.
  -- 4. Therefore, (P \ M_U) ∩ (P \ M_V) = ∅.
  sorry

/-- Pillar 1: The transformation preserves the validity of the term. -/
lemma Phi_Term_valid {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    IsValidTerm (Phi_Term tau k h) k := by
  have h_geom := Phi_Term_U_geom tau k h
  have h_color := Phi_Term_coloring_inequality tau k h
  have h_defaults := Phi_Term_default_states tau k h
  exact ⟨
    h_geom.1,
    h_geom.2,
    Finset.mem_insert_self _ _,
    by
      rw [perfectMatchingsOn, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, perfectMatching_swap_M_U tau k h⟩,
    by
      rw [perfectMatchingsOn, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, perfectMatching_swap_M_V tau k h⟩,

    -- NEW: The swapped matchings are locally disjoint along the reversed path
    Phi_Term_local_disjoint tau k h,

    Phi_Term_defines_path tau k h,
    h_color.1,
    h_color.2,
    h_defaults.1,
    h_defaults.2.1,
    h_defaults.2.2
  ⟩

/-- Pillar 2: The transformation is a strict involution. -/
lemma Phi_Term_involutive {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    Phi_Term (Phi_Term tau k h) k (Phi_Term_valid tau k h) = tau := by
  sorry

/-- Pillar 3: The transformation has no fixed points. -/
lemma Phi_Term_fixed_point_free {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    Phi_Term tau k h ≠ tau := by
  -- Proof sketch: Show that tau.t ≠ Phi_Term(tau).t because v_star is strictly outside U.
  sorry

/-! ### Category 4.5: The Expansion Splitter -/

/-- Bridge Lemma 0.5: Splitting the Expansion by Target Location.
    Separates the inner summation over `t ∈ N` into `t ∈ U` (which survive to become ValidTerms)
    and `t ∈ N \ U` (which act as star vertices and collapse). -/
lemma expansion_split_by_target (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (U : Finset V) (hU : U ⊆ Finset.univ.erase s) (x : Coloring V C)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    (∑ t ∈ Finset.univ.erase s,
      (w s t (x s) (x t) * W_on ((Finset.univ.erase s).erase t) w hw x))
    =
    -- Part 1: t ∈ U (The Alternating Paths)
    (∑ t ∈ U,
      (w s t (x s) (x t) * W_on ((Finset.univ.erase s).erase t) w hw x)) +
    -- Part 2: t ∈ N \ U (The Star Targets)
    (∑ t ∈ (Finset.univ.erase s) \ U,
      (w s t (x s) (x t) * W_on ((Finset.univ.erase s).erase t) w hw x)) := by
  -- Proof Strategy: This is a direct application of Finset.sum_sdiff
  rw [ add_comm, Finset.sum_sdiff hU ]

/-!
================================================================================
5. SUBSET COLUMN COLLAPSE (THEOREM 3.2)
================================================================================
-/

--variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Definition 3.1: The Subset Test Function f_U(x).
    Evaluates the anchor choice and the R-edges specifically on the subset U. -/
def f_subset (w : EdgeWeight V C) (s : V) (U : Finset V)
    (x : Coloring V C) (z : C → ℂ) (Λ : OrientedChoiceVars V C) : ℂ :=
  z (x s) * ∏ v ∈ U, R_edge w s v x z Λ


/-! ### The Proof Toolkit for Theorem 3.2 -/

/-- The core algebraic cancellation of Theorem 3.2 (The "u-column" collapse).
    For any specific column target `u ∈ U`, summing the evaluated column over the
    global color space forces the coefficient to identically zero due to the
    anti-symmetry of the λ choice variables at vertex u. -/
lemma subset_column_vanishes (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s u : V) (U : Finset V) (hu : u ∈ U) (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    (∑ x : Coloring V C, f_subset w s U x z Λ *
      (w s u (x s) (x u) * W_on ((Finset.univ.erase s).erase u) w hw x)) = 0 := by
  -- Proof Strategy:
  -- 1. Unfold f_subset and isolate the R_edge for vertex `u` from the product using `Finset.prod_erase`.
  -- 2. Rearrange the sum over `x : Coloring V C` into an iterated sum, pulling the summations
  --    over `x s` (the anchor color `c`) and `x u` (the column color `i`) to the inside.
  -- 3. Group the terms as shown in the paper into Pure Terms (c = d) and Cross Terms (c ≠ d).
  -- 4. Apply the anti-symmetry property `Λ.antisymm` to show both groupings independently sum to 0.
  sorry

/-- Theorem 3.2: Subset Column Collapse.
    Expanding W(x) on s and summing over the color space collapses all expansion
    columns terminating inside the chosen subset U. -/
theorem subset_column_collapse (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (U : Finset V) (hU : U ⊆ Finset.univ.erase s)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    (∑ x : Coloring V C, f_subset w s U x z Λ * W w hw x) =
    (∑ x : Coloring V C, f_subset w s U x z Λ *
      ∑ v ∈ (Finset.univ.erase s) \ U,
        w s v (x s) (x v) * W_on ((Finset.univ.erase s).erase v) w hw x) := by
  -- Proof Strategy:
  -- 1. Apply `edge_subgraph_expansion` to `W w hw x` around the anchor `s`.
  -- 2. Push the multiplication of `f_subset` inside the expansion sum.
  -- 3. Swap the order of summation (using `Finset.sum_comm`) so the sum over the neighbors `v` is on the outside.
  -- 4. Split the sum over `Finset.univ.erase s` into two disjoint sums: `U` and `(Finset.univ.erase s) \ U` (using `Finset.sum_sdiff`).
  -- 5. Apply the `subset_column_vanishes` lemma to show the summation over `U` evaluates to exactly 0.
  -- 6. The remaining sum over `N \ U` matches the right-hand side.
  sorry


/-!
================================================================================
6. THE EXPANSION BRIDGE & FINAL THEOREM (PHASE 5)
Purpose: Connecting the high-level f_{2k}(x) W(x) summation to the decoupled
configuration space, and executing the involution to prove the syzygy.
================================================================================
-/

/-! ### 1. The Valid Configuration Space -/

-- Because TermData is composed entirely of Fintypes (Finsets, vertices, and total
-- functions between finite types), it is a Fintype. We stub the instance so we
-- can use Finset.univ.
noncomputable instance {s : V} : Fintype (TermData V C s) :=
  Fintype.ofEquiv
    (Finset V × Finset (Sym2 V) × V × Finset (Sym2 V) × (V → C) × (V → C) × (V → C) × { l : List V // l.Nodup })
    { toFun := fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩
      invFun := fun t => ⟨t.U, t.M_U, t.t, t.M_V, t.x, t.y, t.d, t.P⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }

/-- The complete set of valid configurations for a given anchor s and size k.
    This uses Finset.univ to generate all possible TermData states, and then
    filters them down to those that satisfy the mathematical rules. -/
def ValidTerms (s : V) (k : ℕ) : Finset (TermData V C s) :=
  (Finset.univ : Finset (TermData V C s)).filter (fun tau => IsValidTerm tau k)

/-! ### 2. Intermediate Expansion Lemmas -/

/-! ### Choice Spaces for Expansion -/

/-- The space of valid alternative color choices `y` for a subset of vertices `A`.
    y(v) ≠ x(v) for v ∈ A, and y(v) = x(v) for v ∉ A (the default state). -/
def LocalChoiceSpace (A : Finset V) (x : Coloring V C) : Finset (V → C) :=
  (Finset.univ : Finset (V → C)).filter (fun y =>
    (∀ v ∈ A, y v ≠ x v) ∧ (∀ v ∉ A, y v = x v)
  )

/-- The space of valid anchor color choices `d` for a subset of vertices `A`.
    d(v) is unrestricted for v ∈ A, and d(v) = x(s) for v ∉ A (the default state). -/
def AnchorChoiceSpace (A : Finset V) (s : V) (x : Coloring V C) : Finset (V → C) :=
  (Finset.univ : Finset (V → C)).filter (fun d =>
    ∀ v ∉ A, d v = x s
  )

/-- Step 1: Expand the product of R-edges into a summation over choices of 'd' and 'y' for the star vertices. -/
lemma expand_R_edges_prod (w : EdgeWeight V C) (s : V) (U : Finset V) (x : Coloring V C)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    (∏ v ∈ (Finset.univ.erase s) \ U, R_edge w s v x z Λ) =
    ∑ d ∈ AnchorChoiceSpace ((Finset.univ.erase s) \ U) s x,
      ∑ y ∈ LocalChoiceSpace ((Finset.univ.erase s) \ U) x,
        ∏ v ∈ (Finset.univ.erase s) \ U,
          z (d v) * Λ.val v (x v) (y v) * w s v (d v) (y v) := by
  sorry

/-- Step 2: Expand W_T(U, x) into a summation over choices of 'y' for the subgraph vertices. -/
lemma expand_T_edges_prod (w : EdgeWeight V C) (hw : IsSymmetricWeight w) (U : Finset V)
    (x : Coloring V C) (Λ : OrientedChoiceVars V C) :
    W_T U w hw x Λ =
    ∑ M_U ∈ perfectMatchingsOn U,
      ∑ y ∈ LocalChoiceSpace U x,
        ∏ e ∈ M_U, T_edge_eval w hw x y Λ e := by
  sorry


/-! ### 3: The Expansion Bijection -/

/-- Bridge Lemma 1: If t ∈ U, we can uniquely extract an alternating path.
    We isolate the Classical logic here so it never leaks into the Involution proofs. -/
lemma extract_path_from_indices {s t : V} (U : Finset V) (M_U M_V : Finset (Sym2 V))
    (h_t_in_U : t ∈ U)
    (h_MU : M_U ∈ perfectMatchingsOn U)
    (h_MV : M_V ∈ perfectMatchingsOn ((Finset.univ.erase s).erase t)) :
    ∃! P : { l : List V // l.Nodup },
      AlternatingPath M_U M_V P.val ∧
      ∃ (h_nonempty : P.val ≠ []),
        P.val.head h_nonempty = t ∧
        P.val.getLast h_nonempty ∈ (Finset.univ.erase s) \ U ∧
        Odd P.val.length := by
  sorry

/-- Bridge Lemma 2: The sum over raw indices where t ∈ U maps perfectly to the sum over ValidTerms.
    This utilizes Finset.sum_bij. -/
lemma bridge_raw_to_ValidTerms (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (k : ℕ) (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    -- LHS: The algebraic expansion restricted to surviving paths (t ∈ U)
    (∑ x : Coloring V C,
      ∑ U ∈ (Finset.univ.erase s).powerset.filter (fun U => U.card = 2 * k),
        ∑ t ∈ U,
          (z (x s) * W_T U w hw x Λ * ∏ v ∈ (Finset.univ.erase s) \ U, R_edge w s v x z Λ) *
          (w s t (x s) (x t) * W_on ((Finset.univ.erase s).erase t) w hw x))
    =
    -- RHS: The flat summation over the isolated configuration space
    ∑ tau ∈ ValidTerms s k, evalTerm tau w hw Λ z := by
  sorry


/-! ### 4. The Bridge Lemma -/

/-- The Master Expansion Bridge.
    This lemma states that if you expand W(x) and multiply it by f_{2k}(x),
    the terms where t ∉ U identically vanish via the Subset Column Collapse
    (Theorem 3.2), and the surviving terms exactly match the sum of evalTerm
    over the ValidTerms configuration space. -/
lemma master_expansion_eq_valid_term_sum
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (k : ℕ) (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    (∑ x : Coloring V C, f_subgraph_star w hw s k x z Λ * W w hw x) =
    ∑ tau ∈ ValidTerms s k, evalTerm tau w hw Λ z := by
  -- Proof Strategy:
  -- 1. Apply `edge_subgraph_expansion` to W(x).
  -- 2. Expand f_subgraph_star.
  -- 3. Distribute the sums and partition into Case 1 (t ∉ U) and Case 2 (t ∈ U).
  -- 4. Apply `subset_column_collapse` to annihilate Case 1.
  -- 5. Construct a `Finset.sum_bij` mapping the surviving Case 2 summations
  --    into the `ValidTerms` set, preserving the algebraic weights.
  sorry


/-! ### 5. The Final Theorem -/

/--
  Theorem 6.3 (Generalized Subgraph-Star Syzygy).
  The summation of the polynomial generator f_{2k}(x) against W(x) identically vanishes.
-/
theorem generalized_subgraph_star_syzygy
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (k : ℕ) (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    ∑ x : Coloring V C, f_subgraph_star w hw s k x z Λ * W w hw x = 0 := by

  -- 1. Bridge from the abstract polynomials to the discrete valid term space
  rw [master_expansion_eq_valid_term_sum w hw s k z Λ]

  -- 2. Apply Mathlib's generic involution cancellation theorem!
  --    we name 'h_mem' and extract the validity proof right inside the lambda.
  refine Finset.sum_involution
    (fun tau h_mem => Phi_Term tau k (Finset.mem_filter.mp h_mem).2) ?_ ?_ ?_ ?_

  · -- Goal 1: f(tau) + f(Phi(tau)) = 0 (The Sign Flip)
    intro tau h_mem
    -- Extract the validity proof for use in the lemma
    have h_is_valid : IsValidTerm tau k := (Finset.mem_filter.mp h_mem).2
    rw [Phi_Term_cancels tau k h_is_valid w hw Λ z]
    ring

  · -- Goal 2: Phi(tau) ≠ tau (No fixed points)
    intro tau h_mem h_nonzero
    have h_is_valid : IsValidTerm tau k := (Finset.mem_filter.mp h_mem).2
    exact Phi_Term_fixed_point_free tau k h_is_valid

  · -- Goal 3: Phi(tau) ∈ ValidTerms (Valid configuration preservation)
    intro tau h_mem
    have h_is_valid : IsValidTerm tau k := (Finset.mem_filter.mp h_mem).2
    unfold ValidTerms
    rw [Finset.mem_filter]
    -- We just need to prove it belongs to univ (trivial) and is valid (via Pillar 1)
    exact ⟨Finset.mem_univ _, Phi_Term_valid tau k h_is_valid⟩

  · -- Goal 4: Phi(Phi(tau)) = tau (Strict Involution)
    intro tau h_mem
    have h_is_valid : IsValidTerm tau k := (Finset.mem_filter.mp h_mem).2
    -- Apply your involutive lemma (Pillar 2)
    exact Phi_Term_involutive tau k h_is_valid

end


