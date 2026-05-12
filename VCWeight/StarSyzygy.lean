/-
  VCWeight/StarSyzygy.lean
  Generalized extended R-edge, subset test function, and the subset
  column collapse / conditional syzygy theorems from Sections 2–3 of
  "Global Star Syzygies and Structural Rigidity in Monochromatic Graphs"
  (nsyz_pass1.tex).
-/
import VCWeight.Monochromatic
import VCWeight.EdgeSubgraph
import Mathlib.Tactic.LinearCombination'


-- quiet linter for now
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable section

/-! ### Oriented choice variables -/

/-- An oriented choice variable assignment. For each non-anchor vertex `v` and
    ordered pair of distinct colors `(a, b)`, `Λ v a b` is a complex number
    satisfying the antisymmetry condition `Λ v a b = -Λ v b a`. -/
structure OrientedChoiceVars (V C : Type*) where
  /-- The oriented evaluation `λ_{v, a → b}`. -/
  val : V → C → C → ℂ
  /-- Antisymmetry: `λ_{v, a→b} = -λ_{v, b→a}`. -/
  antisymm : ∀ v a b, val v a b = -val v b a

/-! ### The generalized extended R-edge -/

/-- The generalized extended R-edge for vertex `v` under coloring `x`:
    `R_v(x) = ∑_{d ∈ C} z_d ∑_{y ≠ x(v)} λ_{v, x(v)→y} · w(s, v, d, y)`.
    Here `z : C → ℂ` are the global anchor variables and `Λ` encodes the
    oriented choice variables. -/
def R_edge (w : EdgeWeight V C) (s v : V) (x : Coloring V C)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C) : ℂ :=
  ∑ d : C, z d * ∑ y ∈ (Finset.univ : Finset C).erase (x v),
    Λ.val v (x v) y * w s v d y

/-! ### The subset test function -/

/-- The subset test function for a subset `U ⊆ V \ {s}`:
    `f_U(x) = z_{x(s)} · ∏_{v ∈ U} R_v(x)`. -/
def f_subset (w : EdgeWeight V C) (s : V) (U : Finset V)
    (x : Coloring V C) (z : C → ℂ) (Λ : OrientedChoiceVars V C) : ℂ :=
  z (x s) * ∏ v ∈ U, R_edge w s v x z Λ

/-! ### Helper lemmas for the column collapse -/

/-
An antisymmetric bilinear form evaluates to zero.
-/
lemma antisymm_bilinear_vanish {α : Type*} [Fintype α]
    (A : α → α → ℂ) (hA : ∀ c d, A c d = -A d c) (z : α → ℂ) :
    ∑ c : α, ∑ d : α, z c * z d * A c d = 0 := by
  -- By swapping the order of summation, we can rewrite the sum as:
  have h_swap : ∑ c, ∑ d, z c * z d * A c d = ∑ c, ∑ d, z d * z c * A d c := by
    exact Finset.sum_comm;
  -- By substituting $A d c = -A c d$ into the swapped sum, we get:
  have h_subst : ∑ c, ∑ d, z d * z c * A d c = ∑ c, ∑ d, z d * z c * (-A c d) := by
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hA _ _ ▸ rfl;
  norm_num [ Finset.mul_sum _ _ _, mul_assoc, mul_left_comm ] at *;
  linear_combination' h_swap / 2 + h_subst / 2

omit [Fintype V] [DecidableEq V] in
/--
The double sum `∑_i ∑_{y ≠ i} Λ(u,i,y) * w(s,u,d,y) * w(s,u,c,i)` is
    antisymmetric in `(c, d)`.
-/
lemma R_w_column_antisymm
    (w : EdgeWeight V C) (Λ : OrientedChoiceVars V C) (s u : V) (c d : C) :
    ∑ i : C, ∑ y ∈ (Finset.univ : Finset C).erase i,
      Λ.val u i y * w s u d y * w s u c i =
    -(∑ i : C, ∑ y ∈ (Finset.univ : Finset C).erase i,
      Λ.val u i y * w s u c y * w s u d i) := by
  simp +decide only [← Finset.sum_neg_distrib];
  rw [ Finset.sum_sigma', Finset.sum_sigma' ];
  refine' Finset.sum_bij ( fun x _ => ⟨ x.snd, x.fst ⟩ ) _ _ _ _ <;> simp +decide;
  · exact fun a ha => Ne.symm ha;
  · aesop;
  · exact fun b hb => ⟨ b.2, b.1, Ne.symm hb, rfl ⟩;
  · exact fun a ha => by rw [ Λ.antisymm ] ; ring;

omit [Fintype V] [DecidableEq V] in
/--
The column inner sum vanishes.
-/
lemma column_inner_sum_vanish
    (w : EdgeWeight V C) (Λ : OrientedChoiceVars V C) (s u : V)
    (z : C → ℂ) :
    ∑ c : C, ∑ i : C,
      z c * (∑ d : C, z d * ∑ y ∈ (Finset.univ : Finset C).erase i,
        Λ.val u i y * w s u d y) * w s u c i = 0 := by
  have h_sum_zero : ∑ c, ∑ d, z c * z d * (∑ i, ∑ y ∈ Finset.univ.erase i, Λ.val u i y * w s u d y * w s u c i) = 0 := by
    exact antisymm_bilinear_vanish _ ( fun c d => R_w_column_antisymm w Λ s u c d ) z;
  convert h_sum_zero using 1;
  simp +decide only [mul_comm, Finset.mul_sum _ _ _, mul_left_comm];
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring )

omit [Fintype V] in
/--
R_edge does not depend on x(u) when the vertex argument is v ≠ u.
-/
lemma R_edge_update_ne (w : EdgeWeight V C) (s v u : V) (hvu : v ≠ u)
    (x : Coloring V C) (i : C) (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    R_edge w s v (Function.update x u i) z Λ = R_edge w s v x z Λ := by
  unfold R_edge;
  rw [ Function.update_of_ne hvu ]

/-
W_on a vertex set not containing u does not depend on x(u).
-/
lemma W_on_update_ne (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (S : Finset V) (hS : u ∉ S) (x : Coloring V C) (i : C) :
    W_on S w hw (Function.update x u i) = W_on S w hw x := by
  refine' Finset.sum_congr rfl fun P hP => Finset.prod_congr rfl fun e he => _;
  have h_edge : ∀ v ∈ e, v ∈ S := by
    exact Finset.mem_filter.mp hP |>.2.2.1 e he;
  unfold edgeWeight;
  rcases e with ⟨ v, w ⟩ ; simp +decide [ edgeWeightPair ];
  grind

/-! ### Abstract factoring lemma -/

/-
If `F : α → α → ℂ` sums to zero over all pairs, and `G : (ι → α) → ℂ`
    is invariant under updating coordinates `s` and `u`, then
    `∑ x, F(x s, x u) * G(x) = 0`.
-/
set_option maxHeartbeats 400000 in
lemma sum_product_vanish_of_inner_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [DecidableEq α]
    (s u : ι) (hsu : s ≠ u)
    (F : α → α → ℂ) (hF : ∑ c : α, ∑ i : α, F c i = 0)
    (G : (ι → α) → ℂ)
    (hGs : ∀ x c, G (Function.update x s c) = G x)
    (hGu : ∀ x i, G (Function.update x u i) = G x) :
    ∑ x : ι → α, F (x s) (x u) * G x = 0 := by
  -- By Fubini's theorem, we can interchange the order of summation.
  have h_fubini : ∑ x : ι → α, F (x s) (x u) * G x = ∑ c : α, ∑ i : α, ∑ x ∈ Finset.univ.filter (fun x => x s = c ∧ x u = i), F c i * G x := by
    simp +decide only [Finset.sum_sigma'];
    refine' Finset.sum_bij ( fun x _ => ⟨ x s, x u, x ⟩ ) _ _ _ _ <;> simp +decide;
    exact fun b hb₁ hb₂ => ⟨ b.snd.snd, by aesop ⟩;
  -- By separate invariance under updating s and u, K(c,i) is independent of c,i.
  have h_indep : ∀ c₁ c₂ i, ∑ x ∈ Finset.univ.filter (fun x => x s = c₁ ∧ x u = i), G x = ∑ x ∈ Finset.univ.filter (fun x => x s = c₂ ∧ x u = i), G x := by
    intro c₁ c₂ i;
    apply Finset.sum_bij (fun x hx => Function.update x s c₂);
    · grind;
    · simp +contextual [ funext_iff, hsu ];
      intro a₁ ha₁ ha₂ a₂ ha₃ ha₄ h x; specialize h x; by_cases hx : x = s <;> simp_all +decide [ Function.update_apply ] ;
    · simp +decide [ Function.update_apply, hsu ];
      exact fun b hb₁ hb₂ => ⟨ Function.update b s c₁, ⟨ by simp +decide [ hb₁ ], by simp +decide [ hb₂, hsu.symm ] ⟩, by simp +decide [ hb₁, hb₂, hsu.symm ] ⟩;
    · aesop;
  -- By separate invariance under updating s and u, K(c,i) is independent of c,i. Hence, we can factor it out of the sum.
  have h_factor : ∃ K₀ : ℂ, ∀ c i, ∑ x ∈ Finset.univ.filter (fun x => x s = c ∧ x u = i), G x = K₀ := by
    have h_indep_i : ∀ c i₁ i₂, ∑ x ∈ Finset.univ.filter (fun x => x s = c ∧ x u = i₁), G x = ∑ x ∈ Finset.univ.filter (fun x => x s = c ∧ x u = i₂), G x := by
      intro c i₁ i₂;
      apply Finset.sum_bij (fun x hx => Function.update x u i₂);
      · grind;
      · simp +contextual [ Function.update_eq_iff ];
        exact fun a₁ ha₁ ha₂ a₂ ha₃ ha₄ ha₅ => funext fun x => if hx : x = u then hx.symm ▸ by simp +decide [ * ] else ha₅ x hx;
      · intro b hb; use Function.update b u i₁; aesop;
      · grind;
    cases isEmpty_or_nonempty α <;> simp_all +decide [ Finset.sum_const_zero ];
    exact ⟨ ∑ x with x s = Classical.arbitrary α ∧ x u = Classical.arbitrary α, G x, fun c i => h_indep c ( Classical.arbitrary α ) i ▸ h_indep_i ( Classical.arbitrary α ) i ( Classical.arbitrary α ) ⟩;
  obtain ⟨ K₀, hK₀ ⟩ := h_factor; simp_all +decide [ ← Finset.mul_sum _ _ _, ← Finset.sum_mul ] ;

/-! ### Column vanishing -/

/-
Each column u ∈ U vanishes in the expansion.
-/
lemma column_vanish
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (U : Finset V) (hU : U ⊆ Finset.univ.erase s)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C)
    (u : V) (hu : u ∈ U) :
    ∑ x : Coloring V C,
      f_subset w s U x z Λ *
        (w s u (x s) (x u) * W_on ((Finset.univ.erase s).erase u) w hw x) = 0 := by
  by_contra h_nonzero;
  -- Define F and G for the column u.
  set F : C → C → ℂ := fun c i => z c * (∑ d : C, z d * ∑ y ∈ (Finset.univ : Finset C).erase i, Λ.val u i y * w s u d y) * w s u c i
  set G : (V → C) → ℂ := fun x => (∏ v ∈ (U.erase u), R_edge w s v x z Λ) * W_on ((Finset.univ.erase s).erase u) w hw x;
  -- Apply the sum_product_vanish_of_inner_zero lemma to conclude the proof.
  have h_apply : ∑ x : V → C, F (x s) (x u) * G x = 0 := by
    apply sum_product_vanish_of_inner_zero;
    · exact Ne.symm ( Finset.ne_of_mem_erase ( hU hu ) );
    · convert column_inner_sum_vanish w Λ s u z using 1;
    · intro x c; simp +decide [ G, R_edge_update_ne, W_on_update_ne ] ;
      exact Or.inl ( Finset.prod_congr rfl fun v hv => R_edge_update_ne _ _ _ _ ( by have := hU ( Finset.mem_of_mem_erase hv ) ; aesop ) _ _ _ _ );
    · intro x i; simp +decide [ G, R_edge_update_ne, W_on_update_ne ] ;
      exact Or.inl ( Finset.prod_congr rfl fun v hv => R_edge_update_ne w s v u ( by aesop ) x i z Λ );
  refine' h_nonzero ( Eq.trans ( Finset.sum_congr rfl fun x hx => _ ) h_apply );
  unfold f_subset; simp +decide [ mul_assoc, mul_comm, mul_left_comm, Finset.prod_erase_mul _ _ hu ] ;
  rw [ ← Finset.mul_prod_erase _ _ hu ] ; ring!

/-! ### Subset Column Collapse (Theorem 3.1) -/

/-
**Theorem 3.1 (Subset Column Collapse).** For any subset `U ⊆ V \ {s}`,
    expanding `W(x)` on `s` and summing over the unconstrained color space
    collapses all expansion columns terminating inside `U`.
-/
theorem subset_column_collapse
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (U : Finset V) (hU : U ⊆ Finset.univ.erase s)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    ∑ x : Coloring V C,
      f_subset w s U x z Λ * W w hw x =
    ∑ x : Coloring V C,
      f_subset w s U x z Λ *
        ∑ v ∈ (Finset.univ.erase s) \ U,
          w s v (x s) (x v) * W_on ((Finset.univ.erase s).erase v) w hw x := by
  have h_expand : ∀ x : Coloring V C, W w hw x = ∑ v ∈ Finset.univ.erase s, w s v (x s) (x v) * W_on ((Finset.univ.erase s).erase v) w hw x := by
    -- By definition of $W$, we can write it as a sum over all perfect matchings.
    intro x
    apply edge_subgraph_expansion;
  simp +decide only [h_expand];
  have h_split : ∀ v ∈ U, ∑ x : Coloring V C, f_subset w s U x z Λ * w s v (x s) (x v) * W_on ((Finset.univ.erase s).erase v) w hw x = 0 := by
    exact fun v hv => by simpa only [ mul_assoc ] using column_vanish w hw s U hU z Λ v hv;
  have h_split : ∑ x : Coloring V C, f_subset w s U x z Λ * ∑ v ∈ U, w s v (x s) (x v) * W_on ((Finset.univ.erase s).erase v) w hw x = 0 := by
    simp +decide only [Finset.mul_sum _ _ _];
    rw [ Finset.sum_comm ];
    exact Finset.sum_eq_zero fun v hv => by simpa only [ mul_assoc ] using h_split v hv;
  simp_all +decide [ mul_sub, Finset.sum_sdiff ]

/-
**Corollary (Global Star Syzygy).** Choosing `U = V \ {s}` collapses all
    columns, yielding zero.
-/
theorem global_star_syzygy
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    ∑ x : Coloring V C,
      f_subset w s (Finset.univ.erase s) x z Λ * W w hw x = 0 := by
  convert subset_column_collapse w hw s ( Finset.univ.erase s ) _ z Λ using 1;
  · simp +decide;
  · exact Finset.Subset.refl _

/-
**Corollary 3.3 (Conditional Graph Syzygy).** Let `U = N \ D` be the set of
    vertices connected to `s` by at least one non-zero edge weight. Then:
    `∑_x f_{N\D}(x) · W(x) = 0`.
-/
theorem conditional_graph_syzygy
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (z : C → ℂ) (Λ : OrientedChoiceVars V C)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0) :
    ∑ x : Coloring V C,
      f_subset w s (connectedNeighbors w s) x z Λ * W w hw x = 0 := by
  rw [ subset_column_collapse w hw s ( connectedNeighbors w s ) ( connectedNeighbors_subset w s ) z Λ ];
  refine' Finset.sum_eq_zero fun x _ => _;
  rw [ Finset.sum_eq_zero ] <;> simp +contextual [ hloopless ];
  grind +suggestions

end
