/-
  WGraphCalc/AlgebraicSeparation.lean

  Algebraic separation and monochromatic graph structural lemmas from
  Section 4 of "Global Star Syzygies and Structural Rigidity in
  Monochromatic Graphs" (nsyz_pass2a.tex).
-/
import WGraphCalc.StarSyzygy
import Mathlib

-- quiet linter for now
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open Classical
open Finset
open scoped BigOperators
open PerfectMatchingSum

variable {V C : Type*} [DecidableEq V] [Fintype V] [LinearOrder V]
  [DecidableEq C] [Fintype C]

noncomputable section

-- ============================================================================
-- Definitions
-- ============================================================================

/--
The connected neighbors of vertex `s` in graph `G`: vertices `v ≠ s` with
at least one non-zero edge weight `G.w s v a b`. Equivalently, the complement
of `disconnectedVertices G s` within `Finset.univ.erase s`.
-/
def connectedNeighbors {R : Type*} [CommRing R] (G : VCGraph V C R) (s : V) : Finset V :=
  (Finset.univ.erase s) \ disconnectedVertices G s

-- old def
noncomputable def nonEmptyNeighbors {R : Type*} [CommRing R]
    (G : VCGraph V C R) (s : V) : Finset V :=
  (Finset.univ.erase s) \ disconnectedVertices G s

/-- A monochromatic coloring: every vertex receives color `c`. -/
def monoColoring (c : C) : V → C := fun _ => c

/-- The monochromatic coloring is monochrome. -/
lemma monochrome_monoColoring (c : C) : Monochrome (monoColoring (V := V) c) :=
  ⟨c, fun _ => rfl⟩

/-
Membership characterization for `connectedNeighbors`:
`v ∈ connectedNeighbors G s ↔ v ≠ s ∧ ∃ a b, G.w s v a b ≠ 0`.
-/
lemma mem_connectedNeighbors_iff {R : Type*} [CommRing R] [Nontrivial R]
    (G : VCGraph V C R) (s v : V) :
    v ∈ connectedNeighbors G s ↔ v ≠ s ∧ ∃ a b : C, G.w s v a b ≠ 0 := by
  unfold connectedNeighbors;
  unfold disconnectedVertices; simp +contextual [ Classical.not_forall ] ;

/-- `connectedNeighbors G s ⊆ Finset.univ.erase s`. -/
lemma connectedNeighbors_subset {R : Type*} [CommRing R]
    (G : VCGraph V C R) (s : V) :
    connectedNeighbors G s ⊆ Finset.univ.erase s :=
  Finset.sdiff_subset

/-- `connectedNeighbors G s` equals the `U` used in `conditional_graph_syzygy`. -/
lemma connectedNeighbors_eq_sdiff {R : Type*} [CommRing R]
    (G : VCGraph V C R) (s : V) :
    connectedNeighbors G s = (Finset.univ.erase s) \ disconnectedVertices G s :=
  rfl

/--
The P-edge: the linear functional
`P_{s,v}(z, d) = ∑_m z_m · ι(w(s, v, m, d))`.
-/
noncomputable def P_edge {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S) (s v : V) (z : C → S) (d : C) : S :=
  ∑ m : C, z m * ι (G.w s v m d)

/--
An edge `(u, v)` is endpoint-pure for color `c` if `w(u, v, m, y) = 0`
for all `m` and all `y ≠ c`.
-/
def IsEndpointPure {R : Type*} [CommRing R]
    (G : VCGraph V C R) (u v : V) (c : C) : Prop :=
  ∀ y : C, y ≠ c → ∀ m : C, G.w u v m y = 0

/--
The f_mono_eval: the subset test function evaluated at the monochromatic
coloring for color `c`, restricted to connected neighbors of `s`.
-/
noncomputable def f_mono_eval {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (c : C) : S :=
  subsetTestFn G ι vars s (connectedNeighbors G s) (monoColoring c)

/-
============================================================================
Lemma 4.2: Non-zero incident monochrome edge
============================================================================

For any vertex `u` and color `c` in a monochromatic graph, there exists
a vertex `v ≠ u` with `w(u, v, c, c) ≠ 0`.

The proof uses `W(monoColoring c) = 1 ≠ 0`, which means some perfect matching
has a nonzero weight product. Since perfect matchings have no self-loops
(`¬ e.IsDiag`), vertex `u` is paired with a distinct vertex `v ≠ u`,
and `w(u, v, c, c) ≠ 0` because the product is nonzero.
-/
lemma nonzero_incident_monochrome_edge {R : Type*} [CommRing R] [Nontrivial R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (u : V) (c : C) :
    ∃ v : V, v ≠ u ∧ G.w u v c c ≠ 0 := by
  have h_edge : ∑ v ∈ Finset.univ.erase u, G.w u v c c * W G ((Finset.univ.erase u).erase v) (monoColoring c) = 1 := by
    convert h_mono.1 ( monoColoring c ) _ using 1;
    · convert W_expand G ( monoColoring c ) u |> Eq.symm using 1;
    · exact monochrome_monoColoring c;
  contrapose! h_edge;
  rw [ Finset.sum_eq_zero ] <;> aesop

/-
============================================================================
Lemma 4.3: Impossibility of a single non-empty neighbor
============================================================================

**Impossibility of a Single Non-Empty Neighbor (Lemma 4.2).**
In a monochromatic graph with `|C| > 1` and `|V| ≥ 4`, no vertex can have
fewer than two non-empty neighbors: `|N \ D| ≥ 2`.

*Proof idea.* Assume `s` has exactly one non-empty neighbor `v`. Then every
perfect matching must use the edge `(s, v)`, so `W(x)` factors as
`w(s, v, x(s), x(v)) · W(V \ {s, v}, x)`. Choosing a bi-color state
`x(s) = x(v) = c`, `x(u) = d` for `u ∉ {s, v}` with `c ≠ d` yields
`W(x) ≠ 0` for a multicolor coloring, contradicting monochromaticity.

If s has at most one non-empty neighbor v, then W(x) = w(s,v,x(s),x(v)) · W(V\{s,v}, x)
-/
lemma W_factor_single_neighbor
    [LinearOrder V] {R : Type*} [CommRing R]
    (G : VCGraph V C R) (s v : V) (hsv : s ≠ v)
    (h_disc : ∀ u : V, u ≠ s → u ≠ v → ∀ a b : C, G.w s u a b = 0)
    (x : V → C) :
    W G Finset.univ x = G.w s v (x s) (x v) * W G ((Finset.univ.erase s).erase v) x := by
  have h_expand : ∑ u ∈ Finset.univ.erase s, G.w s u (x s) (x u) * W G ((Finset.univ.erase s).erase u) x = G.w s v (x s) (x v) * W G ((Finset.univ.erase s).erase v) x := by
    rw [ Finset.sum_eq_single v ] <;> aesop;
  rw [ ← h_expand, W_expand ]

/-
In a monochromatic graph, s has at least one non-empty neighbor.
-/
lemma nonEmptyNeighbors_nonempty {R : Type*} [CommRing R] [Nontrivial R]
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    [Nonempty C] (s : V) :
    (nonEmptyNeighbors G s).Nonempty := by
  obtain ⟨c⟩ : Nonempty C := by infer_instance;
  obtain ⟨ v, hv₁, hv₂ ⟩ := nonzero_incident_monochrome_edge G hG s c;
  refine' ⟨ v, _ ⟩;
  exact Finset.mem_sdiff.mpr ⟨ Finset.mem_erase_of_ne_of_mem hv₁ ( Finset.mem_univ _ ), fun h => hv₂ ( Finset.mem_filter.mp h |>.2 c c ) ⟩

/-
If two colorings agree on a vertex set U, then W G U gives the same result.
-/
lemma W_congr_coloring [LinearOrder V] {R : Type*} [CommRing R]
    (G : VCGraph V C R) (U : Finset V) (x y : V → C)
    (h : ∀ v ∈ U, x v = y v) :
    W G U x = W G U y := by
  refine' Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => _;
  -- Since $e \in PM U$, we know that both endpoints of $e$ are in $U$.
  have heU : ∀ v ∈ e, v ∈ U := by
    exact ( Finset.mem_filter.mp hM ).2.2.1 e he;
  exact evalEdge_congr G e x y fun v a => h v (heU v a)

/-
In a monochromatic graph where s has a single non-empty neighbor v,
   the residual matching amplitude W(V\{s,v}, c,...,c) is nonzero
   for any monochrome color c, provided w(s,v,c,c) ≠ 0.
-/
lemma W_residual_monochrome_ne_zero [LinearOrder V] {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    (s v : V) (hsv : s ≠ v) (c : C)
    (h_disc : ∀ u : V, u ≠ s → u ≠ v → ∀ a b : C, G.w s u a b = 0) :
    W G ((Finset.univ.erase s).erase v) (fun _ => c) ≠ 0 := by
  have hW_c : W G Finset.univ (fun _ => c) = G.w s v c c * W G ((Finset.univ.erase s).erase v) (fun _ => c) := by
    convert W_factor_single_neighbor G s v hsv h_disc _;
  have := hG.1 ( fun _ => c ) ⟨ c, fun _ => rfl ⟩ ; aesop;

theorem no_single_nonEmpty_neighbor {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    (hC : Fintype.card C > 1) (hV : Fintype.card V ≥ 4)
    (s : V) :
    (nonEmptyNeighbors G s).card ≥ 2 := by
  by_contra h_contra;
  -- Since hC > 1 implies Nonempty C, by nonEmptyNeighbors_nonempty the set is nonempty. So card ≥ 1, combined with card < 2 gives card = 1. Extract the unique element v using Finset.card_eq_one.
  obtain ⟨v, hv⟩ : ∃! v : V, v ∈ nonEmptyNeighbors G s := by
    have h_nonempty : (nonEmptyNeighbors G s).Nonempty := by
      have h_nonempty : Nonempty C := by
        exact Fintype.card_pos_iff.mp ( pos_of_gt hC );
      grind +suggestions;
    exact Finset.card_eq_one.mp ( le_antisymm ( not_lt.mp h_contra ) ( Finset.card_pos.mpr h_nonempty ) ) |> fun ⟨ v, hv ⟩ => ⟨ v, by aesop ⟩;
  -- From card = 1, every u ∈ univ.erase s with u ≠ v is in disconnectedVertices, i.e., ∀ a b, G.w s u a b = 0. This gives h_disc : ∀ u, u ≠ s → u ≠ v → ∀ a b, G.w s u a b = 0.
  have h_disc : ∀ u : V, u ≠ s → u ≠ v → ∀ a b : C, G.w s u a b = 0 := by
    unfold nonEmptyNeighbors at hv;
    simp_all +decide [ disconnectedVertices ];
    exact fun u hu huv a b => Classical.not_not.1 fun h => huv <| hv.2 u hu a b h;
  -- Introduce LinearOrder V via `letI : LinearOrder V := linearOrderOfSTO WellOrderingRel`.
  letI : LinearOrder V := linearOrderOfSTO WellOrderingRel;
  -- Pick c, d with c ≠ d (from hC > 1). Define bicolor coloring x := Function.update (Function.update (fun _ => d) s c) v c.
  obtain ⟨c, d, hcd⟩ : ∃ c d : C, c ≠ d := by
    exact Fintype.one_lt_card_iff.1 hC
  set x : V → C := Function.update (Function.update (fun _ => d) s c) v c;
  -- x is Multicolor because |V| ≥ 4 means there exists u ∉ {s,v}, and x u = d while x s = c ≠ d.
  have hx_multicolor : Multicolor x := by
    rintro ⟨ e, he ⟩;
    have := he s; have := he v; simp +decide [ x ] at *;
    have := he ( Classical.choose ( Finset.exists_mem_ne ( show 1 < Finset.card ( Finset.univ.erase s ) from by rw [ Finset.card_erase_of_mem ( Finset.mem_univ s ), Finset.card_univ ] ; omega ) v ) ) ; simp +decide [ Function.update_apply, Classical.choose_spec ( Finset.exists_mem_ne ( show 1 < Finset.card ( Finset.univ.erase s ) from by rw [ Finset.card_erase_of_mem ( Finset.mem_univ s ), Finset.card_univ ] ; omega ) v ) ] at this;
    grind +ring;
  -- By W_factor_single_neighbor, W(x) = w(s,v,x(s),x(v)) * W(V\{s,v}, x). Now x(s) = c, x(v) = c, so the first factor is w(s,v,c,c). For the second factor, on V\{s,v}, x agrees with (fun _ => d), so by W_congr_coloring, W(V\{s,v}, x) = W(V\{s,v}, fun _ => d). By W_residual_monochrome_ne_zero (applied with color d), this is nonzero. Also w(s,v,c,c) ≠ 0 (from nonzero_incident_monochrome_edge or from the factored monochrome identity).
  have hWx : W G Finset.univ x = G.w s v c c * W G ((Finset.univ.erase s).erase v) (fun _ => d) := by
    convert W_factor_single_neighbor G s v _ h_disc x using 1;
    · simp +zetaDelta at *;
      simp +decide [ Function.update_apply, hv.1 ];
      exact Or.inl ( W_congr_coloring G _ _ _ fun u hu => by aesop );
    · rintro rfl; simp_all +decide [ nonEmptyNeighbors ];
  -- Since $G$ is monochrome, $w(s,v,c,c) \neq 0$.
  have hw_ne_zero : G.w s v c c ≠ 0 := by
    have := hG.1 ( fun _ => c ) ; simp_all +decide [ W ] ;
    have hWx_nonzero : ∑ M ∈ PM Finset.univ, ∏ e ∈ M, evalEdge G (fun _ => c) e = G.w s v c c * ∑ M ∈ PM ((Finset.univ.erase s).erase v), ∏ e ∈ M, evalEdge G (fun _ => c) e := by
      convert W_factor_single_neighbor G s v _ _ ( fun _ => c ) using 1;
      · exact fun h => by subst h; exact absurd hv.1 ( by simp +decide [ nonEmptyNeighbors ] ) ;
      · exact h_disc;
    intro h; simp_all +decide ;
    exact this ⟨ c, fun _ => rfl ⟩;
  -- Since $G$ is monochrome, $W(V\{s,v}, fun _ => d) \neq 0$.
  have hW_res_ne_zero : W G ((Finset.univ.erase s).erase v) (fun _ => d) ≠ 0 := by
    apply W_residual_monochrome_ne_zero G hG s v (by
    rintro rfl; simp_all +decide [ nonEmptyNeighbors ]) d h_disc;
  exact absurd ( hG.2 x hx_multicolor ) ( by rw [ hWx ] ; exact mul_ne_zero hw_ne_zero hW_res_ne_zero )

-- ============================================================================
-- Theorem 4.4: Algebraic Separation
-- ============================================================================

/-! #### Step 1: Sum of f_mono_eval is zero -/

/-
The sum of `f_mono_eval` over all colors is zero, as a consequence of
the conditional graph syzygy and the monochromatic property.
-/
lemma sum_mono_eval_zero {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S)
    (h_mono : IsMonochromaticGraph G)
    (s : V) (vars : SyzygyVars V C S) :
    ∑ c : C, f_mono_eval G ι vars s c = 0 := by
  convert conditional_graph_syzygy G ι vars s using 1;
  unfold f_mono_eval subsetTestFn;
  rw [ ← Finset.sum_subset ( Finset.subset_univ ( Finset.image ( fun c => monoColoring c ) Finset.univ ) ) ];
  · rw [ Finset.sum_image ];
    · refine' Finset.sum_congr rfl fun c _ => _;
      rw [ h_mono.1 _ ( monochrome_monoColoring c ) ] ; simp +decide [ connectedNeighbors_eq_sdiff ];
    · intro c hc d hd hcd; replace hcd := congr_fun hcd s; aesop;
  · intro x hx hx'; have := h_mono.2 x; simp_all +decide [ IsMonochromaticGraph ] ;
    rw [ h_mono.2 x ];
    · simp +decide [ ι.map_zero ];
    · exact fun ⟨ c, hc ⟩ => hx' c <| funext fun v => hc v ▸ rfl

/-! #### Step 2: Delta Lambda construction -/

/-- The deltaLambda syzygy variables: specializes the λ variables to select
a single target color `σ(v)` for each vertex `v`, relative to anchor color `c`.
The `z` component is passed through as given.

This corresponds to `deltaLambda c σ` in the old project, which was an
`OrientedChoiceVars V C`. In the new framework, the choice variables
(`lam`) and global anchor variables (`z`) are bundled into `SyzygyVars`,
so this definition also takes `z` as a parameter. -/
def deltaLambdaVars {S : Type*} [CommRing S]
    (z : C → S) (c : C) (σ : V → C) : SyzygyVars V C S where
  z := z
  lam v a b :=
    if a = c ∧ b = σ v ∧ b ≠ c then 1
    else if b = c ∧ a = σ v ∧ a ≠ c then -1
    else 0
  lam_antisymm v a b := by
    split_ifs <;> simp_all <;> ring
  lam_diag v a := by
    split_ifs with h1 <;> simp_all
    exact absurd h1.1 h1.2.2

/-
When evaluated at the deltaLambda variables with monochromatic coloring `c`,
the extended R-edge at vertex `v` reduces to `P_edge` at color `σ(v)`.

This corresponds to `R_edge_deltaLambda` in the old project:
`R_edge w s v (monoColoring c) z (deltaLambda c σ) = P_edge w s v z (σ v)`.
-/
lemma extendedR_deltaLambda {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S) (s v : V) (c : C) (σ : V → C)
    (hσ : σ v ≠ c) (z : C → S) :
    extendedR G ι (deltaLambdaVars z c σ) s v (monoColoring c) =
      P_edge G ι s v z (σ v) := by
  unfold P_edge;
  unfold deltaLambdaVars; simp +decide [ hσ, monoColoring ] ;
  unfold extendedR; simp +decide [ hσ, monoColoring ] ;
  exact Finset.sum_congr rfl fun _ _ => by rw [ Finset.sum_eq_single ( σ v ) ] <;> aesop;

/-
`f_mono_eval` at deltaLambda variables factors as
`z_c · ∏_{v ∈ S} P_edge(v, σ(v))`.
-/
lemma f_mono_eval_deltaLambda {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S) (s : V) (c : C)
    (σ : V → C) (hσ : ∀ v ∈ connectedNeighbors G s, σ v ≠ c)
    (z : C → S) :
    f_mono_eval G ι (deltaLambdaVars z c σ) s c =
      z c * ∏ v ∈ connectedNeighbors G s, P_edge G ι s v z (σ v) := by
  exact congr_arg _ ( Finset.prod_congr rfl fun v hv => extendedR_deltaLambda G ι s v c σ ( hσ v hv ) z )

/-
For `d ≠ c`, `f_mono_eval` at color `d` with deltaLambda for `c`
vanishes when `σ` is mixed (takes 2+ distinct values on connected neighbors).
-/
lemma f_mono_eval_deltaLambda_other_zero {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S) (s : V) (c d : C)
    (σ : V → C) (hdc : d ≠ c)
    (hσ_mixed : ∃ v₁ ∈ connectedNeighbors G s, ∃ v₂ ∈ connectedNeighbors G s,
      σ v₁ ≠ σ v₂)
    (hσ : ∀ v ∈ connectedNeighbors G s, σ v ≠ c)
    (z : C → S) :
    f_mono_eval G ι (deltaLambdaVars z c σ) s d = 0 := by
  obtain ⟨ v₁, hv₁, v₂, hv₂, hne ⟩ := hσ_mixed;
  -- Since there exists a v in connectedNeighbors G s where σ v is not d, we can use this to show that the product is zero.
  have h_prod_zero : ∃ v ∈ connectedNeighbors G s, extendedR G ι (deltaLambdaVars z c σ) s v (monoColoring d) = 0 := by
    by_cases h_cases : σ v₁ = d ∧ σ v₂ = d;
    · grind;
    · by_cases h_cases : σ v₁ = d;
      · use v₂;
        unfold extendedR deltaLambdaVars; simp +decide [ h_cases, hσ v₂ hv₂ ] ;
        simp_all +decide [ monoColoring ];
      · use v₁;
        simp_all +decide [ extendedR, deltaLambdaVars ] ;
        simp +decide [ monoColoring, h_cases, hdc ];
        exact Finset.sum_eq_zero fun x hx => by rw [ Finset.sum_eq_zero fun y hy => by aesop ] ; ring;
  obtain ⟨ v, hv₁, hv₂ ⟩ := h_prod_zero; simp_all +decide [ f_mono_eval, subsetTestFn ] ;
  exact mul_eq_zero_of_right _ ( Finset.prod_eq_zero hv₁ hv₂ )

/-! #### Step 3: Product is zero for mixed σ -/

/-
For any mixed `σ : V → C \ {c}`, the product `z_c · ∏ P_edge` is zero
for all `z`, as derived from the mono-eval identity.

The proof specializes `sum_mono_eval_zero` to `deltaLambdaVars z c σ`,
uses `f_mono_eval_deltaLambda` to rewrite the `c`-term, and
`f_mono_eval_deltaLambda_other_zero` to kill all other terms.
-/
lemma prod_P_zero_for_mixed_sigma {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S)
    (h_mono : IsMonochromaticGraph G)
    (s : V) (c : C) (σ : V → C)
    (hσ : ∀ v ∈ connectedNeighbors G s, σ v ≠ c)
    (hσ_mixed : ∃ v₁ ∈ connectedNeighbors G s, ∃ v₂ ∈ connectedNeighbors G s,
      σ v₁ ≠ σ v₂) :
    ∀ z : C → S,
      z c * ∏ v ∈ connectedNeighbors G s, P_edge G ι s v z (σ v) = 0 := by
  intro z
  have := sum_mono_eval_zero G ι h_mono s (deltaLambdaVars z c σ);
  rw [ Finset.sum_eq_single c ] at this;
  · rwa [ f_mono_eval_deltaLambda G ι s c σ hσ z ] at this;
  · exact fun d _ hd => f_mono_eval_deltaLambda_other_zero G ι s c d σ hd hσ_mixed hσ z;
  · exact fun h => False.elim <| h <| Finset.mem_univ c

/-! #### Step 3b: Avoiding finitely many linear kernels -/

/-- If `z_c · ∏_{v ∈ T} L_v(z) = 0` for all `z : C → S`, where each `L_v` is a
nonzero linear functional (has some nonzero coefficient), then contradiction.

This is a standalone algebraic lemma using the coset cover argument:
a finite-dimensional vector space over an infinite field cannot be covered by
finitely many proper subspaces.

This corresponds to `prod_linear_ne_zero_of_all_nonzero` in the old project.
The proof constructs hyperplane subspaces `ker(z_c)` and `ker(L_v)`, shows
each is proper (using the nonzero-coefficient witnesses), and applies
a covering argument to find a `z` avoiding all kernels,
contradicting the vanishing hypothesis. -/
lemma prod_linear_ne_zero_of_all_nonzero {S : Type*} [CommRing S] [NoZeroDivisors S]
    (T : Finset V) (a : V → C → S) (c : C)
    (h_nonzero : ∀ v ∈ T, ∃ m : C, a v m ≠ 0)
    (h_prod_zero : ∀ z : C → S,
      z c * ∏ v ∈ T, (∑ m : C, z m * a v m) = 0) :
    False := by
  sorry


/-! #### Step 4: Existence of endpoint-pure vertex -/

/-- For each color `c`, there exists a connected neighbor `v₀ ≠ s` such that
the edge `(s, v₀)` is endpoint-pure for `c`:
`w(s, v₀, m, y) = 0` for all `m` and all `y ≠ c`.

The `v ≠ s` condition is guaranteed because `connectedNeighbors G s ⊆ univ.erase s`.

This corresponds to `endpoint_pure_vertex_exists` in the old project.
The proof goes by contradiction: if no such vertex exists, each connected
neighbor `v` has a witness color `y_of(v) ≠ c` with some nonzero weight.
Case analysis on whether `y_of` is mixed or constant, combined with
`prod_P_zero_for_mixed_sigma` and `prod_linear_ne_zero_of_all_nonzero`,
yields a contradiction. -/
lemma endpoint_pure_vertex_exists {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [NoZeroDivisors S]
    (G : VCGraph V C R) (ι : R →+* S)
    (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C) :
    ∃ v ∈ connectedNeighbors G s, v ≠ s ∧
      ∀ (y : C), y ≠ c → ∀ (m : C), G.w s v m y = 0 := by
  sorry

/-! #### Main theorem -/

/-- **Algebraic Separation Theorem (Theorem 4.4).**
For a monochromatic graph with `|C| > 2` and `|V| ≥ 4`, the subset test
function evaluated at any monochromatic coloring with any syzygy variables
is identically zero.

This corresponds to `algebraic_separation` in the old project.
The proof uses `endpoint_pure_vertex_exists` to find a connected neighbor
`v₀` with an endpoint-pure edge for color `c`. The R-edge factor at `v₀`
then vanishes because all weights `w(s, v₀, d, y) = 0` for `y ≠ c`, making
the product in `f_mono_eval` zero. -/
theorem algebraic_separation {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [NoZeroDivisors S]
    (G : VCGraph V C R) (ι : R →+* S)
    (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C)
    (vars : SyzygyVars V C S) :
    f_mono_eval G ι vars s c = 0 := by
  sorry

end
