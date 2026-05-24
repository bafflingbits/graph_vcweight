/-
  WGraphCalc/AlgebraicSeparation.lean

  Algebraic separation and monochromatic graph structural lemmas from
  Section 4 of "Global Star Syzygies and Structural Rigidity in
  Monochromatic Graphs" (nsyz_pass2a.tex).

  Solution found by Aristotle reverses the argument and proves an endpoint pure
    edge exists -> therefore the separation is true. This is actually closer to
    how I originally came across the result, but is not as convenient as having
    the result packaged as some linear factor = 0 as a polynomial identity.

  prod_linear_ne_zero_of_all_nonzero
    implemented with S infinite, and internally uses MvPolynomial.
    Aristotle also supplied three algebra helpers for use with this.
-/
import WGraphCalc.StarSyzygy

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

/-- A monochromatic coloring: every vertex receives color `c`. -/
def monoColoring (c : C) : V → C := fun _ => c

omit [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C] in
/-- The monochromatic coloring is monochrome. -/
lemma monochrome_monoColoring (c : C) : Monochrome (monoColoring (V := V) c) :=
  ⟨c, fun _ => rfl⟩

/-
Membership characterization for `connectedNeighbors`:
`v ∈ connectedNeighbors G s ↔ v ≠ s ∧ ∃ a b, G.w s v a b ≠ 0`.
-/
omit [LinearOrder V] [DecidableEq C] in
lemma mem_connectedNeighbors_iff {R : Type*} [CommRing R]
    (G : VCGraph V C R) (s v : V) :
    v ∈ connectedNeighbors G s ↔ v ≠ s ∧ ∃ a b : C, G.w s v a b ≠ 0 := by
  unfold connectedNeighbors;
  unfold disconnectedVertices; simp +contextual [ Classical.not_forall ] ;

omit [LinearOrder V] [DecidableEq C] in
/-- `connectedNeighbors G s ⊆ Finset.univ.erase s`. -/
lemma connectedNeighbors_subset {R : Type*} [CommRing R]
    (G : VCGraph V C R) (s : V) :
    connectedNeighbors G s ⊆ Finset.univ.erase s :=
  Finset.sdiff_subset

omit [LinearOrder V] [DecidableEq C] in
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
-/
omit [LinearOrder V] [DecidableEq C] [Fintype C] in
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

Every vertex in a monochromatic graph with `|C| > 1` and `|V| ≥ 4` has
at least two connected neighbors.
-/
set_option maxHeartbeats 800000 in
omit [LinearOrder V] [DecidableEq C] in
lemma no_degree_one_vertex {R : Type*} [CommRing R] [Nontrivial R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 1) (hV : Fintype.card V ≥ 4)
    (s : V) :
    (connectedNeighbors G s).card ≥ 2 := by
  by_contra h1;
  -- Case 1: connectedNeighbors G s = ∅
  by_cases h_empty : connectedNeighbors G s = ∅;
  · have := nonzero_incident_monochrome_edge G h_mono s ( Classical.choose ( Finset.card_pos.mp ( pos_of_gt hC ) ) ) ; simp_all +decide
    obtain ⟨ v, hv₁, hv₂ ⟩ := this; replace h_empty := Finset.ext_iff.mp h_empty v; simp_all +decide [ connectedNeighbors ] ;
    unfold disconnectedVertices at h_empty; aesop;
  · -- Case 2: connectedNeighbors G s = {v} (singleton)
    obtain ⟨v, hv⟩ : ∃ v : V, connectedNeighbors G s = {v} := by
      exact Finset.card_eq_one.mp ( le_antisymm ( not_lt.mp h1 ) ( Finset.card_pos.mpr ( Finset.nonempty_of_ne_empty h_empty ) ) );
    -- Since $|V| \geq 4$ and $|C| > 1$, choose $c \neq d$ in $C$ and $u \in V$ with $u \neq s$, $u \neq v$.
    obtain ⟨c, d, hc⟩ : ∃ c d : C, c ≠ d := by
      exact Fintype.one_lt_card_iff.1 hC
    obtain ⟨u, hu⟩ : ∃ u : V, u ≠ s ∧ u ≠ v := by
      exact Exists.imp ( by aesop ) ( Finset.exists_mem_ne ( show 1 < Finset.card ( Finset.erase Finset.univ s ) from by rw [ Finset.card_erase_of_mem ( Finset.mem_univ s ), Finset.card_univ ] ; omega ) v );
    have h_w_sv_cc : G.w s v c c * W G ((Finset.univ.erase s).erase v) (monoColoring c) = 1 := by
      have h_w_sv_cc : W G Finset.univ (monoColoring c) = 1 := by
        exact h_mono.1 _ ⟨ c, fun _ => rfl ⟩;
      rw [ ← h_w_sv_cc, W_expand ];
      rw [ Finset.sum_eq_single v ] <;> simp_all +decide [ connectedNeighbors ];
      congr! 1;
      · intro b hb hb'; replace hv := Finset.ext_iff.mp hv b; simp_all +decide [ Finset.mem_sdiff, Finset.mem_singleton ] ;
        unfold disconnectedVertices at hv; aesop;
      · replace hv := Finset.ext_iff.mp hv v; aesop;
    have h_w_sv_dd : G.w s v d d * W G ((Finset.univ.erase s).erase v) (monoColoring d) = 1 := by
      have h_w_sv_dd : W G Finset.univ (monoColoring d) = 1 := by
        exact h_mono.1 _ ⟨ d, fun _ => rfl ⟩;
      rw [ ← h_w_sv_dd, W_expand ];
      rw [ Finset.sum_eq_single v ] <;> simp_all +decide [ monoColoring ];
      congr! 1;
      · intro b hb hb'; replace hv := Finset.ext_iff.mp hv b; simp_all +decide [ connectedNeighbors ] ;
        replace hv := Finset.ext_iff.mp hv b; simp_all +decide [ disconnectedVertices ] ;
      · intro hv_eq_s
        simp [hv_eq_s, connectedNeighbors] at hv;
        grind;
    -- Define coloring x where x(s) = x(v) = c, x(u) = d (and all others = d).
    set x : V → C := fun w => if w = s ∨ w = v then c else d;
    have h_W_x : W G Finset.univ x = G.w s v c c * W G ((Finset.univ.erase s).erase v) (monoColoring d) := by
      have h_W_x : W G Finset.univ x = ∑ w ∈ Finset.univ.erase s, G.w s w (x s) (x w) * W G ((Finset.univ.erase s).erase w) x := by
        grind +suggestions;
      rw [ h_W_x, Finset.sum_eq_single v ] <;> simp_all +decide [ connectedNeighbors ];
      · congr! 1;
        · grind;
        · refine' Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => _;
          unfold evalEdge; simp +decide [ monoColoring ] ;
          rcases e with ⟨ u, v ⟩ ; simp +decide [ x ] ;
          replace hv := Finset.ext_iff.mp hv; have := hv u; have := hv v; simp_all +decide [ PM ] ;
          have := hM.2.1 _ he; simp_all +decide [ Finset.subset_iff ] ;
      · intro w hw₁ hw₂; replace hv := Finset.ext_iff.mp hv w; simp_all +decide [ Finset.mem_sdiff, Finset.mem_singleton ] ;
        unfold disconnectedVertices at hv; aesop;
      · replace hv := Finset.ext_iff.mp hv s; aesop;
    have h_W_x_zero : W G Finset.univ x = 0 := by
      apply h_mono.right;
      rintro ⟨ e, he ⟩;
      have := he s; have := he v; have := he u; aesop;
    have h_w_sv_cc_ne_zero : G.w s v c c ≠ 0 := by
      exact fun h => by simp +decide [ h ] at h_w_sv_cc;
    have h_W_dd_ne_zero : W G ((Finset.univ.erase s).erase v) (monoColoring d) ≠ 0 := by
      exact fun h => by simp +decide [ h ] at h_w_sv_dd;
    exact absurd h_W_x_zero (by
    grobner)

-- ============================================================================
-- Theorem 4.4: Algebraic Separation
-- ============================================================================

/-! #### Step 1: Sum of f_mono_eval is zero -/

/-
The sum of `f_mono_eval` over all colors is zero, as a consequence of
the conditional graph syzygy and the monochromatic property.
-/
omit [LinearOrder V] in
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

/--
The deltaLambda syzygy variables: specializes the λ variables to select
a single target color `σ(v)` for each vertex `v`, relative to anchor color `c`.
The `z` component is passed through as given.
-/
def deltaLambdaVars {S : Type*} [CommRing S]
    (z : C → S) (c : C) (σ : V → C) : SyzygyVars V C S where
  z := z
  lam v a b :=
    if a = c ∧ b = σ v ∧ b ≠ c then 1
    else if b = c ∧ a = σ v ∧ a ≠ c then -1
    else 0
  lam_antisymm v a b := by
    split_ifs <;> simp_all
  lam_diag v a := by
    split_ifs with h1 <;> simp_all
    exact absurd h1.1 h1.2.2

/-
When evaluated at the deltaLambda variables with monochromatic coloring `c`,
the extended R-edge at vertex `v` reduces to `P_edge` at color `σ(v)`.
-/
omit [DecidableEq V] [Fintype V] [LinearOrder V] in
lemma extendedR_deltaLambda {R S : Type*} [CommRing R] [CommRing S]
    (G : VCGraph V C R) (ι : R →+* S) (s v : V) (c : C) (σ : V → C)
    (hσ : σ v ≠ c) (z : C → S) :
    extendedR G ι (deltaLambdaVars z c σ) s v (monoColoring c) =
      P_edge G ι s v z (σ v) := by
  unfold P_edge;
  unfold deltaLambdaVars; simp +decide ;
  unfold extendedR; simp +decide [ monoColoring ] ;
  exact Finset.sum_congr rfl fun _ _ => by rw [ Finset.sum_eq_single ( σ v ) ] <;> aesop;

/-
`f_mono_eval` at deltaLambda variables factors as
`z_c · ∏_{v ∈ S} P_edge(v, σ(v))`.
-/
omit [LinearOrder V] in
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
omit [LinearOrder V] in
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
        unfold extendedR deltaLambdaVars; simp +decide ;
        simp_all +decide [ monoColoring ];
      · use v₁;
        simp_all +decide [ extendedR, deltaLambdaVars ] ;
        simp +decide [ monoColoring, hdc ];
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
omit [LinearOrder V] in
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

/-
If `z_c · ∏_{v ∈ T} L_v(z) = 0` for all `z : C → S`, where each `L_v` is a
nonzero linear functional (has some nonzero coefficient), then contradiction.

This is a standalone algebraic lemma using the coset cover argument:
a finite-dimensional vector space over an infinite field cannot be covered by
finitely many proper subspaces.

The proof constructs hyperplane subspaces `ker(z_c)` and `ker(L_v)`, shows
each is proper (using the nonzero-coefficient witnesses), and applies
a covering argument to find a `z` avoiding all kernels,
contradicting the vanishing hypothesis.
-/
omit [DecidableEq V] [Fintype V] [LinearOrder V] in
lemma prod_linear_ne_zero_of_all_nonzero {S : Type*} [Field S] [Infinite S]
    (T : Finset V) (a : V → C → S) (c : C)
    (h_nonzero : ∀ v ∈ T, ∃ m : C, a v m ≠ 0)
    (h_prod_zero : ∀ z : C → S,
      z c * ∏ v ∈ T, (∑ m : C, z m * a v m) = 0) :
    False := by
  -- Consider the polynomial $P(z) = z_c \prod_{v \in T} \sum_{m \in C} z_m a_v m$.
  set P : MvPolynomial C S := MvPolynomial.X c * ∏ v ∈ T, ∑ m ∈ Finset.univ, MvPolynomial.X m * MvPolynomial.C (a v m);
  -- Since $P$ is a polynomial and $P(z) = 0$ for all $z$, $P$ must be the zero polynomial.
  have hP_zero : P = 0 := by
    refine' MvPolynomial.funext fun z => _;
    simp +decide [ P, h_prod_zero ];
  simp +zetaDelta at *;
  rw [ Finset.prod_eq_zero_iff ] at hP_zero;
  obtain ⟨ v, hv, hv' ⟩ := hP_zero; specialize h_nonzero v hv; obtain ⟨ m, hm ⟩ := h_nonzero; replace hv' := congr_arg ( MvPolynomial.eval ( fun i => if i = m then 1 else 0 ) ) hv'; simp_all +decide ;

/--
Ring Helper: FractionRing (Polynomial R) is an infinite field when R is a nontrivial domain.
-/
instance fractionRingPolyInfinite {R : Type*} [CommRing R] [IsDomain R] [Nontrivial R] :
    Infinite (FractionRing (Polynomial R)) := by
  haveI : Infinite (Polynomial R) := by
    apply Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial R) ^ n)
    intro m n h
    have := congr_arg Polynomial.natDegree h
    simp [] at this
    exact this
  exact Infinite.of_injective
    (algebraMap (Polynomial R) (FractionRing (Polynomial R)))
    (IsFractionRing.injective _ _)

/--
Ring Helper: The canonical ring homomorphism from R to FractionRing (Polynomial R),
composed from Polynomial.C and the localization map.
-/
def toFracPolyHom (R : Type*) [CommRing R] [IsDomain R] : R →+* FractionRing (Polynomial R) :=
  (algebraMap (Polynomial R) (FractionRing (Polynomial R))).comp Polynomial.C

/--
Ring Helper: Proves that the canonical homomorphism `toFracPolyHom R` is injective.
This guarantees that if an evaluated weight maps to `0` in the infinite fraction ring,
the original edge weight must be exactly `0` in the base ring `R`.
-/
lemma toFracPolyHom_injective {R : Type*} [CommRing R] [IsDomain R] :
    Function.Injective (toFracPolyHom R) := by
  exact ( IsFractionRing.injective ( Polynomial R ) ( FractionRing ( Polynomial R ) ) ) |> ( fun h => h.comp ( Polynomial.C_injective ) )

/-
The mixed-sigma contradiction: if σ is mixed (takes 2+ values on connected
neighbors), avoids c, and each vertex has a nonzero weight witness, then
we get a contradiction using the monochromatic property.

This combines `prod_P_zero_for_mixed_sigma` and `prod_linear_ne_zero_of_all_nonzero`
over the infinite field `FractionRing (Polynomial R)`.
-/
omit [LinearOrder V] in
lemma mixed_sigma_contradiction {R : Type*} [CommRing R] [IsDomain R] [Nontrivial R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (s : V) (c : C) (σ : V → C)
    (hσ : ∀ v ∈ connectedNeighbors G s, σ v ≠ c)
    (hσ_mixed : ∃ v₁ ∈ connectedNeighbors G s, ∃ v₂ ∈ connectedNeighbors G s,
      σ v₁ ≠ σ v₂)
    (h_wit : ∀ v ∈ connectedNeighbors G s, ∃ m : C, G.w s v m (σ v) ≠ 0) :
    False := by
  convert prod_P_zero_for_mixed_sigma G _ _ _ _ _ _ _ using 1;
  rotate_left;
  exact FractionRing ( Polynomial R );
  exact inferInstance;
  exact ( algebraMap ( Polynomial R ) ( FractionRing ( Polynomial R ) ) ).comp Polynomial.C;
  exact h_mono;
  exact s;
  exact c;
  exact σ;
  · exact hσ;
  · exact hσ_mixed;
  · constructor <;> intro h;
    · contradiction;
    · apply prod_linear_ne_zero_of_all_nonzero (connectedNeighbors G s) (fun v m => (algebraMap (Polynomial R) (FractionRing (Polynomial R))) (Polynomial.C (G.w s v m (σ v)))) c;
      · intro v hv; obtain ⟨ m, hm ⟩ := h_wit v hv; use m; simp +decide [ hm ] ;
      · convert h using 1

/-! #### Step 4: Existence of endpoint-pure vertex -/

omit [LinearOrder V] in
/--
For each color `c`, there exists a connected neighbor `v₀ ≠ s` such that
the edge `(s, v₀)` is endpoint-pure for `c`:
`w(s, v₀, m, y) = 0` for all `m` and all `y ≠ c`.

The `v ≠ s` condition is guaranteed because `connectedNeighbors G s ⊆ univ.erase s`.

The proof goes by contradiction: if no such vertex exists, each connected
neighbor `v` has a witness color `y_of(v) ≠ c` with some nonzero weight.
Case analysis on whether `y_of` is mixed or constant, combined with
`prod_P_zero_for_mixed_sigma` and `prod_linear_ne_zero_of_all_nonzero`,
yields a contradiction.
-/
lemma endpoint_pure_vertex_exists {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C) :
    ∃ v ∈ connectedNeighbors G s,
      ∀ (y : C), y ≠ c → ∀ (m : C), G.w s v m y = 0 := by
  by_contra h_contra
  push_neg at h_contra

  -- Each connected neighbor has a non-endpoint-pure witness
  -- (Notice this is simpler now since v ≠ s is removed from the goal)
  have h_wit_raw : ∀ v ∈ connectedNeighbors G s,
      ∃ y : C, y ≠ c ∧ ∃ m : C, G.w s v m y ≠ 0 := by
    intro v hv
    exact h_contra v hv

  -- Define witness function y_of
  let y_of : V → C := fun v =>
    if hv : v ∈ connectedNeighbors G s then (h_wit_raw v hv).choose else c

  have hy_ne : ∀ v ∈ connectedNeighbors G s, y_of v ≠ c := by
    intro v hv; simp only [y_of, hv, dite_true]
    exact (h_wit_raw v hv).choose_spec.1

  have hy_wit : ∀ v ∈ connectedNeighbors G s, ∃ m : C, G.w s v m (y_of v) ≠ 0 := by
    intro v hv; simp only [y_of, hv, dite_true]
    exact (h_wit_raw v hv).choose_spec.2

  have hS2 := no_degree_one_vertex G h_mono (by omega) hV s

  by_cases h_mixed : ∃ v₁ ∈ connectedNeighbors G s, ∃ v₂ ∈ connectedNeighbors G s,
      y_of v₁ ≠ y_of v₂
  · -- Case A: y_of is mixed
    -- We pass the FractionRing upgrade kit explicitly to handle the S and ι variables
    -- internally, keeping the lemma signature pure.
    exact mixed_sigma_contradiction G h_mono s c y_of hy_ne h_mixed hy_wit

  · -- Case B: y_of is constant on connectedNeighbors G s
    push_neg at h_mixed
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (connectedNeighbors G s).card)
    set d := y_of v₁
    have hdc : d ≠ c := hy_ne v₁ hv₁
    have h_all_d : ∀ v ∈ connectedNeighbors G s, y_of v = d := fun v hv => h_mixed v hv v₁ hv₁

    -- Get third color e ≠ c, ≠ d
    have h3 : ∃ e : C, e ≠ c ∧ e ≠ d := by
      by_contra h; push_neg at h
      have hall : ∀ x : C, x = c ∨ x = d := fun x => by
        by_contra hx; push_neg at hx; exact absurd (h x hx.1) hx.2
      have : Fintype.card C ≤ 2 := by
        have h1 : Finset.univ ⊆ ({c, d} : Finset C) := by intro x _; simp [hall x]
        calc Fintype.card C = Finset.card (Finset.univ : Finset C) := (Finset.card_univ).symm
          _ ≤ ({c, d} : Finset C).card := Finset.card_le_card h1
          _ ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
      omega
    obtain ⟨e, hec, hed⟩ := h3

    by_cases h_some_nonzero : ∃ u ∈ connectedNeighbors G s, ∃ m' : C, G.w s u m' e ≠ 0
    · -- Sub-case B1: some vertex has nonzero weight at color e
      obtain ⟨u, hu, m', hm'⟩ := h_some_nonzero
      set σ : V → C := fun v => if v = u then e else d

      have hσ : ∀ v ∈ connectedNeighbors G s, σ v ≠ c := by
        intro v _; simp [σ]; split_ifs <;> [exact hec; exact hdc]

      have hσ_mixed : ∃ u₁ ∈ connectedNeighbors G s, ∃ u₂ ∈ connectedNeighbors G s,
          σ u₁ ≠ σ u₂ := by
        by_cases hv₁u : v₁ = u
        · exact ⟨v₁, hv₁, v₂, hv₂, by simp [σ, hv₁u, show v₂ ≠ u from hv₁u ▸ hv12.symm, hed]⟩
        · exact ⟨u, hu, v₁, hv₁, by simp [σ, hv₁u, hed]⟩

      have h_σ_wit : ∀ v ∈ connectedNeighbors G s, ∃ m : C, G.w s v m (σ v) ≠ 0 := by
        intro v hv; simp only [σ]
        split_ifs with h
        · subst h; exact ⟨m', hm'⟩
        · rw [← h_all_d v hv]; exact hy_wit v hv

      -- Again, we internalize the algebraic requirement
      exact mixed_sigma_contradiction (R := R) G h_mono s c σ hσ hσ_mixed h_σ_wit

    · -- Sub-case B2: all vertices have zero weight at color e
      push_neg at h_some_nonzero
      obtain ⟨v, hv_ne, hv_nz⟩ := nonzero_incident_monochrome_edge G h_mono s e
      have hv_in : v ∈ connectedNeighbors G s := by
        rw [mem_connectedNeighbors_iff]; exact ⟨hv_ne, e, e, hv_nz⟩
      exact hv_nz (h_some_nonzero v hv_in e)

/-! #### Helper lemmas for the main theorem -/

omit [DecidableEq V] [Fintype V] [LinearOrder V] in
/-- From `|C| > 2` and two colors `a b`, there exists a third color `e ≠ a ∧ e ≠ b`. -/
lemma exists_third_color (hC : Fintype.card C > 2) (a b : C) :
    ∃ e : C, e ≠ a ∧ e ≠ b := by
      obtain ⟨ e, he ⟩ := Finset.exists_mem_ne ( show 1 < Finset.card ( Finset.univ.erase a ) from by rw [ Finset.card_erase_of_mem ( Finset.mem_univ _ ), Finset.card_univ ] ; omega ) b ; use e ; aesop

omit [LinearOrder V] [DecidableEq C] in
/-- A vertex `v ≠ s` not in `connectedNeighbors` is disconnected from `s`. -/
lemma disconnected_of_not_connectedNeighbor {R : Type*} [CommRing R]
    (G : VCGraph V C R) (s v : V) (hv : v ≠ s) (hv' : v ∉ connectedNeighbors G s) :
    ∀ a b : C, G.w s v a b = 0 := by
      simp_all +decide [ connectedNeighbors, disconnectedVertices ]

omit [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq C] [Fintype C] in
/-- Exists element in a finset of card ≥ 2 different from a given element. -/
lemma exists_ne_of_card_ge_two {T : Finset V} (hT : T.card ≥ 2) (u : V) (hu : u ∈ T) :
    ∃ v ∈ T, v ≠ u := by
      exact Finset.exists_mem_ne hT u

omit [LinearOrder V] in
/--
**Pure Sigma Contradiction.** If for some `b ≠ c`, every connected neighbor has a
nonzero weight to `b`, then `False` (by constructing mixed terms to force a third
color to vanish everywhere, contradicting `nonzero_incident_monochrome_edge`).
-/
lemma pure_sigma_contradiction {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R) (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c b : C) (hbc : b ≠ c)
    (h_wit : ∀ v ∈ connectedNeighbors G s, ∃ m : C, G.w s v m b ≠ 0) :
    False := by
      -- By `no_degree_one_vertex`, `connectedNeighbors G s` has at least two elements. Let `CN` be `connectedNeighbors G s`.
      set CN := connectedNeighbors G s with hCN_def
      have hCN_card : CN.card ≥ 2 := by
        apply no_degree_one_vertex G h_mono (by omega : Fintype.card C > 1) hV s;
      -- By `exists_third_color`, get `e : C` with `e ≠ c` and `e ≠ b`.
      obtain ⟨e, he_ne_c, he_ne_b⟩ : ∃ e : C, e ≠ c ∧ e ≠ b := exists_third_color hC c b;
      -- Show ∀ u ∈ CN, ∀ m, G.w s u m e = 0 by contradiction.
      have hCN_zero : ∀ u ∈ CN, ∀ m : C, G.w s u m e = 0 := by
        intro u hu m
        by_contra h_contra;
        -- Define σ : V → C := fun v => if v = u then e else b.
        set σ : V → C := fun v => if v = u then e else b with hσ_def
        generalize_proofs at *; simp_all +decide
        apply mixed_sigma_contradiction G h_mono s c σ (fun v hv => by
          grind +ring) (by
        obtain ⟨ v, hv, hv' ⟩ := exists_ne_of_card_ge_two hCN_card u hu; use u, hu, v, hv; aesop;) (fun v hv => by
          grind +qlia);
      -- By `nonzero_incident_monochrome_edge`, get `v` with `v ≠ s` and `G.w s v e e ≠ 0`.
      obtain ⟨v, hv_ne_s, hv_wt⟩ : ∃ v : V, v ≠ s ∧ G.w s v e e ≠ 0 := nonzero_incident_monochrome_edge G h_mono s e;
      exact hv_wt ( hCN_zero v ( mem_connectedNeighbors_iff G s v |>.2 ⟨ hv_ne_s, e, e, hv_wt ⟩ ) e )

omit [LinearOrder V] in
/--
**Any Sigma Contradiction.** For any σ : V → C avoiding `c` on connected neighbors
with all nonzero weight witnesses, `False`. Handles both mixed and pure cases.
-/
lemma any_sigma_contradiction {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R) (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C) (σ : V → C)
    (hσ : ∀ v ∈ connectedNeighbors G s, σ v ≠ c)
    (h_wit : ∀ v ∈ connectedNeighbors G s, ∃ m : C, G.w s v m (σ v) ≠ 0) :
    False := by
      by_cases h_mixed : ∃ v₁ ∈ connectedNeighbors G s, ∃ v₂ ∈ connectedNeighbors G s, σ v₁ ≠ σ v₂;
      · exact mixed_sigma_contradiction G h_mono s c σ hσ h_mixed h_wit;
      · -- Since σ is pure on CN, pick any v₀ ∈ CN. Set b := σ v₀.
        obtain ⟨v₀, hv₀⟩ : ∃ v₀ ∈ connectedNeighbors G s, ∀ v ∈ connectedNeighbors G s, σ v = σ v₀ := by
          obtain ⟨v₀, hv₀⟩ : ∃ v₀ ∈ connectedNeighbors G s, True := by
            have := no_degree_one_vertex G h_mono ( by linarith ) ( by linarith ) s;
            exact Exists.elim ( Finset.card_pos.mp ( pos_of_gt this ) ) fun x hx => ⟨ x, hx, trivial ⟩;
          exact ⟨ v₀, hv₀.1, fun v hv => Classical.not_not.1 fun h => h_mixed ⟨ v, hv, v₀, hv₀.1, h ⟩ ⟩;
        convert pure_sigma_contradiction G h_mono hC hV s c ( σ v₀ ) ( hσ v₀ hv₀.1 ) _;
        exact fun v hv => by obtain ⟨ m, hm ⟩ := h_wit v hv; exact ⟨ m, by simpa only [ hv₀.2 v hv ] using hm ⟩ ;

/-! #### Main theorem -/

/-
**Algebraic Separation Theorem (Theorem 4.4).**
For a monochromatic graph with `|C| > 2` and `|V| ≥ 4`, the subset test
function evaluated at any monochromatic coloring with any syzygy variables
is identically zero.

Proof follows from:
1) prod_P_zero_for_mixed_sigma : Mixed lambda terms individally equal zero.
2) no_degree_one_vertex : There are at least two connected endpoints.
3) For arbitrary colors a and b, if there exists a pure {a,b} lambda term from f(all a) which is not zero. Assume by contradiction that there exists a v in the connected endpoints such that P_{v,b} = 0, then the product in this term would be zero, which is a contradiction. Therefore P_{v,b} must be non-zero for every v in the connected endpoints.

In the following, assume by contradiction that that there exists a pure {a,b} lambda term from f(all a) which is not zero. Therefore from step 3, P_{v,b} must be non-zero for every v in the connected endpoints.

4) using mixed_sigma_contradiction : Because we have at least two endpoints, and three distinct colors, we can construct the following: For any u from the set of connected endpoints, consider the mixed lambda term with the non-zero P_{v,b} edges on every endpoint except u which will be a P_{u,c} edge with c!=b.
5) using prod_linear_ne_zero_of_all_nonzero : Because by construction the P edges on vertices != u are nonzero, and this is a mixed term and so must be zero, this forces P_{u,c} = 0.
6) As this construction worked for an arbitrary u, P_{u,c} = 0 for all u. This means there can be no monochrome c edge incident on the anchor, which is a contradiction with nonzero_incident_monochrome_edge. Therefore all the pure lambda terms must also be individually zero.
7) Since both the mixed and the pure lambda terms are individually zero, f(all c) = 0 for all c.
-/
omit [LinearOrder V] in
theorem algebraic_separation {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [NoZeroDivisors S]
    (G : VCGraph V C R) (ι : R →+* S)
    (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C)
    (vars : SyzygyVars V C S) :
    f_mono_eval G ι vars s c = 0 := by
  contrapose! h_mono;
  have h_sigma : ∀ v ∈ connectedNeighbors G s, ∃ y ≠ c, ∃ m, G.w s v m y ≠ 0 := by
    intro v hv
    have h_ext : extendedR G ι vars s v (monoColoring c) ≠ 0 := by
      have h_ext : ∏ v ∈ connectedNeighbors G s, extendedR G ι vars s v (monoColoring c) ≠ 0 := by
        unfold f_mono_eval at h_mono; simp_all +decide;
        unfold subsetTestFn at h_mono; simp_all +decide;
      exact fun h => h_ext <| Finset.prod_eq_zero hv h;
    contrapose! h_ext;
    refine' Finset.sum_eq_zero fun d hd => _;
    rw [ Finset.sum_eq_zero ] <;> simp +contextual;
    exact fun x hx => Or.inr ( by rw [ h_ext x hx d ] ; simp +decide );
  choose! y hy m hm using h_sigma;
  have h_sigma : ∃ σ : V → C, (∀ v ∈ connectedNeighbors G s, σ v ≠ c) ∧ (∀ v ∈ connectedNeighbors G s, ∃ m, G.w s v m (σ v) ≠ 0) := by
    exact ⟨ fun v => if hv : v ∈ connectedNeighbors G s then y v hv else c, fun v hv => by simpa [ hv ] using hy v hv, fun v hv => ⟨ m v hv, by simpa [ hv ] using hm v hv ⟩ ⟩;
  exact fun h => any_sigma_contradiction G h hC hV s c h_sigma.choose h_sigma.choose_spec.1 h_sigma.choose_spec.2



/-
redundant, but shows how to use the separation -> endpoint pure, like in informal proof
-/
omit [LinearOrder V] in
lemma endpoint_pure_vertex_exists_via_separation {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C) :
    ∃ v ∈ connectedNeighbors G s,
      ∀ (y : C), y ≠ c → ∀ (m : C), G.w s v m y = 0 := by
  by_contra h_contra
  push_neg at h_contra

  -- 1. Construct the impurity witness map (σ)
  -- (Notice how clean this is without the redundant v ≠ s)
  have h_wit : ∀ v ∈ connectedNeighbors G s, ∃ y : C, y ≠ c ∧ ∃ m : C, G.w s v m y ≠ 0 := by
    intro v hv
    exact h_contra v hv

  let σ : V → C := fun v => if hv : v ∈ connectedNeighbors G s then (h_wit v hv).choose else c

  have hσ_ne : ∀ v ∈ connectedNeighbors G s, σ v ≠ c :=
    fun v hv => by simp [σ, hv]; exact (h_wit v hv).choose_spec.1

  have hσ_wit : ∀ v ∈ connectedNeighbors G s, ∃ m : C, G.w s v m (σ v) ≠ 0 :=
    fun v hv => by simp [σ, hv]; exact (h_wit v hv).choose_spec.2

  -- 2. Prove the index set is non-empty
  have h_N_nonempty : (connectedNeighbors G s).Nonempty := by
    obtain ⟨v, hv_ne, hv_nz⟩ := nonzero_incident_monochrome_edge G h_mono s c
    use v
    rw [mem_connectedNeighbors_iff]
    exact ⟨hv_ne, c, c, hv_nz⟩

  -- 3. Deploy Aristotle's Field Upgrade Kit
  let S := FractionRing (Polynomial R)
  let ι := toFracPolyHom R
  have hι_inj := toFracPolyHom_injective (R := R)

  -- 4. Apply algebraic separation evaluated at deltaLambdaVars
  have h_prod_zero : ∀ z : C → S, z c * ∏ v ∈ connectedNeighbors G s, P_edge G ι s v z (σ v) = 0 := by
    intro z
    have h_eval := f_mono_eval_deltaLambda G ι s c σ hσ_ne z
    rw [← h_eval]
    -- Call the globally proven theorem directly!
    exact algebraic_separation G ι h_mono hC hV s c (deltaLambdaVars z c σ)

  -- 5. Setup linear factors for Aristotle's Lemma
  let a : V → C → S := fun v m => ι (G.w s v m (σ v))

  have h_a_nonzero : ∀ v ∈ connectedNeighbors G s, ∃ m : C, a v m ≠ 0 := by
    intro v hv
    obtain ⟨m, hm⟩ := hσ_wit v hv
    use m
    intro h
    apply hm
    apply hι_inj
    rw [map_zero]
    exact h

  -- 6. Execute the contradiction
  apply prod_linear_ne_zero_of_all_nonzero (connectedNeighbors G s) a c h_a_nonzero
  intro z
  exact h_prod_zero z

/-
**Distinct Non-Empty Endpoint-Pure Neighbors (Corollary 4.2).**
For each vertex `s ∈ V` in a monochromatic graph with `|C| > 2` and `|V| ≥ 4`,
there exists an injective function `k : C → V` such that for each color `c`,
`k c` is a connected neighbor of `s` and the edge `(s, k c)` is endpoint-pure
for color `c`.

The proof uses `endpoint_pure_vertex_exists` to obtain, for each color `c`,
a connected neighbor that is endpoint-pure for `c`. Injectivity follows
because if `k c = k d = v` for distinct colors `c ≠ d`, then endpoint-purity
for both `c` and `d` forces all edge weights to zero (for any `b`: if `b ≠ c`
then zero by `c`-purity; if `b = c` then `c ≠ d` so zero by `d`-purity),
contradicting `v ∈ connectedNeighbors G s`.
-/
omit [LinearOrder V] in
theorem distinct_nonempty_endpoint_pure_neighbors {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) :
    ∃ k : C → V, Function.Injective k ∧
      ∀ c : C, k c ∈ connectedNeighbors G s ∧ IsEndpointPure G s (k c) c := by
  -- Apply endpoint_pure_vertex_exists to get a function k that maps each color c to a vertex in connectedNeighbors G s that is endpoint-pure for c.
  obtain ⟨k, hk⟩ : ∃ k : C → V, ∀ c, k c ∈ connectedNeighbors G s ∧ IsEndpointPure G s (k c) c := by
    exact ⟨ fun c => Classical.choose ( endpoint_pure_vertex_exists G h_mono hC hV s c ), fun c => Classical.choose_spec ( endpoint_pure_vertex_exists G h_mono hC hV s c ) ⟩;
  refine' ⟨ k, _, hk ⟩;
  intro c d hcd;
  have := hk c; have := hk d; simp_all +decide [ IsEndpointPure ] ;
  obtain ⟨ a, b, hab ⟩ := mem_connectedNeighbors_iff G s ( k c ) |>.1 ( hk c |>.1 ) |>.2;
  grind +splitIndPred

end
