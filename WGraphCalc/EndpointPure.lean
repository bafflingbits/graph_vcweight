/-
  Formalization of statements from the section "Endpoint-Pure Edges and
  Structural Rigidity" of nsyz_pass2a.tex
-/
import Mathlib.Tactic.Cases
import Mathlib.Tactic.IntervalCases
import WGraphCalc.AlgebraicSeparation
import WGraphCalc.CubicMatching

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
An edge `(u, v)` is endpoint-pure for color `c` if `w(u, v, m, y) = 0`
for all `m` and all `y ≠ c`.
-/
def IsEndpointPure {R : Type*} [CommRing R]
    (G : VCGraph V C R) (u v : V) (c : C) : Prop :=
  ∀ y : C, y ≠ c → ∀ m : C, G.w u v m y = 0

/--
An edge `(u, v)` is a simple monochrome edge if there exists a unique color
`c` such that `w(u, v, c, c) ≠ 0`, and `w(u, v, a, b) = 0` for all
`(a, b)` with `a ≠ c` or `b ≠ c`. That is, the edge carries weight only
on the single monochrome entry `(c, c)`.
-/
def IsSimpleMonochromeEdge {R : Type*} [CommRing R]
    (G : VCGraph V C R) (u v : V) : Prop :=
  ∃ c : C, G.w u v c c ≠ 0 ∧ ∀ a b : C, (a ≠ c ∨ b ≠ c) → G.w u v a b = 0

/--
A graph has the 1-factorization property if:
1. Every edge between distinct vertices is a simple monochrome edge with a
   unique color.
2. Every vertex has a distinct simple-monochrome neighbor for each color.
-/
def IsOneFactorization {R : Type*} [CommRing R]
    (G : VCGraph V C R) : Prop :=
  -- For every pair of distinct vertices, the edge is a simple monochrome edge
  -- with a unique color c.
  (∀ u v : V, u ≠ v → ∃! c : C,
    G.w u v c c ≠ 0 ∧ ∀ a b : C, (a ≠ c ∨ b ≠ c) → G.w u v a b = 0) ∧
  -- Every vertex u admits a bijection from C to V \ {u} mapping each
  -- color to its unique simple-monochrome neighbor.
  (∀ u : V, ∃ k : C → V, Function.Injective k ∧
    (∀ c, k c ≠ u ∧
      (G.w u (k c) c c ≠ 0 ∧
        ∀ a b : C, (a ≠ c ∨ b ≠ c) → G.w u (k c) a b = 0)) ∧
    (∀ v : V, v ≠ u → ∃ c, k c = v))

/--
A perfect matching `M` on vertex set `U` is non-zero under coloring `x`
if `M` is a perfect matching on `U` and every edge `{u,v}` in `M`
has `w(u, v, x(u), x(v)) ≠ 0`.
-/
def IsNonZeroPerfectMatchingOn {R : Type*} [CommRing R]
    (G : VCGraph V C R) (U : Finset V) (M : Finset (Sym2 V)) (x : V → C) : Prop :=
  IsPerfectMatchingOn U M ∧
  ∀ e ∈ M, ∀ u v : V, e = s(u, v) → G.w u v (x u) (x v) ≠ 0

/--
Every edge in a non-zero perfect matching has non-zero `evalEdge`.
-/
lemma nonzero_pm_evalEdge_ne_zero {R : Type*} [CommRing R]
    (G : VCGraph V C R) (M : Finset (Sym2 V)) (x : V → C)
    (hM : IsNonZeroPerfectMatchingOn G Finset.univ M x)
    (e : Sym2 V) (he : e ∈ M) :
    evalEdge G x e ≠ 0 := by
  have := hM.2 e he;
  rcases e with ⟨ ⟨ u, v ⟩ ⟩ ; aesop;

/--
The product over edges of a non-zero perfect matching is non-zero (in a domain).
-/
lemma nonzero_pm_prod_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R) (M : Finset (Sym2 V)) (x : V → C)
    (hM : IsNonZeroPerfectMatchingOn G Finset.univ M x) :
    ∏ e ∈ M, evalEdge G x e ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun e he => nonzero_pm_evalEdge_ne_zero G M x hM e he

-- ============================================================================
-- Existence of Distinct Endpoint-Pure Edges
-- ============================================================================

/-
redundant, but shows how to use the separation -> endpoint pure, like in informal proof
-/
omit [LinearOrder V] in
lemma endpoint_pure_vertex_exists {R : Type*} [CommRing R] [IsDomain R]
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

-- ============================================================================
-- Extracted One-factorization bijection properties for convenience
-- ============================================================================

/-- Extracts the bijection `C → V` for vertex `u` in a 1-factorization. -/
noncomputable def oneFactBij {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (u : V) : C → V :=
  (h_1fact.2 u).choose

lemma oneFactBij_injective {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (u : V) :
    Function.Injective (oneFactBij G h_1fact u) :=
  (h_1fact.2 u).choose_spec.1

lemma oneFactBij_ne {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (u : V) (c : C) :
    oneFactBij G h_1fact u c ≠ u :=
  ((h_1fact.2 u).choose_spec.2.1 c).1

lemma oneFactBij_w_ne_zero {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (u : V) (c : C) :
    G.w u (oneFactBij G h_1fact u c) c c ≠ 0 :=
  ((h_1fact.2 u).choose_spec.2.1 c).2.1

lemma oneFactBij_w_eq_zero {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (u : V) (c : C)
    (a b : C) (hab : a ≠ c ∨ b ≠ c) :
    G.w u (oneFactBij G h_1fact u c) a b = 0 :=
  ((h_1fact.2 u).choose_spec.2.1 c).2.2 a b hab

lemma oneFactBij_surj {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (u v : V) (hvu : v ≠ u) :
    ∃ c, oneFactBij G h_1fact u c = v :=
  (h_1fact.2 u).choose_spec.2.2 v hvu

-- ============================================================================
-- Derived properties from One-factorization
-- ============================================================================

/-
In a 1-factorization, `oneFactBij u c` is the unique neighbor of `u` connected
    via color `c`. If `oneFactBij u c = v`, then `oneFactBij v c = u`.
-/
lemma oneFactBij_symm {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (u : V) (c : C) :
    oneFactBij G h_1fact (oneFactBij G h_1fact u c) c = u := by
  -- By the uniqueness part of h_1fact, there's a unique color d such that oneFactBij v d = u.
  obtain ⟨d, hd⟩ : ∃! d : C, oneFactBij G h_1fact (oneFactBij G h_1fact u c) d = u := by
    -- By the uniqueness part of h_1fact.2, there exists a unique d such that oneFactBij G h_1fact (oneFactBij G h_1fact u c) d = u.
    obtain ⟨d, hd⟩ : ∃ d : C, oneFactBij G h_1fact (oneFactBij G h_1fact u c) d = u := by
      apply oneFactBij_surj;
      exact Ne.symm ( oneFactBij_ne G h_1fact u c );
    exact ⟨ d, hd, fun e he => ( oneFactBij_injective G h_1fact ( oneFactBij G h_1fact u c ) ) <| by aesop ⟩;
  have h_unique : G.w (oneFactBij G h_1fact u c) u d d ≠ 0 ∧ G.w (oneFactBij G h_1fact u c) u c c ≠ 0 := by
    exact ⟨ by simpa [ hd.1 ] using oneFactBij_w_ne_zero G h_1fact ( oneFactBij G h_1fact u c ) d, by simpa [ G.symm ] using oneFactBij_w_ne_zero G h_1fact u c ⟩;
  grind +suggestions

/-- The matching for color `c`: the set of edges `{u, oneFactBij u c}` for all `u`. -/
noncomputable def colorMatching {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (c : C) : Finset (Sym2 V) :=
  Finset.univ.image (fun u => s(u, oneFactBij G h_1fact u c))

/-
The color matching is a perfect matching on V.
-/
lemma colorMatching_isPerfectMatchingOn {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (c : C) :
    IsPerfectMatchingOn Finset.univ (colorMatching G h_1fact c) := by
  -- Show that colorMatching is a perfect matching on V by verifying the conditions.
  constructor;
  · intro v hv
    use s(v, oneFactBij G h_1fact v c);
    simp +decide [ colorMatching ];
    refine' ⟨ ⟨ v, Or.inl ⟨ rfl, rfl ⟩ ⟩, fun a ha => _ ⟩;
    cases' ha with ha ha <;> simp_all +decide [ oneFactBij_symm ];
  · simp +decide [ colorMatching ];
    exact fun u => Ne.symm ( oneFactBij_ne G h_1fact u c )

/-
Every edge in the color matching has nonzero weight at (c,c).
-/
lemma colorMatching_w_ne_zero {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (c : C)
    (e : Sym2 V) (he : e ∈ colorMatching G h_1fact c)
    (u v : V) (huv : e = s(u, v)) :
    G.w u v c c ≠ 0 := by
  -- By definition of `colorMatching`, there exists a vertex `w` such that `e = s(w, oneFactBij w c)`.
  obtain ⟨w, hw⟩ : ∃ w, e = s(w, oneFactBij G h_1fact w c) := by
    unfold colorMatching at he; aesop;
  grind +suggestions

/-
The color matching is a non-zero perfect matching under monoColoring c.
-/
lemma colorMatching_isNonZero {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G) (c : C) :
    IsNonZeroPerfectMatchingOn G Finset.univ (colorMatching G h_1fact c) (monoColoring c) := by
  refine' ⟨ _, _ ⟩;
  · exact colorMatching_isPerfectMatchingOn G h_1fact c
  · exact fun e he u v huv => colorMatching_w_ne_zero G h_1fact c e he u v huv

/-
In a 1-factorization, if an edge `{u,v}` has `G.w u v c c ≠ 0` then `oneFactBij u c = v`.
-/
lemma oneFactBij_unique_edge {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (u v : V) (huv : u ≠ v) (c : C) (hw : G.w u v c c ≠ 0) :
    oneFactBij G h_1fact u c = v := by
  -- By the uniqueness part of h_1fact, there exists a unique d such that oneFactBij G h_1fact u d = v.
  obtain ⟨d, hd⟩ : ∃ d : C, oneFactBij G h_1fact u d = v := by
    exact oneFactBij_surj G h_1fact u v (id (Ne.symm huv));
  grind +suggestions

/-
In a 1-factorization, for distinct vertices u v, if G.w u v a b ≠ 0 then a = b.
-/
lemma one_fact_colors_eq {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (u v : V) (huv : u ≠ v) (a b : C) (hw : G.w u v a b ≠ 0) :
    a = b := by
  -- By definition of $IsOneFactorization$, for any $u \neq v$, there exists a unique $c$ such that $G.w u v c c \neq 0$.
  obtain ⟨c, hc⟩ : ∃! c : C, G.w u v c c ≠ 0 ∧ ∀ a b : C, (a ≠ c ∨ b ≠ c) → G.w u v a b = 0 := by
    exact h_1fact.1 u v huv;
  grind

/-
In a 1-factorization, if M is a non-zero perfect matching under coloring x,
then for every vertex v, partnerOf M v = oneFactBij v (x v).
-/
lemma nonzero_pm_partner_eq_oneFactBij {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (M : Finset (Sym2 V)) (x : V → C)
    (hM : IsNonZeroPerfectMatchingOn G Finset.univ M x)
    (v : V) :
    partnerOf M v = oneFactBij G h_1fact v (x v) := by
  -- Since the edge s(v, partnerOf M v) is in M and G.w v (partnerOf M v) (x v) (x v) is non-zero, by oneFactBij_unique_edge, partnerOf M v must be oneFactBij G h_1fact v (x v).
  have h_edge_in_M : s(v, partnerOf M v) ∈ M := by
    apply pair_mem_of_isPerfectMatchingOn; exact hM.left; exact Finset.mem_univ v;
  have h_edge_w_ne_zero : G.w v (partnerOf M v) (x v) (x v) ≠ 0 := by
    have := hM.2 s(v, partnerOf M v) h_edge_in_M v ( partnerOf M v ) rfl;
    have := one_fact_colors_eq G h_1fact v ( partnerOf M v ) ?_ ( x v ) ( x ( partnerOf M v ) ) this;
    · grind;
    · exact fun h => partnerOf_ne hM.1 ( Finset.mem_univ v ) h.symm;
  apply Eq.symm; exact oneFactBij_unique_edge G h_1fact v (partnerOf M v) (by
  exact hM.1.2.2 _ h_edge_in_M |> fun h => by simp_all +decide [ Sym2.forall ] ;) (x v) h_edge_w_ne_zero;

/-
Two perfect matchings on the same set with the same partner function are equal.
-/
lemma pm_eq_of_partnerOf_eq
    (M₁ M₂ : Finset (Sym2 V))
    (hM₁ : IsPerfectMatchingOn Finset.univ M₁)
    (hM₂ : IsPerfectMatchingOn Finset.univ M₂)
    (h : ∀ v : V, partnerOf M₁ v = partnerOf M₂ v) :
    M₁ = M₂ := by
  apply Finset.Subset.antisymm;
  · intro e he
    obtain ⟨u, hu⟩ : ∃ u : V, u ∈ e := by
      rcases e with ⟨ u, v ⟩ ; aesop;
    convert pair_mem_of_isPerfectMatchingOn hM₂ ( Finset.mem_univ u ) using 1;
    rw [ ← h u, pair_unique_of_isPerfectMatchingOn hM₁ ( Finset.mem_univ u ) e he hu ( s(u, partnerOf M₁ u) ) ( pair_mem_of_isPerfectMatchingOn hM₁ ( Finset.mem_univ u ) ) ( by aesop ) ];
  · intro e he
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := by
      rcases e with ⟨ u, v ⟩ ; aesop;
    have hv' : e = s(v, partnerOf M₂ v) := by
      have hv' : e = s(v, partnerOf M₂ v) := by
        have := hM₂.1 v (by
        exact Finset.mem_univ v)
        exact this.unique ⟨ he, hv ⟩ ⟨ pair_mem_of_isPerfectMatchingOn hM₂ ( by simp +decide ), by simp +decide ⟩;
      exact hv'
    have hv'' : e = s(v, partnerOf M₁ v) := by
      rw [hv', h]
    exact (by
    exact hv''.symm ▸ pair_mem_of_isPerfectMatchingOn hM₁ ( Finset.mem_univ v ))

/-
**IsOneFactorization implies at most one non-zero perfect matching per coloring.**

For any coloring `x : V → C`, there exists at most one perfect matching
`M ∈ PM(V)` such that `IsNonZeroPerfectMatchingOn G V M x`.
-/
theorem one_factorization_unique_nonzero_matching {R : Type*} [CommRing R]
    (G : VCGraph V C R)
    (h_1fact : IsOneFactorization G)
    (x : V → C)
    (M₁ M₂ : Finset (Sym2 V))
    (h₁ : IsNonZeroPerfectMatchingOn G Finset.univ M₁ x)
    (h₂ : IsNonZeroPerfectMatchingOn G Finset.univ M₂ x) :
    M₁ = M₂ := by
  apply pm_eq_of_partnerOf_eq M₁ M₂ h₁.1 h₂.1;
  intro v
  rw [nonzero_pm_partner_eq_oneFactBij G h_1fact M₁ x h₁ v, nonzero_pm_partner_eq_oneFactBij G h_1fact M₂ x h₂ v]

/-
Color matchings for distinct colors are disjoint.
-/
lemma colorMatching_disjoint {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (a b : C) (hab : a ≠ b) :
    Disjoint (colorMatching G h_1fact a) (colorMatching G h_1fact b) := by
  rw [ Finset.disjoint_left ];
  intro e hea heb;
  obtain ⟨ u, hu ⟩ := Finset.mem_image.mp hea
  obtain ⟨ v, hv ⟩ := Finset.mem_image.mp heb
  have heq : s(u, oneFactBij G h_1fact u a) = s(v, oneFactBij G h_1fact v b) := by
    rw [ hu.2, hv.2 ];
  have := colorMatching_w_ne_zero G h_1fact a ( s(u, oneFactBij G h_1fact u a) ) ( Finset.mem_image_of_mem _ ( Finset.mem_univ _ ) ) u ( oneFactBij G h_1fact u a ) rfl
  have := colorMatching_w_ne_zero G h_1fact b ( s(v, oneFactBij G h_1fact v b) ) ( Finset.mem_image_of_mem _ ( Finset.mem_univ _ ) ) v ( oneFactBij G h_1fact v b ) rfl
  simp_all +decide [ IsSimpleMonochromeEdge ];
  grind +suggestions

/-- For distinct colors `a ≠ b` in a 1-factorization, there exist
    disjoint perfect matchings `Ma` and `Mb` that are non-zero under `monoColoring a`
    and `monoColoring b` respectively. -/
lemma one_factorization_disjoint_matchings {R : Type*} [CommRing R]
    (G : VCGraph V C R)
    (h_1fact : IsOneFactorization G)
    (a b : C) (hab : a ≠ b) :
    ∃ Ma Mb : Finset (Sym2 V),
      IsNonZeroPerfectMatchingOn G Finset.univ Ma (monoColoring a) ∧
      IsNonZeroPerfectMatchingOn G Finset.univ Mb (monoColoring b) ∧
      Disjoint Ma Mb :=
  ⟨colorMatching G h_1fact a, colorMatching G h_1fact b,
   colorMatching_isNonZero G h_1fact a,
   colorMatching_isNonZero G h_1fact b,
   colorMatching_disjoint G h_1fact a b hab⟩

lemma three_distinct_colors {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (hV : Fintype.card V > 4) :
    ∃ c1 c2 c3 : C, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
  have h_card : Fintype.card C ≥ Fintype.card V - 1 := by
    have := h_1fact.2;
    obtain ⟨ u, hu ⟩ := Finset.card_pos.mp ( pos_of_gt hV );
    obtain ⟨ k, hk₁, hk₂, hk₃ ⟩ := this u;
    have h_card : Finset.card (Finset.image k Finset.univ) ≥ Finset.card (Finset.univ.erase u) := by
      exact Finset.card_le_card fun v hv => by obtain ⟨ c, rfl ⟩ := hk₃ v ( Finset.ne_of_mem_erase hv ) ; exact Finset.mem_image_of_mem _ ( Finset.mem_univ _ ) ;
    rwa [ Finset.card_image_of_injective _ hk₁, Finset.card_univ, Finset.card_erase_of_mem hu ] at h_card;
  have := Finset.two_lt_card.1 ( show 2 < Fintype.card C from by omega );
  aesop


-- ============================================================================
-- Extracted simple edge facts and matching colorings
-- ============================================================================

/--
Given a 1-factorization `G`, distinct vertices `u` and `v`, extract:
- the unique color `c` of the simple monochrome edge `(u, v)`,
- a proof that `G.w u v c c ≠ 0`, and
- a proof that any `(a, b)` with `G.w u v a b ≠ 0` satisfies `a = c ∧ b = c`.
-/
noncomputable def extractSimpleEdgeFacts {R : Type*} [CommRing R]
    (G : VCGraph V C R) (u v : V) (huv : u ≠ v)
    (h_1fact : IsOneFactorization G) :
    { c : C // G.w u v c c ≠ 0 ∧ (∀ a b : C, G.w u v a b ≠ 0 → a = c ∧ b = c) } := by
  have h := h_1fact.1 u v huv
  exact ⟨h.choose, h.choose_spec.1.1, fun a b hab => by
    by_contra h_neg
    push_neg at h_neg
    by_cases ha : a = h.choose
    · exact hab (h.choose_spec.1.2 a b (Or.inr (h_neg ha)))
    · exact hab (h.choose_spec.1.2 a b (Or.inl ha))⟩

/-
Given a 1-factorization `G` and a perfect matching `M` on `V`, extract
the vertex coloring `x : V → C` induced by the simple monochrome edges of `M`:
for each vertex `v`, `x v` is the unique color of the edge incident to `v` in `M`.
Also returns a proof that `M` is a non-zero perfect matching under `x`.
-/
noncomputable def extractMatchingColoring {R : Type*} [CommRing R]
    (G : VCGraph V C R) (M : Finset (Sym2 V))
    (h_1fact : IsOneFactorization G)
    (hM : IsPerfectMatchingOn Finset.univ M) :
    { x : V → C // IsNonZeroPerfectMatchingOn G Finset.univ M x } := by
  -- Define x(v) as the color of the edge incident to v in M.
  let x : V → C := fun v =>
    (extractSimpleEdgeFacts G v (partnerOf M v)
      (Ne.symm (partnerOf_ne hM (Finset.mem_univ v))) h_1fact).val
  exact ⟨x, hM, fun e he u v huv => by
    have hxu : partnerOf M u = v := by
      apply partnerOf_eq_of_mem hM (by
      exact Finset.mem_univ u) (by
      have := hM.2.2; simp_all +decide [ IsPerfectMatchingOn ] ;
      exact fun h => this _ he ( by simp +decide [ h ] )) (by
      exact huv ▸ he)
    have hxv : partnerOf M v = u := by
      convert partnerOf_eq_of_mem hM ( Finset.mem_univ v ) _ _ using 1;
      · grind +suggestions;
      · convert he using 1 ; simp +decide [ huv ]
    generalize_proofs at *;
    grind +suggestions⟩

/-
The extracted vertex coloring uniquely determines the perfect matching:
if `x₁` and `x₂` are the colorings extracted from matchings `M₁` and `M₂`
(respectively) in a 1-factorization, then `x₁ = x₂ ↔ M₁ = M₂`.
-/
lemma extractedColoring_unique {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (M₁ M₂ : Finset (Sym2 V))
    (hM₁ : IsPerfectMatchingOn Finset.univ M₁)
    (hM₂ : IsPerfectMatchingOn Finset.univ M₂) :
    (extractMatchingColoring G M₁ h_1fact hM₁).val =
    (extractMatchingColoring G M₂ h_1fact hM₂).val ↔ M₁ = M₂ := by
  grind +suggestions

/-
============================================================================
Multicolor lemma for shared-edge matchings
============================================================================

In a 1-factorization, if `M₁ = colorMatching c` and `M₂` is a different
perfect matching sharing at least one edge with `M₁`, then the extracted
coloring of `M₂` is multicolor.
-/
lemma multicolor_of_shared_edge {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (M₁ M₂ : Finset (Sym2 V))
    (hM₁ : IsPerfectMatchingOn Finset.univ M₁)
    (hM₂ : IsPerfectMatchingOn Finset.univ M₂)
    (c : C) (hc : colorMatching G h_1fact c = M₁)
    (h_inter : (M₁ ∩ M₂).Nonempty)
    (h_ne : M₁ ≠ M₂) :
    Multicolor (extractMatchingColoring G M₂ h_1fact hM₂).val := by
  have h_multicolor : ¬(∃ d : C, ∀ v : V, (extractMatchingColoring G M₂ h_1fact hM₂).val v = d) := by
    intro h
    obtain ⟨d, hd⟩ := h
    have h_eq : M₂ = colorMatching G h_1fact d := by
      apply one_factorization_unique_nonzero_matching G h_1fact (fun _ => d) M₂ (colorMatching G h_1fact d) (by
      convert ( extractMatchingColoring G M₂ h_1fact hM₂ ).property using 1;
      grind) (by
      exact colorMatching_isNonZero G h_1fact d);
    have h_multicolor : Disjoint (colorMatching G h_1fact c) (colorMatching G h_1fact d) := by
      apply colorMatching_disjoint G h_1fact c d;
      grind;
    simp_all +decide [ Finset.disjoint_iff_inter_eq_empty ];
  exact fun h => h_multicolor <| by obtain ⟨ d, hd ⟩ := h; exact ⟨ d, hd ⟩ ;

/-
============================================================================
Helper lemmas for Theorem 5.3
============================================================================

When |C| = |V| - 1, the injective map from distinct_nonempty_endpoint_pure_neighbors
    is surjective onto V \ {u}.
-/
lemma endpoint_pure_surj {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hV : Fintype.card V ≥ 4)
    (hCV : Fintype.card C = Fintype.card V - 1)
    (u : V)
    (k : C → V) (hk_inj : Function.Injective k)
    (hk_pure : ∀ c : C, k c ∈ connectedNeighbors G u ∧ IsEndpointPure G u (k c) c) :
    ∀ v : V, v ≠ u → ∃ c, k c = v := by
  intro v hv_ne_u
  have h_card : Finset.card (Finset.image k Finset.univ) = Finset.card (Finset.univ.erase u) := by
    rw [ Finset.card_image_of_injective _ hk_inj, Finset.card_erase_of_mem ( Finset.mem_univ u ), Finset.card_univ, hCV ];
    rfl;
  have h_card : Finset.image k Finset.univ = Finset.univ.erase u := by
    exact Finset.eq_of_subset_of_card_le ( Finset.image_subset_iff.mpr fun c _ => Finset.mem_erase_of_ne_of_mem ( by have := hk_pure c; exact this.1 |> fun h => by have := connectedNeighbors_subset G u h; aesop ) ( Finset.mem_univ _ ) ) h_card.ge;
  exact Finset.mem_image.mp ( h_card.symm ▸ Finset.mem_erase_of_ne_of_mem hv_ne_u ( Finset.mem_univ v ) ) |> Exists.imp fun c hc => hc.2

/-
In a monochromatic graph with |C| = |V| - 1, for any vertex u and color c,
    w(u, k c, c, c) ≠ 0 where k is the endpoint-pure bijection.
-/
lemma monochrome_weight_nonzero {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hV : Fintype.card V ≥ 4)
    (hCV : Fintype.card C = Fintype.card V - 1)
    (u : V)
    (k : C → V) (hk_inj : Function.Injective k)
    (hk_pure : ∀ c : C, k c ∈ connectedNeighbors G u ∧ IsEndpointPure G u (k c) c)
    (c : C) :
    G.w u (k c) c c ≠ 0 := by
  obtain ⟨ v, hv₁, hv₂ ⟩ := nonzero_incident_monochrome_edge G h_mono u c;
  obtain ⟨ d, rfl ⟩ := endpoint_pure_surj G h_mono hV hCV u k hk_inj hk_pure v hv₁;
  by_cases hcd : c = d <;> simp_all +decide [ IsEndpointPure ]

/-
In a monochromatic graph with |C| = |V| - 1, every edge (u, v) with u ≠ v
    is a simple monochrome edge: there exists unique c with w(u,v,c,c) ≠ 0
    and w(u,v,a,b) = 0 for (a,b) ≠ (c,c).
-/
lemma rigidity_simple_monochrome {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hV : Fintype.card V ≥ 4)
    (hCV : Fintype.card C = Fintype.card V - 1)
    (u v : V) (huv : u ≠ v) :
    ∃! c : C, G.w u v c c ≠ 0 ∧ ∀ a b : C, (a ≠ c ∨ b ≠ c) → G.w u v a b = 0 := by
  obtain ⟨ k_u, hk_u_inj, hk_u_pure ⟩ := distinct_nonempty_endpoint_pure_neighbors G h_mono ( by
    omega ) hV u;
  obtain ⟨ c, hc ⟩ := endpoint_pure_surj G h_mono hV hCV u k_u hk_u_inj hk_u_pure v ( Ne.symm huv );
  obtain ⟨ k_v, hk_v_inj, hk_v_pure ⟩ := distinct_nonempty_endpoint_pure_neighbors G h_mono ( by
    omega ) hV v;
  obtain ⟨ d, hd ⟩ := endpoint_pure_surj G h_mono hV hCV v k_v hk_v_inj hk_v_pure u huv;
  use c;
  constructor;
  generalize_proofs at *;
  · have := hk_u_pure c; have := hk_v_pure d; simp_all +decide [ IsEndpointPure ] ;
    have := monochrome_weight_nonzero G h_mono hV hCV u k_u hk_u_inj hk_u_pure c; simp_all +decide [ IsEndpointPure ] ;
    grind +suggestions;
  · intro y hy
    have h_y_c : G.w u v y y ≠ 0 := by
      exact hy.1
    have h_y_c' : G.w u v c c ≠ 0 := by
      have := monochrome_weight_nonzero G h_mono hV hCV u k_u hk_u_inj hk_u_pure c; aesop;
    have h_y_c'' : y = c := by
      grind
    exact h_y_c''

/-
============================================================================
Theorem 5.3: Rigidity for |C| = |V| - 1
============================================================================

**Theorem 5.3 (Rigidity for |C| = |V| - 1).**
In a monochromatic graph with `|V| ≥ 4` and `|C| = |V| - 1`, every edge
is a simple monochrome edge, and the non-zero edges constitute a
1-factorization of the complete graph.
-/
theorem rigidity_one_factorization {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_mono : IsMonochromaticGraph G)
    (hV : Fintype.card V ≥ 4)
    (hCV : Fintype.card C = Fintype.card V - 1) :
    IsOneFactorization G := by
  constructor;
  · exact fun u v a => rigidity_simple_monochrome G h_mono hV hCV u v a;
  · intro u;
    obtain ⟨ k, hk_inj, hk_pure ⟩ := distinct_nonempty_endpoint_pure_neighbors G h_mono ( show Fintype.card C > 2 by omega ) hV u;
    refine' ⟨ k, hk_inj, _, _ ⟩ <;> simp_all +decide [ IsEndpointPure ];
    · intro c
      obtain ⟨hc₁, hc₂⟩ := hk_pure c
      have hc₃ : G.w u (k c) c c ≠ 0 := by
        exact monochrome_weight_nonzero G h_mono hV hCV u k hk_inj hk_pure c |> fun h => by simpa [ hCV ] using h;
      have hc₄ : ∀ a b : C, ¬a = c ∨ ¬b = c → G.w u (k c) a b = 0 := by
        have := rigidity_simple_monochrome G h_mono hV hCV u ( k c ) ( by
          exact Ne.symm ( by have := hk_pure c; exact this.1 |> fun h => by simp_all +decide [ connectedNeighbors ] ) ) ; simp_all +decide [ ExistsUnique ] ;
        grind
      exact ⟨by
      exact fun h => by simp_all +decide [ connectedNeighbors ] ;, hc₃, hc₄⟩;
    · exact fun v a => endpoint_pure_surj G h_mono hV hCV u k hk_inj hk_pure v a

/-
============================================================================
Lemma 5.4: Un-cancelled Multi-Color States in |V| > 4
============================================================================

**Lemma 5.4 (Un-cancelled Multi-Color States in |V| > 4).**
In a graph satisfying the 1-factorization property (simple monochrome edges
forming a 1-factorization of the complete graph) with `|V| > 4`, there
exists a multi-color vertex coloring `x` with non-zero amplitude `W(x) ≠ 0`.

This uses the graph-theoretic fact that the union of 3 disjoint perfect
matchings on `|V| ≥ 6` vertices contains a fourth perfect matching
distinct from each of the three.

If a 1-factorization exists (hence a perfect matching exists), |V| is even.
Combined with |V| > 4, this gives |V| ≥ 6.
-/
lemma card_V_ge_six {R : Type*} [CommRing R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (hV : Fintype.card V > 4) :
    Fintype.card V ≥ 6 := by
  -- By definition of 1-factorization, there exists a perfect matching M.
  obtain ⟨M, hM⟩ : ∃ M : Finset (Sym2 V), IsPerfectMatchingOn Finset.univ M := by
    exact ⟨ _, colorMatching_isPerfectMatchingOn G h_1fact ( Classical.choose ( show ∃ c : C, True from by
                                                                                  cases isEmpty_or_nonempty C <;> simp_all +decide [ IsOneFactorization ];
                                                                                  exact absurd ( Fintype.card_le_one_iff.mpr ( fun u v => h_1fact.1 u v ) ) ( by linarith ) ) ) ⟩;
  have h_even : Even (Fintype.card V) := by
    exact even_iff_two_dvd.mpr ( Nat.dvd_of_mod_eq_zero ( isPerfectMatchingOn_card_even hM ) );
  exact le_of_not_gt fun h => by interval_cases Fintype.card V ; contradiction;

/-
In a 1-factorization with IsDomain R, if M is a non-zero perfect matching under x,
then W G Finset.univ x = ∏ e ∈ M, evalEdge G x e.
This is because every other matching M' ≠ M contributes 0 to the sum.
-/
lemma W_eq_unique_nonzero_pm {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R) (h_1fact : IsOneFactorization G)
    (M : Finset (Sym2 V)) (x : V → C)
    (hM : IsNonZeroPerfectMatchingOn G Finset.univ M x) :
    W G Finset.univ x = ∏ e ∈ M, evalEdge G x e := by
  rw [ W, Finset.sum_eq_single M ] <;> simp_all +decide [ IsNonZeroPerfectMatchingOn ];
  intro M' hM' hne
  by_contra hprod_nonzero
  have hnonzero : IsNonZeroPerfectMatchingOn G Finset.univ M' x := by
    refine' ⟨ hM', fun e he u v huv => _ ⟩;
    exact fun h => hprod_nonzero <| Finset.prod_eq_zero he <| by unfold evalEdge; aesop;
  have heq : M' = M := by
    apply one_factorization_unique_nonzero_matching G h_1fact x M' M hnonzero ⟨ hM.1, hM.2 ⟩
  contradiction

/-
Given three pairwise-disjoint perfect matchings Ma, Mb, Mc and a fourth perfect
matching M4 ⊆ Ma ∪ Mb ∪ Mc with M4 ≠ Ma, M4 ≠ Mb, M4 ≠ Mc,
there exists one of {Ma, Mb, Mc} whose intersection with M4 is nonempty.
-/
lemma exists_shared_edge_of_fourth_matching
    (Ma Mb Mc M4 : Finset (Sym2 V))
    (hMa : IsPerfectMatchingOn Finset.univ Ma)
    (hMb : IsPerfectMatchingOn Finset.univ Mb)
    (hMc : IsPerfectMatchingOn Finset.univ Mc)
    (hM4 : IsPerfectMatchingOn Finset.univ M4)
    (h_disj_ab : Disjoint Ma Mb)
    (h_disj_ac : Disjoint Ma Mc)
    (h_disj_bc : Disjoint Mb Mc)
    (h_sub : M4 ⊆ Ma ∪ Mb ∪ Mc)
    (h_ne_a : M4 ≠ Ma) (h_ne_b : M4 ≠ Mb) (h_ne_c : M4 ≠ Mc) :
    (Ma ∩ M4).Nonempty ∨ (Mb ∩ M4).Nonempty ∨ (Mc ∩ M4).Nonempty := by
  -- Since M4 is a perfect matching, it's nonempty. Let's take an arbitrary element from M4.
  obtain ⟨e, he⟩ : ∃ e, e ∈ M4 := by
    cases isEmpty_or_nonempty V <;> simp_all +decide [ IsPerfectMatchingOn ];
    · simp_all +decide [ Finset.eq_empty_of_isEmpty ];
    · exact ExistsUnique.exists ( hM4.1 ( Classical.arbitrary V ) ) |> fun ⟨ e, he ⟩ => ⟨ e, he.1 ⟩;
  have := h_sub he; simp_all +decide [ Finset.subset_iff, IsPerfectMatchingOn ] ;
  rcases h_sub he with ( h | h | h ) <;> [ exact Or.inl ⟨ e, Finset.mem_inter_of_mem h he ⟩ ; exact Or.inr ( Or.inl ⟨ e, Finset.mem_inter_of_mem h he ⟩ ) ; exact Or.inr ( Or.inr ⟨ e, Finset.mem_inter_of_mem h he ⟩ ) ]

theorem uncancelled_multicolor_state {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (h_1fact : IsOneFactorization G)
    (hV : Fintype.card V > 4) :
    ∃ x : V → C, Multicolor x ∧ W G Finset.univ x ≠ 0 := by
  -- Step 1: Get three distinct colors
  obtain ⟨c1, c2, c3, h12, h13, h23⟩ := three_distinct_colors G h_1fact hV
  -- Step 2: Get color matchings
  let Ma := colorMatching G h_1fact c1
  let Mb := colorMatching G h_1fact c2
  let Mc := colorMatching G h_1fact c3
  -- Step 3: They are pairwise disjoint perfect matchings
  have hMa : IsPerfectMatchingOn Finset.univ Ma := (colorMatching_isNonZero G h_1fact c1).1
  have hMb : IsPerfectMatchingOn Finset.univ Mb := (colorMatching_isNonZero G h_1fact c2).1
  have hMc : IsPerfectMatchingOn Finset.univ Mc := (colorMatching_isNonZero G h_1fact c3).1
  have h_disj_ab : Disjoint Ma Mb := colorMatching_disjoint G h_1fact c1 c2 h12
  have h_disj_ac : Disjoint Ma Mc := colorMatching_disjoint G h_1fact c1 c3 h13
  have h_disj_bc : Disjoint Mb Mc := colorMatching_disjoint G h_1fact c2 c3 h23
  -- Step 4: Get a fourth matching from cubic_graph_fourth_matching
  have hV6 : Fintype.card V ≥ 6 := card_V_ge_six G h_1fact hV
  obtain ⟨M4, hM4_pm, hM4_sub, hM4_ne_a, hM4_ne_b, hM4_ne_c⟩ :=
    cubic_graph_fourth_matching hV6 Ma Mb Mc hMa hMb hMc h_disj_ab h_disj_ac h_disj_bc
  -- Step 5: M4 shares an edge with some color matching
  have hM4 : IsPerfectMatchingOn Finset.univ M4 := hM4_pm
  obtain h_shared | h_shared | h_shared :=
    exists_shared_edge_of_fourth_matching Ma Mb Mc M4 hMa hMb hMc hM4
      h_disj_ab h_disj_ac h_disj_bc hM4_sub hM4_ne_a hM4_ne_b hM4_ne_c
  -- All three cases are symmetric; handle each
  all_goals {
    -- Extract the coloring from M4
    let col := extractMatchingColoring G M4 h_1fact hM4
    let x := col.val
    use x
    refine ⟨?_, ?_⟩
    -- Multicolor: by multicolor_of_shared_edge
    first
    | exact multicolor_of_shared_edge G h_1fact _ M4 hMa hM4 c1 rfl
        h_shared (Ne.symm hM4_ne_a)
    | exact multicolor_of_shared_edge G h_1fact _ M4 hMb hM4 c2 rfl
        h_shared (Ne.symm hM4_ne_b)
    | exact multicolor_of_shared_edge G h_1fact _ M4 hMc hM4 c3 rfl
        h_shared (Ne.symm hM4_ne_c)
    -- W(x) ≠ 0
    all_goals {
      rw [W_eq_unique_nonzero_pm G h_1fact M4 x col.property]
      exact nonzero_pm_prod_ne_zero G M4 x col.property
    }
  }

/-
============================================================================
Corollary 5.5: Non-existence for |C| ≥ |V| - 1 and |V| > 4
============================================================================

**Corollary 5.5, Case 1 (|C| > |V| - 1).**
No monochromatic graph exists when `|C| > |V| - 1` and `|V| ≥ 4`,
because by Corollary 5.2 (`distinct_nonempty_endpoint_pure_neighbors`),
every vertex would need more distinct neighbors than exist in the graph.
-/
theorem no_monochromatic_graph_too_many_colors {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (hV : Fintype.card V ≥ 4)
    (hC : Fintype.card C > 2)
    (hCV : Fintype.card C > Fintype.card V - 1) :
    ¬ IsMonochromaticGraph G := by
  intro hG;
  obtain ⟨k, hk_inj, hk⟩ : ∃ k : C → V, Function.Injective k ∧ ∀ c, k c ∈ connectedNeighbors G (Classical.choose (Finset.card_pos.mp (by linarith : 0 < Fintype.card V))) ∧ IsEndpointPure G (Classical.choose (Finset.card_pos.mp (by linarith : 0 < Fintype.card V))) (k c) c := by
    apply distinct_nonempty_endpoint_pure_neighbors G hG hC hV (Classical.choose (Finset.card_pos.mp (by linarith : 0 < Fintype.card V)));
  have := Finset.card_le_card ( show Finset.image k Finset.univ ⊆ Finset.univ.erase ( Classical.choose ( Finset.card_pos.mp ( by linarith : 0 < Fintype.card V ) ) ) from Finset.image_subset_iff.mpr fun c _ => Finset.mem_erase_of_ne_of_mem ( by have := hk c; exact this.1 |> fun x => by have := connectedNeighbors_subset G ( Classical.choose ( Finset.card_pos.mp ( by linarith : 0 < Fintype.card V ) ) ) x; aesop ) ( Finset.mem_univ _ ) ) ; simp_all +decide [ Finset.card_image_of_injective _ hk_inj ] ; omega;

/-
**Corollary 5.5, Case 2 (|C| = |V| - 1, |V| > 4).**
No monochromatic graph exists when `|C| = |V| - 1` and `|V| > 4`,
because by rigidity (Theorem 5.3) the graph must be a 1-factorization,
but by Lemma 5.4 such a graph admits un-cancelled multi-color amplitudes.
-/
theorem no_monochromatic_graph_critical_colors {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (hV : Fintype.card V > 4)
    (hCV : Fintype.card C = Fintype.card V - 1) :
    ¬ IsMonochromaticGraph G := by
  intro h_mono_mono;
  obtain ⟨ x, hx₁, hx₂ ⟩ := uncancelled_multicolor_state G ( rigidity_one_factorization G h_mono_mono ( by omega ) hCV ) hV;
  exact hx₂ ( h_mono_mono.2 x hx₁ )

/-
**Corollary 5.5 (Combined Non-existence for |C| ≥ |V| - 1 and |V| > 4).**
No monochromatic graph exists for `|V| > 4` and `|C| ≥ |V| - 1`.
-/
theorem no_monochromatic_graph_large {R : Type*} [CommRing R] [IsDomain R]
    (G : VCGraph V C R)
    (hV : Fintype.card V > 4)
    (hCV : Fintype.card C ≥ Fintype.card V - 1) :
    ¬ IsMonochromaticGraph G := by
  by_cases h_eq : Fintype.card C = Fintype.card V - 1;
  · exact no_monochromatic_graph_critical_colors G hV h_eq;
  · -- Apply the hypothesis `no_monochromatic_graph_too_many_colors` with the given conditions.
    apply no_monochromatic_graph_too_many_colors;
    · exact le_of_lt hV;
    · omega;
    · exact lt_of_le_of_ne hCV ( Ne.symm h_eq )

end

