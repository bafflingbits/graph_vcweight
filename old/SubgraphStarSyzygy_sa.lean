
import Mathlib

-- quiet linter while developing
set_option linter.unusedVariables false

/-
  VCWeight/SubgraphStar.lean
  Formalization of the Generalized Subgraph-Star Syzygy.
  Based on Section 6 of "Global Star Syzygies and Structural Rigidity
  in Monochromatic Graphs".
-/


open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]


-- ===========================================

/-- A vertex coloring assigns a color to each vertex. -/
abbrev Coloring (V C : Type*) := V → C

/-- An edge weight function assigns a complex weight to each edge parameterized
    by endpoint colors. `w v₁ v₂ c₁ c₂` is the weight of the edge from v₁ to v₂
    with color c₁ at v₁ and c₂ at v₂. -/
abbrev EdgeWeight (V C : Type*) := V → V → C → C → ℂ

/-- A weight function is symmetric if `w v₁ v₂ c₁ c₂ = w v₂ v₁ c₂ c₁`
    (undirected edge symmetry). -/
def IsSymmetricWeight (w : EdgeWeight V C) : Prop :=
  ∀ v1 v2 c1 c2, w v1 v2 c1 c2 = w v2 v1 c2 c1

/-- The weight of a specific edge under a coloring. -/
noncomputable def edgeWeightPair (w : EdgeWeight V C) (x : Coloring V C) (u v : V) : ℂ :=
  w u v (x u) (x v)

set_option linter.unusedSectionVars false in
lemma edgeWeightPair_symm {w : EdgeWeight V C} (hw : IsSymmetricWeight w)
    (x : Coloring V C) (u v : V) :
    edgeWeightPair w x u v = edgeWeightPair w x v u := by
  dsimp [edgeWeightPair]
  exact hw u v (x u) (x v)

/-- Edge weight lifted to `Sym2 V` using the symmetry property. -/
noncomputable def edgeWeight (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x : Coloring V C) : Sym2 V → ℂ :=
  Sym2.lift ⟨edgeWeightPair w x, edgeWeightPair_symm hw x⟩

/-- A monochrome coloring assigns the same color to every vertex. -/
def IsMonochrome (x : Coloring V C) : Prop :=
  ∀ u v : V, x u = x v

/-- The constant coloring assigning color `a` to every vertex. -/
noncomputable def monoColoring (a : C) : Coloring V C := fun _ => a

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma isMono_monoColoring (a : C) : IsMonochrome (monoColoring a : Coloring V C) := by
  intro u v; rfl

-- ===========================================

/-- A perfect matching on a vertex set `U`: every vertex in `U` is incident to
    exactly one edge in `M`, all edge endpoints lie in `U`, and there are no
    self-loops. -/
def IsPerfectMatchingOn (U : Finset V) (M : Finset (Sym2 V)) : Prop :=
  (∀ v ∈ U, ∃! e, e ∈ M ∧ v ∈ e) ∧
  (∀ e ∈ M, ∀ v, v ∈ e → v ∈ U) ∧
  (∀ v : V, Sym2.mk (v, v) ∉ M)

/-- The set of all perfect matchings on a vertex set `U`. -/
noncomputable def perfectMatchingsOn (U : Finset V) : Finset (Finset (Sym2 V)) :=
  (Finset.univ : Finset (Sym2 V)).powerset.filter (fun M => IsPerfectMatchingOn U M)

/-- The perfect matching amplitude restricted to a vertex subset `U`. -/
noncomputable def W_on (U : Finset V) (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x : Coloring V C) : ℂ :=
  ∑ P ∈ perfectMatchingsOn U, ∏ e ∈ P, edgeWeight w hw x e

/-- A perfect matching on the full vertex set. -/
def IsPerfectMatching (M : Finset (Sym2 V)) : Prop :=
  IsPerfectMatchingOn Finset.univ M

/-- The set of all perfect matchings on the full vertex set. -/
noncomputable def perfectMatchings (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Finset (Sym2 V)) :=
  perfectMatchingsOn Finset.univ

/-- The full perfect matching amplitude. -/
noncomputable def W (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x : Coloring V C) : ℂ :=
  W_on Finset.univ w hw x

-- ===========================================

/-- A graph is *monochromatic* if `W(x) = 1` for every monochrome coloring
    and `W(x) = 0` for every non-monochrome coloring. -/
def IsMonochromaticGraph (w : EdgeWeight V C) (hw : IsSymmetricWeight w) : Prop :=
  (∀ x : Coloring V C, IsMonochrome x → W w hw x = 1) ∧
  (∀ x : Coloring V C, ¬IsMonochrome x → W w hw x = 0)

/-! ### Disconnected and connected vertices -/

/-- The set of vertices in `V \ {s}` that are completely disconnected from `s`
    (all edge weights to `s` are zero). -/
noncomputable def disconnectedVertices (w : EdgeWeight V C) (s : V) : Finset V :=
  (Finset.univ.erase s).filter (fun v => ∀ a b : C, w s v a b = 0)

/-- The set of vertices in `V \ {s}` that are connected to `s` by at least one
    non-zero edge weight. This is `N \ D` in the paper. -/
noncomputable def connectedNeighbors (w : EdgeWeight V C) (s : V) : Finset V :=
  (Finset.univ.erase s) \ disconnectedVertices w s

omit [DecidableEq C] in
lemma mem_connectedNeighbors_iff (w : EdgeWeight V C) (s v : V) :
    v ∈ connectedNeighbors w s ↔
      v ≠ s ∧ ∃ a b : C, w s v a b ≠ 0 := by
  constructor
  · intro hv
    simp only [connectedNeighbors, disconnectedVertices, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_erase, Finset.mem_univ] at hv
    obtain ⟨⟨hvs, _⟩, hconn⟩ := hv
    refine ⟨hvs, ?_⟩
    by_contra h
    push_neg at h
    exact hconn ⟨⟨hvs, trivial⟩, h⟩
  · intro ⟨hvs, a, b, hab⟩
    simp only [connectedNeighbors, disconnectedVertices, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_erase, Finset.mem_univ]
    exact ⟨⟨hvs, trivial⟩, fun ⟨_, hall⟩ => hab (hall a b)⟩

omit [DecidableEq C] in
lemma connectedNeighbors_subset (w : EdgeWeight V C) (s : V) :
    connectedNeighbors w s ⊆ Finset.univ.erase s :=
  Finset.sdiff_subset

/-! ### Endpoint-pure edges -/

/-- An edge `(u, v)` is *endpoint-pure for color `c` at `v`* if the only
    non-zero weights on that edge have second color equal to `c`. -/
def IsEndpointPure (w : EdgeWeight V C) (u v : V) (c : C) : Prop :=
  ∀ a : C, ∀ b : C, b ≠ c → w u v a b = 0

/-- An edge `(u, v)` is *bi-pure for color `c`* if the only non-zero weight
    is `w(u, v, c, c)`. -/
def IsBiPure (w : EdgeWeight V C) (u v : V) (c : C) : Prop :=
  ∀ a b : C, (a ≠ c ∨ b ≠ c) → w u v a b = 0

/-- The linear functional `P_{v,y} = ∑_m z_m · w(s, v, m, y)`, which arises
    in the evaluation of the monochrome states in the conditional syzygy. -/
noncomputable def P_edge (w : EdgeWeight V C) (s v : V) (z : C → ℂ) (y : C) : ℂ :=
  ∑ m : C, z m * w s v m y

-- ===========================================

noncomputable section

/-! ### Validity: inserting an edge preserves the matching property -/

lemma perfectMatching_insert (s u : V) (P' : Finset (Sym2 V))
    (hu : u ∈ Finset.univ.erase s)
    (hP' : P' ∈ perfectMatchingsOn ((Finset.univ.erase s).erase u)) :
    insert (Sym2.mk (s, u)) P' ∈ perfectMatchingsOn Finset.univ := by
  rw [perfectMatchingsOn, Finset.mem_filter, Finset.mem_powerset] at hP' ⊢
  obtain ⟨_, h_unique_P', h_subset_P', h_noloop_P'⟩ := hP'
  rw [Finset.mem_erase] at hu
  have hus : u ≠ s := hu.1
  refine ⟨Finset.subset_univ _, ?_⟩
  constructor
  · intro v _
    by_cases hvs : v = s
    · use Sym2.mk (s, u)
      constructor
      · exact ⟨Finset.mem_insert_self _ _, by rw [hvs]; exact Sym2.mem_mk_left s u⟩
      · rintro e ⟨he_in, he_v⟩
        cases Finset.mem_insert.mp he_in with
        | inl h_eq => exact h_eq
        | inr h_in_P =>
          have h_sub := h_subset_P' e h_in_P s
          rw [hvs] at he_v
          have h_s_in := h_sub he_v
          rw [Finset.mem_erase, Finset.mem_erase] at h_s_in
          exact False.elim (h_s_in.2.1 rfl)
    · by_cases hvu : v = u
      · use Sym2.mk (s, u)
        constructor
        · exact ⟨Finset.mem_insert_self _ _, by rw [hvu]; exact Sym2.mem_mk_right s u⟩
        · rintro e ⟨he_in, he_v⟩
          cases Finset.mem_insert.mp he_in with
          | inl h_eq => exact h_eq
          | inr h_in_P =>
            have h_sub := h_subset_P' e h_in_P u
            rw [hvu] at he_v
            have h_u_in := h_sub he_v
            rw [Finset.mem_erase, Finset.mem_erase] at h_u_in
            exact False.elim (h_u_in.1 rfl)
      · have hv_in : v ∈ ((Finset.univ.erase s).erase u) := by
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨hvu, hvs, Finset.mem_univ v⟩
        obtain ⟨e', ⟨he'_in, he'_v⟩, he'_uniq⟩ := h_unique_P' v hv_in
        use e'
        constructor
        · exact ⟨Finset.mem_insert_of_mem he'_in, he'_v⟩
        · rintro e ⟨he_in, he_v⟩
          cases Finset.mem_insert.mp he_in with
          | inl h_eq =>
            have hv_su : v ∈ Sym2.mk (s, u) := by rw [← h_eq]; exact he_v
            rcases Sym2.mem_iff.mp hv_su with rfl | rfl
            · exact False.elim (hvs rfl)
            · exact False.elim (hvu rfl)
          | inr h_in_P =>
            exact he'_uniq e ⟨h_in_P, he_v⟩
  constructor
  · intro e _ v _
    exact Finset.mem_univ v
  · intro v
    rw [Finset.mem_insert]
    push_neg
    constructor
    · intro h_eq
      have hs_in_edge : s ∈ Sym2.mk (v, v) := by rw [h_eq]; exact Sym2.mem_mk_left s u
      have hu_in_edge : u ∈ Sym2.mk (v, v) := by rw [h_eq]; exact Sym2.mem_mk_right s u
      have hsv : s = v := by
        cases Sym2.mem_iff.mp hs_in_edge with | inl h => exact h | inr h => exact h
      have huv : u = v := by
        cases Sym2.mem_iff.mp hu_in_edge with | inl h => exact h | inr h => exact h
      exact hus (huv.trans hsv.symm)
    · exact h_noloop_P' v

/-! ### Finding the neighbor of the anchor -/

lemma perfectMatching_has_neighbor (s : V) (P : Finset (Sym2 V))
    (hP : P ∈ perfectMatchingsOn Finset.univ) :
    ∃ u ∈ Finset.univ.erase s, Sym2.mk (s, u) ∈ P := by
  rw [perfectMatchingsOn, Finset.mem_filter] at hP
  obtain ⟨_, h_unique, _, h_noloop⟩ := hP
  obtain ⟨e, ⟨he_in, hs_in_e⟩, _⟩ := h_unique s (Finset.mem_univ s)
  revert he_in hs_in_e
  refine Sym2.inductionOn e (fun v1 v2 => ?_)
  intro he_in hs_in_e
  cases Sym2.mem_iff.mp hs_in_e with
  | inl h1 =>
    use v2
    have h_neq : v2 ≠ s := by
      intro h_eq; rw [← h1, h_eq] at he_in; exact h_noloop s he_in
    constructor
    · rw [Finset.mem_erase]; exact ⟨h_neq, Finset.mem_univ v2⟩
    · rw [← h1] at he_in; exact he_in
  | inr h2 =>
    use v1
    have h_neq : v1 ≠ s := by
      intro h_eq; rw [← h2, h_eq] at he_in
      have : Sym2.mk (s, s) ∈ P := by rwa [Sym2.eq_swap] at he_in
      exact h_noloop s this
    constructor
    · rw [Finset.mem_erase]; exact ⟨h_neq, Finset.mem_univ v1⟩
    · rw [← h2] at he_in; rwa [Sym2.eq_swap] at he_in

/-! ### Erasing the anchor edge yields a sub-matching -/

lemma perfectMatching_erase (s u : V) (P : Finset (Sym2 V))
    (hP : P ∈ perfectMatchingsOn Finset.univ)
    (h_edge : Sym2.mk (s, u) ∈ P) :
    P.erase (Sym2.mk (s, u)) ∈ perfectMatchingsOn ((Finset.univ.erase s).erase u) := by
  rw [perfectMatchingsOn, Finset.mem_filter, Finset.mem_powerset] at hP ⊢
  obtain ⟨h_sub_univ, h_unique, h_subset, h_noloop⟩ := hP
  have hus : u ≠ s := by
    intro hus_eq
    rw [hus_eq] at h_edge
    exact h_noloop s h_edge
  refine ⟨Finset.subset_univ _, ?_⟩
  constructor
  · intro v hv
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    obtain ⟨hvu, hvs, _⟩ := hv
    obtain ⟨e, ⟨he_in, he_v⟩, he_uniq⟩ := h_unique v (Finset.mem_univ v)
    have he_neq : e ≠ Sym2.mk (s, u) := by
      intro he_eq
      rw [he_eq] at he_v
      rcases Sym2.mem_iff.mp he_v with rfl | rfl
      · exact hvs rfl
      · exact hvu rfl
    use e
    constructor
    · exact ⟨Finset.mem_erase.mpr ⟨he_neq, he_in⟩, he_v⟩
    · intro e' ⟨he'_in, he'_v⟩
      have he'_in_P := (Finset.mem_erase.mp he'_in).2
      exact (he_uniq e' ⟨he'_in_P, he'_v⟩).trans (he_uniq e ⟨he_in, he_v⟩).symm
  constructor
  · intro e he v hv
    have he_in_P := (Finset.mem_erase.mp he).2
    have he_neq : e ≠ Sym2.mk (s, u) := (Finset.mem_erase.mp he).1
    have hvs : v ≠ s := by
      intro hvs_eq
      obtain ⟨_, _, hs_uniq⟩ := h_unique s (Finset.mem_univ s)
      have he_eq_es := hs_uniq e ⟨he_in_P, by rw [hvs_eq] at hv; exact hv⟩
      have hsu_eq_es := hs_uniq (Sym2.mk (s, u)) ⟨h_edge, Sym2.mem_mk_left s u⟩
      exact he_neq (he_eq_es.trans hsu_eq_es.symm)
    have hvu : v ≠ u := by
      intro hvu_eq
      obtain ⟨_, _, hu_uniq⟩ := h_unique u (Finset.mem_univ u)
      have he_eq_eu := hu_uniq e ⟨he_in_P, by rw [hvu_eq] at hv; exact hv⟩
      have hsu_eq_eu := hu_uniq (Sym2.mk (s, u)) ⟨h_edge, Sym2.mem_mk_right s u⟩
      exact he_neq (he_eq_eu.trans hsu_eq_eu.symm)
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨hvu, hvs, Finset.mem_univ v⟩
  · intro v
    exact h_noloop v ∘ Finset.mem_of_mem_erase

/-! ### Injectivity of the insert map -/

lemma perfectMatching_insert_inj (s u1 u2 : V) (P1' P2' : Finset (Sym2 V))
    (hu1 : u1 ∈ Finset.univ.erase s) (hu2 : u2 ∈ Finset.univ.erase s)
    (hP1' : P1' ∈ perfectMatchingsOn ((Finset.univ.erase s).erase u1))
    (hP2' : P2' ∈ perfectMatchingsOn ((Finset.univ.erase s).erase u2))
    (h_eq : insert (Sym2.mk (s, u1)) P1' = insert (Sym2.mk (s, u2)) P2') :
    u1 = u2 ∧ P1' = P2' := by
  rw [perfectMatchingsOn, Finset.mem_filter] at hP1' hP2'
  obtain ⟨_, _, h_sub1, _⟩ := hP1'
  obtain ⟨_, _, h_sub2, _⟩ := hP2'
  rw [Finset.mem_erase] at hu1
  have hus1 : u1 ≠ s := hu1.1
  have he1_in_RHS : Sym2.mk (s, u1) ∈ insert (Sym2.mk (s, u2)) P2' := by
    rw [← h_eq]; exact Finset.mem_insert_self _ _
  have h_u1_eq_u2 : u1 = u2 := by
    cases Finset.mem_insert.mp he1_in_RHS with
    | inl h_edge_eq =>
      have hu1_in : u1 ∈ Sym2.mk (s, u2) := by
        rw [← h_edge_eq]; exact Sym2.mem_mk_right s u1
      rcases Sym2.mem_iff.mp hu1_in with rfl | rfl
      · exact False.elim (hus1 rfl)
      · rfl
    | inr h_in_P2 =>
      have h_s_in_sub := h_sub2 (Sym2.mk (s, u1)) h_in_P2 s (Sym2.mem_mk_left s u1)
      rw [Finset.mem_erase, Finset.mem_erase] at h_s_in_sub
      exact False.elim (h_s_in_sub.2.1 rfl)
  subst h_u1_eq_u2
  have h_e_not_in_P1 : Sym2.mk (s, u1) ∉ P1' := by
    intro h_in
    have h_s_in_sub := h_sub1 (Sym2.mk (s, u1)) h_in s (Sym2.mem_mk_left s u1)
    rw [Finset.mem_erase, Finset.mem_erase] at h_s_in_sub
    exact h_s_in_sub.2.1 rfl
  have h_e_not_in_P2 : Sym2.mk (s, u1) ∉ P2' := by
    intro h_in
    have h_s_in_sub := h_sub2 (Sym2.mk (s, u1)) h_in s (Sym2.mem_mk_left s u1)
    rw [Finset.mem_erase, Finset.mem_erase] at h_s_in_sub
    exact h_s_in_sub.2.1 rfl
  have h_erase : (insert (Sym2.mk (s, u1)) P1').erase (Sym2.mk (s, u1)) =
      (insert (Sym2.mk (s, u1)) P2').erase (Sym2.mk (s, u1)) := by
    rw [h_eq]
  rw [Finset.erase_insert h_e_not_in_P1, Finset.erase_insert h_e_not_in_P2] at h_erase
  exact ⟨rfl, h_erase⟩

/-! ### Sum over matchings partitioned by anchor neighbor -/

lemma sum_matchings_partition (s : V) (f : Finset (Sym2 V) → ℂ) :
    ∑ P ∈ perfectMatchingsOn Finset.univ, f P =
      ∑ u ∈ Finset.univ.erase s,
        ∑ P' ∈ perfectMatchingsOn ((Finset.univ.erase s).erase u),
          f (insert (Sym2.mk (s, u)) P') := by
  have h_sigma :
      (∑ u ∈ Finset.univ.erase s,
        ∑ P' ∈ perfectMatchingsOn ((Finset.univ.erase s).erase u),
          f (insert (Sym2.mk (s, u)) P')) =
      ∑ x ∈ (Finset.univ.erase s).sigma
          (fun u => perfectMatchingsOn ((Finset.univ.erase s).erase u)),
        f (insert (Sym2.mk (s, x.1)) x.2) := by
    exact (Finset.sum_sigma (Finset.univ.erase s)
      (fun u => perfectMatchingsOn ((Finset.univ.erase s).erase u))
      (fun x => f (insert (Sym2.mk (s, x.1)) x.2))).symm
  rw [h_sigma]
  have h_bij :
      (∑ x ∈ (Finset.univ.erase s).sigma
          (fun u => perfectMatchingsOn ((Finset.univ.erase s).erase u)),
        f (insert (Sym2.mk (s, x.1)) x.2)) =
      ∑ P ∈ perfectMatchingsOn Finset.univ, f P := by
    apply Finset.sum_bij (fun x _ => insert (Sym2.mk (s, x.1)) x.2)
    · intro x hx
      have hu := (Finset.mem_sigma.mp hx).1
      have hP' := (Finset.mem_sigma.mp hx).2
      exact perfectMatching_insert s x.1 x.2 hu hP'
    · rintro ⟨u1, P1'⟩ hx1 ⟨u2, P2'⟩ hx2 h_eq
      have hu1 := (Finset.mem_sigma.mp hx1).1
      have hP1' := (Finset.mem_sigma.mp hx1).2
      have hu2 := (Finset.mem_sigma.mp hx2).1
      have hP2' := (Finset.mem_sigma.mp hx2).2
      obtain ⟨rfl, rfl⟩ := perfectMatching_insert_inj s u1 u2 P1' P2' hu1 hu2 hP1' hP2' h_eq
      rfl
    · intro P hP
      obtain ⟨u, hu, h_edge⟩ := perfectMatching_has_neighbor s P hP
      have h_erase := perfectMatching_erase s u P hP h_edge
      use Sigma.mk u (P.erase (Sym2.mk (s, u)))
      have h_in_sigma :
          (Sigma.mk u (P.erase (Sym2.mk (s, u)))) ∈
            (Finset.univ.erase s).sigma
              (fun u => perfectMatchingsOn ((Finset.univ.erase s).erase u)) := by
        rw [Finset.mem_sigma]
        exact ⟨hu, h_erase⟩
      use h_in_sigma
      exact Finset.insert_erase h_edge
    · intro x hx; rfl
  exact h_bij.symm

/-! ### Product weight decomposition -/

lemma prod_weight_insert (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x : Coloring V C) (s u : V) (P' : Finset (Sym2 V))
    (h_disjoint : Sym2.mk (s, u) ∉ P') :
    ∏ e ∈ insert (Sym2.mk (s, u)) P', edgeWeight w hw x e =
      (w s u (x s) (x u)) * ∏ e ∈ P', edgeWeight w hw x e := by
  rw [Finset.prod_insert h_disjoint]
  dsimp [edgeWeight, edgeWeightPair]

/-! ### The edge-subgraph expansion lemma -/

lemma edge_subgraph_expansion
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w) (x : Coloring V C) (s : V) :
    W_on Finset.univ w hw x =
      ∑ u ∈ Finset.univ.erase s,
        (w s u (x s) (x u)) * W_on ((Finset.univ.erase s).erase u) w hw x := by
  unfold W_on
  rw [sum_matchings_partition s (fun P => ∏ e ∈ P, edgeWeight w hw x e)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P' hP' => ?_)
  have h_disjoint : Sym2.mk (s, u) ∉ P' := by
    intro h_in
    have h_subset := (Finset.mem_filter.mp hP').right.right.left (Sym2.mk (s, u)) h_in s
    have h_s_in_subset := h_subset (Sym2.mem_mk_left s u)
    rw [Finset.mem_erase, Finset.mem_erase] at h_s_in_subset
    exact h_s_in_subset.2.1 rfl
  exact prod_weight_insert w hw x s u P' h_disjoint

end

-- ===========================================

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

end

-- ===========================================

noncomputable section

/-!
### Extended T-Edge
-/

/-- The extended T-edge evaluates all alternative color choices across the edge. -/
def T_edge_pair (w : EdgeWeight V C) (u v : V) (x : Coloring V C)
    (Λ : OrientedChoiceVars V C) : ℂ :=
  ∑ a ∈ (Finset.univ : Finset C).erase (x u),
    ∑ b ∈ (Finset.univ : Finset C).erase (x v),
      Λ.val u (x u) a * Λ.val v (x v) b * w u v a b

omit [Fintype V] [DecidableEq V] in
/-- The T-edge pair is symmetric if the underlying weight is symmetric. -/
lemma T_edge_pair_symm (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (u v : V) (x : Coloring V C) (Λ : OrientedChoiceVars V C) :
    T_edge_pair w u v x Λ = T_edge_pair w v u x Λ := by
  unfold T_edge_pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hw u v a b]
  ring

/-- The T-edge lifted to Sym2 V. -/
def T_edge (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x : Coloring V C) (Λ : OrientedChoiceVars V C) : Sym2 V → ℂ :=
  Sym2.lift ⟨fun u v => T_edge_pair w u v x Λ, fun u v => T_edge_pair_symm w hw u v x Λ⟩

/-!
### Independence Properties of the T-Edge
-/

omit [Fintype V] in
/-- The T-edge does not depend on x(p) for p ∉ {u, v}. -/
lemma T_edge_pair_update_ne (w : EdgeWeight V C) (u v p : V) (hpu : p ≠ u) (hpv : p ≠ v)
    (x : Coloring V C) (c : C) (Λ : OrientedChoiceVars V C) :
    T_edge_pair w u v (Function.update x p c) Λ = T_edge_pair w u v x Λ := by
  unfold T_edge_pair
  -- Because p ≠ u, evaluating the updated coloring at u just gives x(u).
  -- Same for v. We use hpu.symm to flip p ≠ u into u ≠ p to match the signature.
  rw [Function.update_of_ne hpu.symm, Function.update_of_ne hpv.symm]

omit [Fintype V] in
lemma T_edge_update_ne (w : EdgeWeight V C) (hw : IsSymmetricWeight w) (e : Sym2 V) (p : V)
    (hp : p ∉ e) (x : Coloring V C) (c : C) (Λ : OrientedChoiceVars V C) :
    T_edge w hw (Function.update x p c) Λ e = T_edge w hw x Λ e := by
  -- Destruct the Sym2 edge into its constituent vertices (u, v)
  revert hp
  refine Sym2.ind (fun u v => ?_) e
  intro hp

  -- Translate the topological statement p ∉ {u, v} into inequalities
  rw [Sym2.mem_iff] at hp
  push_neg at hp

  -- Unfold the Sym2.lift definition of T_edge to expose T_edge_pair
  dsimp [T_edge]

  -- Apply our helper lemma using the extracted inequalities
  exact T_edge_pair_update_ne w u v p hp.1 hp.2 x c Λ

/-!
### Extended Subgraph Amplitude
-/

/-- The extended subgraph amplitude W^T(U, x) over all perfect matchings on U. -/
def W_T (U : Finset V) (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x : Coloring V C) (Λ : OrientedChoiceVars V C) : ℂ :=
  ∑ M ∈ perfectMatchingsOn U, ∏ e ∈ M, T_edge w hw x Λ e

/-- W^T(U, x) does not depend on x(p) for p ∉ U. -/
lemma W_T_update_ne (U : Finset V) (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (p : V) (hp : p ∉ U) (x : Coloring V C) (c : C) (Λ : OrientedChoiceVars V C) :
    W_T U w hw (Function.update x p c) Λ = W_T U w hw x Λ := by
  unfold W_T
  refine Finset.sum_congr rfl fun M hM => ?_
  refine Finset.prod_congr rfl fun e he => ?_

  -- Extract the topological guarantee that the edge is strictly bounded by U
  have h_closed : ∀ v ∈ e, v ∈ U := (Finset.mem_filter.mp hM).2.2.1 e he

  -- Use that guarantee to prove p cannot be an endpoint of e
  have hp_notin_e : p ∉ e := by
    intro hp_in_e
    exact hp (h_closed p hp_in_e)

  -- Apply our previous edge-level independence lemma
  exact T_edge_update_ne w hw e p hp_notin_e x c Λ

/-!
### Polynomial Generator and the Syzygy
-/

/-- The polynomial generator f_{2k}(x).

Note: While this generator is algebraically valid for any integer k, the resulting
syzygy is only structurally non-trivial for the bound 0 ≤ 2k ≤ |V| - 4.
- If 2k ≥ |V|, U requires an even size larger than |V \ {s}|, so the subset filter
  is empty, f_{2k} = 0, and the syzygy evaluates to a trivial 0 = 0.
- If 2k = |V| - 2, then |N \ U| = 1, meaning there is exactly one star vertex.
  The function reduces to an extended edge-subgraph expansion of the anchor s,
  which identically vanishes over the color space without yielding new constraints.
-/
def f_subgraph_star (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s : V) (k : ℕ) (x : Coloring V C) (z : C → ℂ) (Λ : OrientedChoiceVars V C) : ℂ :=
  let N := Finset.univ.erase s
  z (x s) * ∑ U ∈ N.powerset.filter (fun U => U.card = 2 * k),
    W_T U w hw x Λ * ∏ v ∈ N \ U, R_edge w s v x z Λ


/-!
================================================================================
1. THE ALTERNATING PATH ENGINE (PHASE 1)
Purpose: A clean, inductive representation of a strictly alternating path
anchored at a starting vertex.
================================================================================
-/

/-- An alternating path starting with an edge from M1, then M2, then M1, etc.
    By making M1 and M2 indices (after the colon), we can swap them in the
    recursive step to strictly enforce alternation. -/
inductive AlternatingPath : Finset (Sym2 V) → Finset (Sym2 V) → List V → Prop
| singleton (M1 M2 : Finset (Sym2 V)) (v : V) : AlternatingPath M1 M2 [v]
| step (M1 M2 : Finset (Sym2 V)) (u v : V) (vs : List V)
    (he : Sym2.mk (u, v) ∈ M1)
    (hrest : AlternatingPath M2 M1 (v :: vs)) : -- Swaps M1 and M2 for the next step!
    AlternatingPath M1 M2 (u :: v :: vs)

/-- The set of vertices contained in the path. -/
def pathVertices (P : List V) : Finset V :=
  P.toFinset

/-- Recursively extracts the edges of the path into a geometric Finset.
    Lean 4 natively accepts this structural recursion. -/
def pathEdges : List V → Finset (Sym2 V)
| [] => ∅
| [_] => ∅
| u :: v :: vs => insert (Sym2.mk (u, v)) (pathEdges (v :: vs))


/-!
================================================================================
2. PATH SURGERY TOOLKIT (PHASE 2)
Purpose: Lemmas to slice, dice, and swap edges along the alternating path.
================================================================================
-/

/-- Path Surgery: Swaps the edge affiliations strictly along the path (M ⊕ E(P)).
    Using explicit symmetric difference: (M \ E) ∪ (E \ M). -/
def swapPathEdges (M : Finset (Sym2 V)) (P : List V) : Finset (Sym2 V) :=
  (M \ pathEdges P) ∪ (pathEdges P \ M)

omit [Fintype V] in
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

omit [Fintype V] in
/-- Appending an edge to an Odd-length alternating path.
    Since it starts with M1, and has odd length (e.g., 1, 3, 5 vertices, meaning 0, 2, 4 edges),
    the NEXT edge must be drawn from M1. -/
lemma alternatingPath_snoc_odd (M1 M2 : Finset (Sym2 V)) (P : List V) (v u : V)
    (h_alt : AlternatingPath M1 M2 (P ++ [v])) (h_odd : Odd (P ++ [v]).length)
    (he : Sym2.mk (v, u) ∈ M1) :
    AlternatingPath M1 M2 ((P ++ [v]) ++ [u]) := by
  exact (alternatingPath_snoc_helper h_alt).1 P v rfl u h_odd he

omit [Fintype V] in
/-- Appending an edge to an Even-length alternating path.
    Since it starts with M1, and has even length (e.g., 2, 4 vertices, meaning 1, 3 edges),
    the NEXT edge must be drawn from M2. -/
lemma alternatingPath_snoc_even (M1 M2 : Finset (Sym2 V)) (P : List V) (v u : V)
    (h_alt : AlternatingPath M1 M2 (P ++ [v])) (h_even : Even (P ++ [v]).length)
    (he : Sym2.mk (v, u) ∈ M2) :
    AlternatingPath M1 M2 ((P ++ [v]) ++ [u]) := by
  exact (alternatingPath_snoc_helper h_alt).2 P v rfl u h_even he

omit [Fintype V] in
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

omit [Fintype V] in
/-- Reversing an alternating path swaps the starting matching.
    If P alternates M1 then M2, and has odd length, reversing it starts with M2. -/
lemma alternatingPath_reverse (M1 M2 : Finset (Sym2 V)) (P : List V)
    (h_alt : AlternatingPath M1 M2 P) (h_odd : Odd P.length) :
    AlternatingPath M2 M1 P.reverse := by
  exact (alternatingPath_reverse_helper P h_alt).1 h_odd


omit [Fintype V] in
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

omit [Fintype V] in
/-- The edges of a reversed path are exactly the same geometric set of edges. -/
lemma pathEdges_reverse : ∀ P : List V, pathEdges P.reverse = pathEdges P
| [] => rfl
| [a] => rfl
| a :: b :: rest => by
  -- 1. Unroll the reverse of the cons list into append operations
  have h_rev : (a :: b :: rest).reverse = rest.reverse ++ [b, a] := by
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
    rfl
  rw [h_rev]

  -- 2. Apply our concat helper to extract the new (b, a) edge
  rw [pathEdges_concat b a rest.reverse]

  -- 3. Fold the remaining list back into a reverse operation
  have h_rev2 : rest.reverse ++ [b] = (b :: rest).reverse := by
    rw [List.reverse_cons]
  rw [h_rev2]

  -- 4. Apply the induction hypothesis for the tail
  have ih := pathEdges_reverse (b :: rest)
  rw [ih]

  -- 5. Because Sym2 edges are undirected, we can flip (b, a) to (a, b)
  have h_symm : Sym2.mk (b, a) = Sym2.mk (a, b) := by rw [Sym2.eq_swap]
  rw [h_symm]

  -- 6. The LHS is now `insert (a, b) (pathEdges (b :: rest))`,
  -- which is definitionally identical to the RHS!
  rfl

omit [Fintype V] in
/-- Surgery Lemma 1.5: Reversing the path does not change the geometric symmetric difference. -/
lemma swapPathEdges_reverse (M : Finset (Sym2 V)) (P : List V) :
    swapPathEdges M P.reverse = swapPathEdges M P := by
  -- Proof strategy: Unfold swapPathEdges and rewrite using pathEdges_reverse
  unfold swapPathEdges
  rw [ pathEdges_reverse ]


omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] [DecidableEq V] in
/-- If two matchings are disjoint and an edge is in M1, it cannot be in M2. -/
lemma not_mem_of_disjoint_mem {M1 M2 : Finset (Sym2 V)} {e : Sym2 V}
    (h_disjoint : Disjoint M1 M2) (he : e ∈ M1) : e ∉ M2 := by
  -- Finset.disjoint_left states: Disjoint A B ↔ ∀ x ∈ A, x ∉ B
  exact Finset.disjoint_left.mp h_disjoint he

omit [Fintype V] in
/-- Local Disjointness Helper 1: Extract non-membership from local path disjointness. -/
lemma not_mem_of_local_disjoint {M1 M2 : Finset (Sym2 V)} {P : List V} {e : Sym2 V}
    (h_disjoint : Disjoint (M1 ∩ pathEdges P) (M2 ∩ pathEdges P))
    (he_M1 : e ∈ M1) (he_P : e ∈ pathEdges P) : e ∉ M2 := by
  intro h_contra
  have h1 : e ∈ M1 ∩ pathEdges P := Finset.mem_inter.mpr ⟨he_M1, he_P⟩
  have h2 : e ∈ M2 ∩ pathEdges P := Finset.mem_inter.mpr ⟨h_contra, he_P⟩
  exact Finset.disjoint_left.mp h_disjoint h1 h2

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] [DecidableEq V] in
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

omit [Fintype V] [DecidableEq V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

/-!
================================================================================
3. THE DECOUPLED INVOLUTION ARCHITECTURE (PHASE 3)
Purpose: Separating the data transformation from the proofs of its validity to
avoid dependent type unification failures.
================================================================================
-/

/-! ### 1. Pure Data Structure (No Proofs) -/

/-- Represents a single algebraic term in the expansion.
    Notice there are NO proofs here. All mappings are total functions. -/
structure TermData (V C : Type*) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (s : V) where
  -- Geometric Data
  U : Finset V
  M_U : Finset (Sym2 V)
  t : V
  M_V : Finset (Sym2 V)

  -- Coloring Data
  x : Coloring V C
  -- The alternative choices y(v). We use a total function over all V.
  y : V → C
  -- The anchor choices d_v. We use a total function over all V.
  d : V → C

  -- A bundled path: a list 'val', and a proof 'property' that it has no duplicates
  -- This technically is redundant data given the above, but is convenient to have explicitly
  P : { l : List V // l.Nodup }


/-! ### 2. The Validity Predicate -/

/-- Predicate defining the unique alternating path for this configuration. -/
def DefinesAlternatingPath {s : V} (tau : TermData V C s) : Prop :=
  AlternatingPath tau.M_U tau.M_V tau.P.val ∧
  ∃ (h_nonempty : tau.P.val ≠ []),
    tau.P.val.head h_nonempty = tau.t ∧
    tau.P.val.getLast h_nonempty ∈ (Finset.univ.erase s) \ tau.U ∧
    Odd tau.P.val.length

/-- Asserts that a given TermData instance obeys all the structural and
    coloring rules required to be a valid term in the expansion. -/
def IsValidTerm {s : V} (tau : TermData V C s) (k : ℕ) : Prop :=
  -- Geometric Constraints
  tau.U ⊆ Finset.univ.erase s ∧
  tau.U.card = 2 * k ∧
  tau.t ∈ tau.U ∧
  tau.M_U ∈ perfectMatchingsOn tau.U ∧
  tau.M_V ∈ perfectMatchingsOn ((Finset.univ.erase s).erase tau.t) ∧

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


/-! ### 3. The Pure Data Transformation (Φ) -/

/-- The Involution mapping Φ(τ) = τ'. -/
def Phi_Term {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) : TermData V C s :=
  -- 1. Extract the path validity from the overall validity proof
  -- (Adjust the right/left destructing based on how you parenthesized IsValidTerm)
  have h_path : DefinesAlternatingPath tau := h.right.right.right.right.right.right.left

  -- 2. Extract the non-empty proof from the path predicate
  have h_nonempty : tau.P.val ≠ [] := h_path.2.fst

  -- 3. Grab the terminal star vertex natively
  let v_star := tau.P.val.getLast h_nonempty

  {
    U := insert v_star (tau.U.erase tau.t),
    t := v_star,

    -- Pass the raw list to our surgery toolkit
    M_U := swapPathEdges tau.M_U tau.P.val,
    M_V := swapPathEdges tau.M_V tau.P.val,


    x := fun v =>
      if v = s then tau.d v_star
      else if v ∈ tau.P.val then tau.y v
      else tau.x v,

    y := fun v =>
      if v ∈ tau.P.val then tau.x v
      else if v = tau.t then tau.x tau.t
      else if v = s then tau.d v_star  -- NEW: Update y(s) to the new x'(s)
      else tau.y v,

    d := fun v =>
      if v = tau.t then tau.x s
      else if v = v_star then tau.d tau.t
      else if v = s then tau.d v_star
      else tau.d v,

    -- Construct the new path Subtype:
    -- The data is the reversed list. The proof uses Mathlib's `List.nodup_reverse`
    -- to map the Nodup property from the old list to the new list.
    P := ⟨tau.P.val.reverse, List.nodup_reverse.mpr tau.P.property⟩
  }


/-! ### 4. The Algebraic Evaluation -/

/-- The evaluation of a single T-edge across an edge under a fixed assignment of `y`. -/
def T_edge_eval (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x y : Coloring V C) (Λ : OrientedChoiceVars V C) : Sym2 V → ℂ :=
  Sym2.lift ⟨
    fun u v => Λ.val u (x u) (y u) * Λ.val v (x v) (y v) * w u v (y u) (y v),
    fun u v => by
      -- Complex multiplication is commutative and w is symmetric
      simp +decide only [mul_comm]
      rw [ hw ]
  ⟩

/-- Explicit definition of the algebraic weight of a configuration. -/
def evalTerm {s : V} (tau : TermData V C s) (w : EdgeWeight V C)
    (hw : IsSymmetricWeight w)
    (Λ : OrientedChoiceVars V C) (z : C → ℂ) : ℂ :=
  -- 1. Global Anchor Z-variables
  (z (tau.d tau.t) * z (tau.x s)) *
  (∏ v ∈ (Finset.univ.erase s) \ tau.U, z (tau.d v)) *

  -- 2. T-Edge weights & Lambda variables for M_U
  (∏ e ∈ tau.M_U, T_edge_eval w hw tau.x tau.y Λ e) *

  -- 3. R-Edge components for M_V and star vertices
  (∏ v ∈ (Finset.univ.erase s) \ tau.U, Λ.val v (tau.x v) (tau.y v) * w s v (tau.d v) (tau.y v)) *

  -- 4. NEW: The original edge weights for the M_V matching!
  -- Apply `hw` to prove that w(u, v, x(u), x(v)) = w(v, u, x(v), x(u))
  (∏ e ∈ tau.M_V, Sym2.lift ⟨
    fun u v => w u v (tau.x u) (tau.x v),
    fun u v => hw u v (tau.x u) (tau.x v)
  ⟩ e)


/-- Helper: Factorizes the `evalTerm` product into its independent Z, Lambda, and Weight components. -/
lemma evalTerm_factorized {s : V} (tau : TermData V C s) (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (Λ : OrientedChoiceVars V C) (z : C → ℂ) :
    evalTerm tau w hw Λ z =
      -- 1. Z Part (NOW INCLUDES THE STAR VERTICES)
      (z (tau.d tau.t) * z (tau.x s) * ∏ v ∈ (Finset.univ.erase s) \ tau.U, z (tau.d v)) *

      -- 2. Lambda Part
      ((∏ e ∈ tau.M_U, Sym2.lift ⟨fun u v => Λ.val u (tau.x u) (tau.y u) * Λ.val v (tau.x v) (tau.y v), fun u v => mul_comm _ _⟩ e) *
       (∏ v ∈ (Finset.univ.erase s) \ tau.U, Λ.val v (tau.x v) (tau.y v))) *

      -- 3. Weight Part
      ((∏ e ∈ tau.M_U, Sym2.lift ⟨fun u v => w u v (tau.y u) (tau.y v), fun u v => hw u v _ _⟩ e) *
       (∏ v ∈ (Finset.univ.erase s) \ tau.U, w s v (tau.d v) (tau.y v)) *
       (∏ e ∈ tau.M_V, Sym2.lift ⟨fun u v => w u v (tau.x u) (tau.x v), fun u v => hw u v _ _⟩ e)) := by
  unfold evalTerm

  -- Step 1: Split the T_edge product (M_U) into Lambda factors and Weight factors
  have h_T_split : (∏ e ∈ tau.M_U, T_edge_eval w hw tau.x tau.y Λ e) =
      (∏ e ∈ tau.M_U, Sym2.lift ⟨fun u v => Λ.val u (tau.x u) (tau.y u) * Λ.val v (tau.x v) (tau.y v), fun u v => mul_comm _ _⟩ e) *
      (∏ e ∈ tau.M_U, Sym2.lift ⟨fun u v => w u v (tau.y u) (tau.y v), fun u v => hw u v _ _⟩ e) := by
    rw [← Finset.prod_mul_distrib]

    -- Provide a hole for the inner equality
    refine Finset.prod_congr rfl ?_

    -- Introduce the edge and its membership proof
    intro e _

    -- Pass the edge explicitly to `inductionOn` to lock in the motive
    refine Sym2.inductionOn e ?_
    intro u v

    -- Unfold T_edge_eval so Lean can see the Sym2.lift definition
    unfold T_edge_eval

    -- (Λ * Λ * w) = (Λ * Λ) * w is definitionally true!
    rfl

  -- Step 2: Split the R_edge product (Star vertices) into Lambda factors and Weight factors
  have h_R_split : (∏ v ∈ (Finset.univ.erase s) \ tau.U, Λ.val v (tau.x v) (tau.y v) * w s v (tau.d v) (tau.y v)) =
      (∏ v ∈ (Finset.univ.erase s) \ tau.U, Λ.val v (tau.x v) (tau.y v)) *
      (∏ v ∈ (Finset.univ.erase s) \ tau.U, w s v (tau.d v) (tau.y v)) := by
    exact Finset.prod_mul_distrib

  -- Step 3: Substitute the split products and let the ring solver group everything
  rw [h_T_split, h_R_split]
  ring


/-!
================================================================================
4. PATH + TERMDATA SURGERY TOOLKIT (PHASE 4)
Purpose: Lemmas to slice, dice, and swap edges along the alternating path.
================================================================================
-/

/-! ### Category 1: Symmetric Difference & Path Surgery -/

omit [Fintype V] in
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
  refine' ⟨ fun h => ⟨ _, h.2.1, h.2.2 ⟩, _ ⟩
  · intro v hv
    exact Finset.card_eq_one.mpr ( by rcases h.1 v hv with ⟨ e, he, he' ⟩ ; exact ⟨ e, Finset.eq_singleton_iff_unique_mem.mpr ⟨ by aesop, fun f hf => he' f ( by aesop ) ⟩ ⟩ )
  · intro h
    refine' ⟨ fun v hv => _, h.2.1, h.2.2 ⟩
    have := Finset.card_eq_one.mp ( h.1 v hv )
    obtain ⟨ e, he ⟩ := this; use e; simp_all +decide [ Finset.eq_singleton_iff_unique_mem ]

omit [Fintype V] in
/-- Surgery Lemma 0.6: Edge Degree under Symmetric Difference.
    Calculates the degree of a vertex in the new swapped matching.
    Because M and pathEdges P might overlap, the new degree is:
    deg(M) + deg(P) - 2 * deg(M ∩ P). -/
lemma degree_swapPathEdges (M : Finset (Sym2 V)) (P : List V) (v : V) :
    ((swapPathEdges M P).filter (fun e => v ∈ e)).card =
    (M.filter (fun e => v ∈ e)).card + ((pathEdges P).filter (fun e => v ∈ e)).card -
    2 * (((M ∩ pathEdges P).filter (fun e => v ∈ e)).card) := by
  -- Proof Strategy: Unfold swapPathEdges (symmetric difference), use Finset.card_sdiff
  -- and Finset.card_union, and distribute the filter.
  unfold swapPathEdges;
  rw [ ← Finset.card_union_add_card_inter ];
  simp +decide [ Finset.filter_union, Finset.filter_inter ];
  rw [ tsub_eq_of_eq_add_rev ];
  rw [ show { e ∈ M ∩ pathEdges P | v ∈ e } = { e ∈ M ∩ { e ∈ pathEdges P | v ∈ e } | v ∈ e } from ?_, two_mul ];
  · rw [ show { e ∈ M | v ∈ e } ∪ { e ∈ pathEdges P | v ∈ e } = { e ∈ M ∩ { e ∈ pathEdges P | v ∈ e } | v ∈ e } ∪ ( { e ∈ M \ pathEdges P | v ∈ e } ∪ { e ∈ pathEdges P \ M | v ∈ e } ) from ?_, Finset.card_union_of_disjoint ];
    · ring;
    · simp +contextual [ Finset.disjoint_left ];
    · grind;
  · grind

omit [Fintype V] in
/-- Surgery Lemma 1: The symmetric difference of a set with the same path twice is the identity.
    This is purely set-theoretic and crucial for proving Φ(Φ(τ)) = τ. -/
lemma swapPathEdges_involutive (M : Finset (Sym2 V)) (P : List V) :
    swapPathEdges (swapPathEdges M P) P = M := by
  -- Proof strategy: Expand definition of symmetric difference and use boolean algebra.
  -- Let's unfold the definition of `swapPathEdges`.
  ext e
  simp [swapPathEdges];
  grind +splitImp


/-- Global Path Theorem: Extracts the internal degrees directly from the master lemma. -/
lemma AlternatingPath_internal_degrees {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty : tau.P.val ≠ [] := (h.right.right.right.right.right.right.left).2.fst
    let v_star := tau.P.val.getLast h_nonempty
    ∀ x ∈ tau.P.val, x ≠ tau.t → x ≠ v_star →
      ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => x ∈ e)).card = 1 := by
  intro h_nonempty v_star x hx hx_neq_t hx_neq_v_star
  have h_path_def : DefinesAlternatingPath tau := h.right.right.right.right.right.right.left
  have h_alt := h_path_def.1
  have h_disjoint := h.right.right.right.right.right.left
  have h_odd := h_path_def.2.snd.2.2
  have h_nodup := tau.P.property

  -- Extract the master alternating degrees tuple natively
  have h_master := AlternatingPath_degrees h_alt h_disjoint h_nodup h_odd
  rcases h_master with ⟨h_master_nonempty, h_implication⟩

  -- (The rest of this proof remains completely untouched)
  have h_len : 1 < tau.P.val.length := by
    have h_t_in_U : tau.t ∈ tau.U := h.right.right.left
    have h_vstar_notin_U : tau.P.val.getLast h_master_nonempty ∉ tau.U :=
      (Finset.mem_sdiff.mp h_path_def.2.snd.2.1).2
    have h_head_neq_last : tau.P.val.head h_master_nonempty ≠ tau.P.val.getLast h_master_nonempty := by
      have h_head_eq : tau.P.val.head h_master_nonempty = tau.t := h_path_def.2.snd.1
      rw [h_head_eq]
      intro h_eq
      rw [h_eq] at h_t_in_U
      exact h_vstar_notin_U h_t_in_U
    generalize h_list_eq : tau.P.val = L at h_master_nonempty h_head_neq_last ⊢
    cases L with
    | nil => exact False.elim (h_master_nonempty rfl)
    | cons a tail =>
      cases tail with
      | nil => exact False.elim (h_head_neq_last rfl)
      | cons b tail2 => simp only [List.length_cons]; omega

  have h_head_eq : tau.P.val.head h_master_nonempty = tau.t := h_path_def.2.snd.1
  have h_internal := (h_implication h_len).2.2 x hx
  have hx_neq_head : x ≠ tau.P.val.head h_master_nonempty := by rw [h_head_eq]; exact hx_neq_t
  have hx_neq_tail : x ≠ tau.P.val.getLast h_master_nonempty := hx_neq_v_star
  exact (h_internal hx_neq_head hx_neq_tail).1

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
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

omit [Fintype V] in
/-- Helper: Inductive structural proof for internal vertex degree.
    Uses the Equation Compiler to completely bypass `induction` tactic bugs. -/
lemma pathEdges_internal_degree_helper :
    ∀ (a b : V) (tail : List V)
    (h_nodup : (a :: b :: tail).Nodup) (x : V)
    (hx : x ∈ a :: b :: tail) (hx_neq_a : x ≠ a)
    (hx_neq_last : x ≠ (a :: b :: tail).getLast (by simp)),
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

omit [Fintype V] in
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

omit [Fintype V] [DecidableEq V] in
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

/-- Surgery Helper 2a: The degree of every vertex in the shifted U is exactly 1. -/
lemma perfectMatching_swap_M_U_degrees {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty : tau.P.val ≠ [] := (h.right.right.right.right.right.right.left).2.fst
    let v_star := tau.P.val.getLast h_nonempty
    ∀ v ∈ insert v_star (tau.U.erase tau.t),
      ((swapPathEdges tau.M_U tau.P.val).filter (fun e => v ∈ e)).card = 1 := by
  intro h_nonempty v_star v hv

  -- Unpack the membership
  simp only [Finset.mem_insert, Finset.mem_erase] at hv

  -- Extract the perfect matching property of M_U for degree references
  have h_MU_perf := h.right.right.right.left

  -- Unroll the Finset membership into the actual logical predicate
  have h_MU_pred : IsPerfectMatchingOn tau.U tau.M_U := by
    -- perfectMatchingsOn is defined using a Finset.filter, so we unpack it
    have h_temp := h_MU_perf
    rw [perfectMatchingsOn, Finset.mem_filter] at h_temp
    exact h_temp.2

  -- NOW feed the pure predicate into the degree theorem
  have h_MU_deg := (IsPerfectMatchingOn_iff_degree tau.U tau.M_U).mp h_MU_pred

  -- Hoist the length proof to the top so both CASE 1 and CASE 2 can use it!
  have h_path_def := h.right.right.right.right.right.right.left
  have h_len : 1 < tau.P.val.length := by
    have h_t_in_U : tau.t ∈ tau.U := h.right.right.left
    have h_head_eq : tau.P.val.head h_nonempty = tau.t := h_path_def.2.snd.1
    have h_vstar_notin_U : tau.P.val.getLast h_nonempty ∉ tau.U :=
      (Finset.mem_sdiff.mp h_path_def.2.snd.2.1).2

    -- Pass the isolated facts to the pristine helper lemma!
    exact path_length_gt_one_of_endpoints h_nonempty h_head_eq h_t_in_U h_vstar_notin_U

  rcases hv with rfl | ⟨hv_neq_t, hv_in_U⟩
  · -- CASE 1: v = v_star
    rw [degree_swapPathEdges tau.M_U tau.P.val v_star]

    -- 1. v_star is not in U, so its degree in M_U is 0
    have h_vstar_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp h.right.right.right.right.right.right.left.2.snd.2.1).2
    have h_MU_vstar : (tau.M_U.filter (fun e => v_star ∈ e)).card = 0 := by
      have h_closed := h_MU_deg.2.1
      have h_empty : tau.M_U.filter (fun e => v_star ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he he_vstar
        exact h_vstar_notin_U (h_closed e he v_star he_vstar)
      rw [h_empty, Finset.card_empty]

    -- 2. Because M_U degree is 0, the intersection degree is also trivially 0
    have h_inter_vstar : ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => v_star ∈ e)).card = 0 := by
      have h_empty : (tau.M_U ∩ pathEdges tau.P.val).filter (fun e => v_star ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he he_vstar
        -- Use `Finset.mem_inter.mp` to extract the `And` logic from set intersection
        have he_MU : e ∈ tau.M_U := (Finset.mem_inter.mp he).1
        exact h_vstar_notin_U (h_MU_deg.2.1 e he_MU v_star he_vstar)
      rw [h_empty, Finset.card_empty]

    -- 3. Path degree of tail is exactly 1
    have h_P_vstar : ((pathEdges tau.P.val).filter (fun e => v_star ∈ e)).card = 1 :=
      pathEdges_deg_last tau.P.property h_nonempty h_len

    -- 4. Arithmetic: 0 + 1 - 2(0) = 1
    rw [h_MU_vstar, h_P_vstar, h_inter_vstar]

  · -- CASE 2: v ∈ U \ {t}
    by_cases h_v_in_P : v ∈ tau.P.val
    · -- SUBCASE 2a: v is internal to P
      rw [degree_swapPathEdges tau.M_U tau.P.val v]

      -- 1. It is in U, so M_U degree is 1
      have h_MU_v : (tau.M_U.filter (fun e => v ∈ e)).card = 1 := h_MU_deg.1 v hv_in_U

      -- 2. Internal path degree is 2
      have h_v_neq_head : v ≠ tau.P.val.head h_nonempty := by
        have h_head_eq_t : tau.P.val.head h_nonempty = tau.t := h.right.right.right.right.right.right.left.2.snd.1
        rw [h_head_eq_t]
        exact hv_neq_t
      have h_vstar_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp h.right.right.right.right.right.right.left.2.snd.2.1).2
      have h_v_neq_last : v ≠ v_star := by
        intro h_eq
        rw [h_eq] at hv_in_U
        exact h_vstar_notin_U hv_in_U
      have h_P_v : ((pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 2 :=
        pathEdges_internal_degree tau.P.property h_nonempty v h_v_in_P h_v_neq_head h_v_neq_last

      -- 3. Intersection degree is 1
      have h_inter_v : ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 1 :=
        AlternatingPath_internal_degrees tau k h v h_v_in_P hv_neq_t h_v_neq_last

      -- 4. Arithmetic: 1 + 2 - 2(1) = 1
      rw [h_MU_v, h_P_v, h_inter_v]

    · -- SUBCASE 2b: v is completely outside P
      rw [degree_swapPathEdges tau.M_U tau.P.val v]

      -- 1. It is in U, so M_U degree is 1
      have h_MU_v : (tau.M_U.filter (fun e => v ∈ e)).card = 1 := h_MU_deg.1 v hv_in_U

      -- 2. It is not in P, so Path degree is 0
      have h_P_v : ((pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 0 :=
        pathEdges_deg_notin h_v_in_P

      -- 3. Therefore, intersection degree is 0
      have h_inter_v : ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 0 := by
        have h_empty : (tau.M_U ∩ pathEdges tau.P.val).filter (fun e => v ∈ e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he he_v

          -- Unfold the generic edge e into Sym2.mk (x, y)
          revert he he_v
          refine Sym2.inductionOn e (fun x y => ?_)
          intro he he_v

          -- Extract the path membership from the intersection
          -- Lean now definitionally knows `e` is `Sym2.mk (x, y)`
          have he_P : Sym2.mk (x, y) ∈ pathEdges tau.P.val := (Finset.mem_inter.mp he).2

          -- Now the geometric helper accepts it perfectly!
          have h_endpoints := mem_endpoints_of_mem_pathEdges he_P
          rcases Sym2.mem_iff.mp he_v with rfl | rfl
          · exact h_v_in_P h_endpoints.1
          · exact h_v_in_P h_endpoints.2
        rw [h_empty, Finset.card_empty]

      -- 4. Arithmetic: 1 + 0 - 2(0) = 1
      rw [h_MU_v, h_P_v, h_inter_v]

omit [Fintype V] in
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

omit [Fintype V] in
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
omit [Fintype V] in
/-- Surgery Helper 2b.3: A vertex in a perfect matching is incident to exactly one edge. -/
lemma IsPerfectMatchingOn_unique_edge {U : Finset V} {M : Finset (Sym2 V)}
    (h_perf : IsPerfectMatchingOn U M) {v : V} (hv : v ∈ U)
    {e1 e2 : Sym2 V} (he1_M : e1 ∈ M) (he1_v : v ∈ e1)
    (he2_M : e2 ∈ M) (he2_v : v ∈ e2) : e1 = e2 := by
  obtain ⟨e, _, he_uniq⟩ := h_perf.1 v hv
  have h1 := he_uniq e1 ⟨he1_M, he1_v⟩
  have h2 := he_uniq e2 ⟨he2_M, he2_v⟩
  rw [h1, h2]

/-- Surgery Helper 2b: The swapped edges are strictly bounded by the shifted U. -/
lemma perfectMatching_swap_M_U_closed {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty : tau.P.val ≠ [] := (h.right.right.right.right.right.right.left).2.fst
    let v_star := tau.P.val.getLast h_nonempty
    ∀ e ∈ swapPathEdges tau.M_U tau.P.val, ∀ v ∈ e,
      v ∈ insert v_star (tau.U.erase tau.t) := by
  intro h_nonempty v_star e he v v_in_e

  -- Expand the symmetric difference
  unfold swapPathEdges at he
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at he

  -- Extract configuration properties
  have h_path_def := h.right.right.right.right.right.right.left
  have h_alt := h_path_def.1
  have h_subset := AlternatingPath_edges_subset h_alt

  -- FIXED: Unpack the Finset filter membership to get the raw IsPerfectMatchingOn predicates
  have h_MU_perf := (Finset.mem_filter.mp h.right.right.right.left).2
  have h_MV_perf := (Finset.mem_filter.mp h.right.right.right.right.left).2

  have h_t_in_U := h.right.right.left
  have h_head_eq : tau.P.val.head h_nonempty = tau.t := h_path_def.2.snd.1

  -- Prove t ≠ v_star to enable our first_edge helper
  have h_vstar_prop := h_path_def.2.snd.2.1
  have h_vstar_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp h_vstar_prop).2
  have ht_neq_vstar : tau.t ≠ v_star := by
    intro h_eq
    rw [h_eq] at h_t_in_U
    exact h_vstar_notin_U h_t_in_U

  -- Branch on which side of the symmetric difference the edge fell into
  rcases he with ⟨he_MU, he_not_P⟩ | ⟨he_P, he_not_MU⟩
  · -- Case 1: e ∈ M_U \ P
    have hv_in_U : v ∈ tau.U := h_MU_perf.2.1 e he_MU v v_in_e
    have hv_neq_t : v ≠ tau.t := by
      intro h_eq
      rw [h_eq] at v_in_e
      -- If v = t, it means t ∈ e. But the first edge of the path is the UNIQUE edge in M_U with t.
      have h_first := AlternatingPath_first_edge h_alt h_nonempty h_head_eq rfl ht_neq_vstar
      rcases h_first with ⟨e_first, he_first_MU, he_first_P, ht_in_first⟩
      have h_eq_e := IsPerfectMatchingOn_unique_edge h_MU_perf h_t_in_U he_MU v_in_e he_first_MU ht_in_first
      rw [h_eq_e] at he_not_P
      -- Therefore, e must be in P. Contradiction!
      exact he_not_P he_first_P

    rw [Finset.mem_insert, Finset.mem_erase]
    exact Or.inr ⟨hv_neq_t, hv_in_U⟩

  · -- Case 2: e ∈ P \ M_U
    have he_union := h_subset he_P
    rw [Finset.mem_union] at he_union

    have he_MV : e ∈ tau.M_V := by
      rcases he_union with h1 | h2
      · exact False.elim (he_not_MU h1)
      · exact h2

    have hv_in_N_erase_t : v ∈ (Finset.univ.erase s).erase tau.t := h_MV_perf.2.1 e he_MV v v_in_e
    have hv_neq_t : v ≠ tau.t := (Finset.mem_erase.mp hv_in_N_erase_t).1

    by_cases hv_vstar : v = v_star
    · rw [Finset.mem_insert]
      exact Or.inl hv_vstar
    · rw [Finset.mem_insert, Finset.mem_erase]
      refine Or.inr ⟨hv_neq_t, ?_⟩

      -- Show v ∈ U by pulling its degree from AlternatingPath_internal_degrees
      have hv_in_P : v ∈ tau.P.val := by
        clear he_not_MU he_union he_MV
        revert he_P v_in_e
        refine Sym2.inductionOn e (fun x y => ?_)
        -- FIXED: Swap the names here to catch them in the order Lean rebuilt them!
        intro v_in_e he_P
        have h_endpoints := mem_endpoints_of_mem_pathEdges he_P
        rcases Sym2.mem_iff.mp v_in_e with rfl | rfl
        · exact h_endpoints.1
        · exact h_endpoints.2

      have h_inter_deg := AlternatingPath_internal_degrees tau k h v hv_in_P hv_neq_t hv_vstar
      have h_pos : 0 < ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => v ∈ e)).card := by
        rw [h_inter_deg]; exact Nat.zero_lt_one

      obtain ⟨e', he'⟩ := Finset.card_pos.mp h_pos
      rw [Finset.mem_filter, Finset.mem_inter] at he'
      have he'_MU : e' ∈ tau.M_U := he'.1.1
      have hv_in_e' : v ∈ e' := he'.2
      exact h_MU_perf.2.1 e' he'_MU v hv_in_e'

omit [Fintype V] in
/-- Surgery Helper 2c.1: A Nodup path contains no self-loops. -/
lemma pathEdges_noloops : ∀ (P : List V) (h_nodup : P.Nodup) (v : V),
    Sym2.mk (v, v) ∉ pathEdges P
| [], _, _ => by simp [pathEdges]
| [a], _, _ => by simp [pathEdges]
| a :: b :: tail, h_nodup, v => by
  -- Force the definitional unrolling of the edges
  have h_edges : pathEdges (a :: b :: tail) = insert (Sym2.mk (a, b)) (pathEdges (b :: tail)) := rfl
  rw [h_edges, Finset.mem_insert]

  -- We must prove the loop is neither the new edge nor in the tail
  push_neg
  constructor
  · intro h_eq
    -- If (v,v) = (a,b), then 'a' and 'b' must both equal 'v'
    have ha : a ∈ Sym2.mk (v, v) := by rw [h_eq]; exact Sym2.mem_mk_left a b
    have hb : b ∈ Sym2.mk (v, v) := by rw [h_eq]; exact Sym2.mem_mk_right a b

    -- Extract the exact equalities WITHOUT using 'rfl' substitutions!
    have ha_eq : a = v := by cases Sym2.mem_iff.mp ha with | inl h => exact h | inr h => exact h
    have hb_eq : b = v := by cases Sym2.mem_iff.mp hb with | inl h => exact h | inr h => exact h

    -- Chain them together: if a = v and b = v, then a = b.
    have hab : a = b := ha_eq.trans hb_eq.symm

    -- h_nodup strictly guarantees that 'a' is not in the rest of the list
    have h_a_notin : a ∉ b :: tail := (List.nodup_cons.mp h_nodup).1

    -- But because a = b, 'a' clearly IS in the list (it's the head of the tail!)
    -- 'simp' can trivially resolve this using our hab equality.
    have h_a_in : a ∈ b :: tail := by simp [hab]

    exact h_a_notin h_a_in

  · -- For the tail edges, recursively call the equation compiler
    have h_nodup_tail : (b :: tail).Nodup := (List.nodup_cons.mp h_nodup).2
    exact pathEdges_noloops (b :: tail) h_nodup_tail v


/-- Surgery Helper 2c: The swapped edges contain no self-loops. -/
lemma perfectMatching_swap_M_U_noloops {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    ∀ v : V, Sym2.mk (v, v) ∉ swapPathEdges tau.M_U tau.P.val := by
  intro v h_contra

  -- Expand the symmetric difference into its set operations
  unfold swapPathEdges at h_contra
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at h_contra

  -- A union means the loop came from either M_U or P
  rcases h_contra with ⟨he_MU, _⟩ | ⟨he_P, _⟩
  · -- Case 1: The loop came from M_U
    -- Extract the perfect matching property, unpacking the Finset filter
    have h_MU_perf := (Finset.mem_filter.mp h.right.right.right.left).2

    -- The third clause of our IsPerfectMatchingOn definition strictly forbids loops
    have h_noloop := h_MU_perf.2.2 v
    exact h_noloop he_MU

  · -- Case 2: The loop came from the Alternating Path
    have h_nodup := tau.P.property

    -- Apply our pristine Equation Compiler helper
    have h_noloop := pathEdges_noloops tau.P.val h_nodup v
    exact h_noloop he_P

/-- Surgery Lemma 2: Shifting the alternating path preserves the perfect matching on the shifted U.
    This is the heaviest graph-theory lemma. It proves that since the path starts at t (degree 1 in M_U)
    and ends at v_star (degree 0 in M_U), swapping the edges perfectly shifts the matching. -/
lemma perfectMatching_swap_M_U {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty : tau.P.val ≠ [] := (h.right.right.right.right.right.right.left).2.fst
    let v_star := tau.P.val.getLast h_nonempty
    IsPerfectMatchingOn (insert v_star (tau.U.erase tau.t)) (swapPathEdges tau.M_U tau.P.val) := by

  -- 1. Bring the let bindings into the local context safely
  intro h_nonempty v_star

  -- 2. Transform the graph-theoretic definition into degree arithmetic
  rw [IsPerfectMatchingOn_iff_degree]

  -- 3. Feed it the three helper lemmas!
  exact ⟨
    perfectMatching_swap_M_U_degrees tau k h,
    perfectMatching_swap_M_U_closed tau k h,
    perfectMatching_swap_M_U_noloops tau k h
  ⟩


/-- Surgery Helper 3a: The degree of every vertex in the shifted star set is exactly 1. -/
lemma perfectMatching_swap_M_V_degrees {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty : tau.P.val ≠ [] := (h.right.right.right.right.right.right.left).2.fst
    let v_star := tau.P.val.getLast h_nonempty
    ∀ v ∈ (Finset.univ.erase s).erase v_star,
      ((swapPathEdges tau.M_V tau.P.val).filter (fun e => v ∈ e)).card = 1 := by
  intro h_nonempty v_star v hv

  -- Extract IsPerfectMatchingOn M_V
  have h_MV_perf := (Finset.mem_filter.mp h.right.right.right.right.left).2
  have h_MV_deg := (IsPerfectMatchingOn_iff_degree _ _).mp h_MV_perf

  -- Extract Path Definitions
  have h_path_def := h.right.right.right.right.right.right.left
  have h_alt := h_path_def.1
  have h_disjoint := h.right.right.right.right.right.left
  have h_odd := h_path_def.2.snd.2.2
  have h_nodup := tau.P.property

  have h_master := AlternatingPath_degrees h_alt h_disjoint h_nodup h_odd
  rcases h_master with ⟨h_master_nonempty, h_implication⟩

  -- Establish length > 1 for AlternatingPath_degrees
  have h_len : 1 < tau.P.val.length := by
    have h_t_in_U : tau.t ∈ tau.U := h.right.right.left
    have h_vstar_notin_U : tau.P.val.getLast h_master_nonempty ∉ tau.U :=
      (Finset.mem_sdiff.mp h_path_def.2.snd.2.1).2
    have h_head_eq : tau.P.val.head h_master_nonempty = tau.t := h_path_def.2.snd.1
    have h_head_neq_last : tau.P.val.head h_master_nonempty ≠ tau.P.val.getLast h_master_nonempty := by
      rw [h_head_eq]; intro h_eq; rw [h_eq] at h_t_in_U; exact h_vstar_notin_U h_t_in_U
    generalize h_list_eq : tau.P.val = L at h_master_nonempty h_head_neq_last ⊢
    cases L with
    | nil => exact False.elim (h_master_nonempty rfl)
    | cons a tail =>
      cases tail with
      | nil => exact False.elim (h_head_neq_last rfl)
      | cons b tail2 => simp only [List.length_cons]; omega

  have h_deg_impl := h_implication h_len
  rcases h_deg_impl with ⟨h_head_deg, h_tail_deg, h_internal_deg⟩

  -- Inline Helper: Total Path Degree is strictly M_U intersection + M_V intersection
  have h_P_deg : ∀ x, ((pathEdges tau.P.val).filter (fun e => x ∈ e)).card =
    ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => x ∈ e)).card +
    ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => x ∈ e)).card := by
    intro x
    have h_subset := AlternatingPath_edges_subset h_alt
    have h_union : (pathEdges tau.P.val).filter (fun e => x ∈ e) =
      ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => x ∈ e)) ∪
      ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => x ∈ e)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨he_P, hx_in_e⟩
        -- Convert the Finset union membership into a logical Or before splitting
        rcases Finset.mem_union.mp (h_subset he_P) with he_MU | he_MV
        · exact Or.inl ⟨⟨he_MU, he_P⟩, hx_in_e⟩
        · exact Or.inr ⟨⟨he_MV, he_P⟩, hx_in_e⟩
      · rintro (⟨⟨_, he_P⟩, hx_in_e⟩ | ⟨⟨_, he_P⟩, hx_in_e⟩)
        · exact ⟨he_P, hx_in_e⟩
        · exact ⟨he_P, hx_in_e⟩
    rw [h_union]
    have h_disjoint_filters : Disjoint ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => x ∈ e)) ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => x ∈ e)) := by
      have h_local_disjoint := h_disjoint
      rw [Finset.disjoint_left] at h_local_disjoint ⊢
      intro e he_MU_P he_MV_P
      exact h_local_disjoint (Finset.mem_filter.mp he_MU_P).1 (Finset.mem_filter.mp he_MV_P).1
    exact Finset.card_union_of_disjoint h_disjoint_filters

  -- Identify baseline definitions
  have h_head_eq : tau.P.val.head h_master_nonempty = tau.t := h_path_def.2.snd.1
  have h_vstar_eq : tau.P.val.getLast h_master_nonempty = v_star := rfl
  have hv_in_N : v ∈ Finset.univ.erase s := (Finset.mem_erase.mp hv).2
  have hv_neq_vstar : v ≠ v_star := (Finset.mem_erase.mp hv).1

  rw [degree_swapPathEdges tau.M_V tau.P.val v]

  by_cases hv_t : v = tau.t
  · -- Case 1: v = t
    rw [hv_t]

    -- M_V degree is 0
    have h_t_notin_domain : tau.t ∉ (Finset.univ.erase s).erase tau.t := by
      intro h_in
      rw [Finset.mem_erase] at h_in
      exact h_in.1 rfl
    have h_MV_v : (tau.M_V.filter (fun e => tau.t ∈ e)).card = 0 := by
      have h_empty : tau.M_V.filter (fun e => tau.t ∈ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he he_t
        exact h_t_notin_domain (h_MV_deg.2.1 e he tau.t he_t)
      rw [h_empty, Finset.card_empty]

    -- Intersection degrees
    have h_inter_MU : ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => tau.t ∈ e)).card = 1 := by
      have h1 := h_head_deg.1
      rw [h_head_eq] at h1
      exact h1

    have h_inter_MV : ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => tau.t ∈ e)).card = 0 := by
      have h2 := h_head_deg.2
      rw [h_head_eq] at h2
      exact h2

    -- Path degree
    have h_P_v : ((pathEdges tau.P.val).filter (fun e => tau.t ∈ e)).card = 1 := by
      rw [h_P_deg tau.t, h_inter_MU, h_inter_MV]

    rw [h_MV_v, h_P_v, h_inter_MV]

  · -- Case 2: v ≠ t
    -- M_V degree is 1
    have hv_domain : v ∈ (Finset.univ.erase s).erase tau.t := by
      rw [Finset.mem_erase]
      exact ⟨hv_t, hv_in_N⟩
    have h_MV_v : (tau.M_V.filter (fun e => v ∈ e)).card = 1 := h_MV_deg.1 v hv_domain

    by_cases hv_in_P : v ∈ tau.P.val
    · -- Subcase 2a: Internal to P
      have hv_neq_head : v ≠ tau.P.val.head h_master_nonempty := by rw [h_head_eq]; exact hv_t
      have hv_neq_tail : v ≠ tau.P.val.getLast h_master_nonempty := by rw [h_vstar_eq]; exact hv_neq_vstar

      have h_internal := h_internal_deg v hv_in_P hv_neq_head hv_neq_tail

      have h_inter_MU : ((tau.M_U ∩ pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 1 := h_internal.1
      have h_inter_MV : ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 1 := h_internal.2

      have h_P_v : ((pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 2 := by
        rw [h_P_deg v, h_inter_MU, h_inter_MV]

      rw [h_MV_v, h_P_v, h_inter_MV]

    · -- Subcase 2b: Outside P
      have h_P_v : ((pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 0 := pathEdges_deg_notin hv_in_P
      have h_inter_MV : ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => v ∈ e)).card = 0 := by
        have h_empty : (tau.M_V ∩ pathEdges tau.P.val).filter (fun e => v ∈ e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he v_in_e
          revert v_in_e he
          refine Sym2.inductionOn e (fun x y => ?_)
          -- FIXED: Keep the names in their original order here!
          intro he v_in_e
          have he_P : Sym2.mk (x, y) ∈ pathEdges tau.P.val := (Finset.mem_inter.mp he).2
          have h_endpoints := mem_endpoints_of_mem_pathEdges he_P
          rcases Sym2.mem_iff.mp v_in_e with rfl | rfl
          · exact hv_in_P h_endpoints.1
          · exact hv_in_P h_endpoints.2
        rw [h_empty, Finset.card_empty]

      rw [h_MV_v, h_P_v, h_inter_MV]

/-- Surgery Helper 3b: The swapped edges are strictly bounded by the shifted star set. -/
lemma perfectMatching_swap_M_V_closed {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty : tau.P.val ≠ [] := (h.right.right.right.right.right.right.left).2.fst
    let v_star := tau.P.val.getLast h_nonempty
    ∀ e ∈ swapPathEdges tau.M_V tau.P.val, ∀ v ∈ e,
      v ∈ (Finset.univ.erase s).erase v_star := by
  intro h_nonempty v_star e he v v_in_e

  -- Expand the symmetric difference
  unfold swapPathEdges at he
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at he

  -- Extract configuration properties
  have h_path_def := h.right.right.right.right.right.right.left
  have h_alt := h_path_def.1
  have h_subset := AlternatingPath_edges_subset h_alt

  -- Unpack the Finset filter membership to get the raw IsPerfectMatchingOn predicates
  have h_MU_perf := (Finset.mem_filter.mp h.right.right.right.left).2
  have h_MV_perf := (Finset.mem_filter.mp h.right.right.right.right.left).2

  have h_t_in_U := h.right.right.left
  have h_head_eq : tau.P.val.head h_nonempty = tau.t := h_path_def.2.snd.1

  have h_vstar_prop := h_path_def.2.snd.2.1
  have h_vstar_in_N : v_star ∈ Finset.univ.erase s := (Finset.mem_sdiff.mp h_vstar_prop).1
  have h_vstar_notin_U : v_star ∉ tau.U := (Finset.mem_sdiff.mp h_vstar_prop).2

  rcases he with ⟨he_MV, he_not_P⟩ | ⟨he_P, he_not_MV⟩
  · -- Case 1: e ∈ M_V \ P
    have hv_in_N_erase_t : v ∈ (Finset.univ.erase s).erase tau.t := h_MV_perf.2.1 e he_MV v v_in_e
    have hv_in_N : v ∈ Finset.univ.erase s := (Finset.mem_erase.mp hv_in_N_erase_t).2

    have hv_neq_vstar : v ≠ v_star := by
      intro h_eq
      -- Safely transfer the membership without deleting variables
      have hvstar_in_e : v_star ∈ e := by rwa [← h_eq]

      have ht_neq_vstar : tau.t ≠ v_star := by
        intro h_eq2
        rw [← h_eq2] at h_vstar_notin_U
        exact h_vstar_notin_U h_t_in_U

      -- Pull the master degree theorem to isolate the last edge of the path
      have h_disjoint := h.right.right.right.right.right.left
      have h_odd := h_path_def.2.snd.2.2
      have h_nodup := tau.P.property
      have h_master := AlternatingPath_degrees h_alt h_disjoint h_nodup h_odd
      rcases h_master with ⟨h_master_nonempty, h_implication⟩

      -- Establish length > 1 for the theorem
      have h_len : 1 < tau.P.val.length := by
        have h_head_neq_last : tau.P.val.head h_master_nonempty ≠ tau.P.val.getLast h_master_nonempty := by
          have h_head_eq2 : tau.P.val.head h_master_nonempty = tau.t := h_path_def.2.snd.1
          rw [h_head_eq2]
          exact ht_neq_vstar
        generalize h_list_eq : tau.P.val = L at h_master_nonempty h_head_neq_last ⊢
        cases L with
        | nil => exact False.elim (h_master_nonempty rfl)
        | cons a tail =>
          cases tail with
          | nil => exact False.elim (h_head_neq_last rfl)
          | cons b tail2 => simp only [List.length_cons]; omega

      have h_deg_impl := h_implication h_len
      have h_MV_tail_deg : ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => v_star ∈ e)).card = 1 := by
        have h_tail_eq : tau.P.val.getLast h_master_nonempty = v_star := rfl
        have h_deg_eq := h_deg_impl.2.1.2
        rw [h_tail_eq] at h_deg_eq
        exact h_deg_eq

      have h_pos : 0 < ((tau.M_V ∩ pathEdges tau.P.val).filter (fun e => v_star ∈ e)).card := by
        rw [h_MV_tail_deg]; exact Nat.zero_lt_one

      -- Extract the unique edge e' in M_V ∩ P that contains v_star
      obtain ⟨e', he'⟩ := Finset.card_pos.mp h_pos
      rw [Finset.mem_filter, Finset.mem_inter] at he'
      have he'_MV : e' ∈ tau.M_V := he'.1.1
      have he'_P : e' ∈ pathEdges tau.P.val := he'.1.2
      have hvstar_in_e' : v_star ∈ e' := he'.2

      -- Prove v_star is in the domain of M_V
      have hvstar_neq_t : v_star ≠ tau.t := by
        intro h_eq_vt
        exact ht_neq_vstar h_eq_vt.symm
      have h_vstar_in_domain : v_star ∈ (Finset.univ.erase s).erase tau.t := by
        rw [Finset.mem_erase]
        exact ⟨hvstar_neq_t, h_vstar_in_N⟩

      -- Use the perfect matching property to force e = e'
      have h_eq_e := IsPerfectMatchingOn_unique_edge h_MV_perf h_vstar_in_domain he_MV hvstar_in_e he'_MV hvstar_in_e'
      rw [h_eq_e] at he_not_P
      exact he_not_P he'_P

    rw [Finset.mem_erase]
    exact ⟨hv_neq_vstar, hv_in_N⟩

  · -- Case 2: e ∈ P \ M_V
    have he_union := h_subset he_P
    rw [Finset.mem_union] at he_union

    have he_MU : e ∈ tau.M_U := by
      rcases he_union with h1 | h2
      · exact h1
      · exact False.elim (he_not_MV h2)

    have hv_in_U : v ∈ tau.U := h_MU_perf.2.1 e he_MU v v_in_e
    have h_geom := h.1
    have hv_in_N : v ∈ Finset.univ.erase s := h_geom hv_in_U

    have hv_neq_vstar : v ≠ v_star := by
      intro h_eq
      rw [h_eq] at hv_in_U
      exact h_vstar_notin_U hv_in_U

    rw [Finset.mem_erase]
    exact ⟨hv_neq_vstar, hv_in_N⟩

/-- Surgery Helper 3c: The swapped edges contain no self-loops. -/
lemma perfectMatching_swap_M_V_noloops {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    ∀ v : V, Sym2.mk (v, v) ∉ swapPathEdges tau.M_V tau.P.val := by
  intro v h_contra

  -- Expand the symmetric difference into its set operations
  unfold swapPathEdges at h_contra
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at h_contra

  -- A union means the loop came from either M_V or P
  rcases h_contra with ⟨he_MV, _⟩ | ⟨he_P, _⟩
  · -- Case 1: The loop came from M_V
    -- Extract the perfect matching property, unpacking the Finset filter
    have h_MV_perf := (Finset.mem_filter.mp h.right.right.right.right.left).2

    -- The third clause of our IsPerfectMatchingOn definition strictly forbids loops
    have h_noloop := h_MV_perf.2.2 v
    exact h_noloop he_MV

  · -- Case 2: The loop came from the Alternating Path
    have h_nodup := tau.P.property

    -- Apply our pristine Equation Compiler helper
    have h_noloop := pathEdges_noloops tau.P.val h_nodup v
    exact h_noloop he_P

/-- Surgery Lemma 3: Shifting the alternating path preserves the perfect matching on the star vertices. -/
lemma perfectMatching_swap_M_V {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let h_nonempty : tau.P.val ≠ [] := (h.right.right.right.right.right.right.left).2.fst
    let v_star := tau.P.val.getLast h_nonempty
    IsPerfectMatchingOn ((Finset.univ.erase s).erase v_star) (swapPathEdges tau.M_V tau.P.val) := by

  -- 1. Bring the let bindings into the local context safely
  intro h_nonempty v_star

  -- 2. Transform the graph-theoretic definition into degree arithmetic
  rw [IsPerfectMatchingOn_iff_degree]

  -- 3. Feed it the three helper lemmas!
  exact ⟨
    perfectMatching_swap_M_V_degrees tau k h,
    perfectMatching_swap_M_V_closed tau k h,
    perfectMatching_swap_M_V_noloops tau k h
  ⟩

/-! ### Category 2: Color Involution Validity -/

/-- Helper 1: The involution preserves the geometry and cardinality of U. -/
lemma Phi_Term_U_geom {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    (Phi_Term tau k h).U ⊆ Finset.univ.erase s ∧ (Phi_Term tau k h).U.card = 2 * k := by
  -- Extract properties of the original state
  have h_U_sub := h.1
  have h_U_card := h.2.1
  have h_t_in_U := h.2.2.1

  -- Navigate the nested IsValidTerm tuple to extract the path and v_star
  have h_path := h.2.2.2.2.2.2.1
  have h_nonempty := h_path.2.fst
  have h_v_star_prop := h_path.2.snd.2.1

  -- Isolate v_star's location (it is in N \ U)
  have h_v_star_in_N : tau.P.val.getLast h_nonempty ∈ Finset.univ.erase s :=
    (Finset.mem_sdiff.mp h_v_star_prop).1
  have h_v_star_notin_U : tau.P.val.getLast h_nonempty ∉ tau.U :=
    (Finset.mem_sdiff.mp h_v_star_prop).2

  constructor
  · -- 1. Subset Proof
    intro v hv
    -- Evaluate U' definitionally: v ∈ insert v_star (U \ {t})
    change v ∈ insert (tau.P.val.getLast h_nonempty) (tau.U.erase tau.t) at hv
    simp only [Finset.mem_insert, Finset.mem_erase] at hv
    rcases hv with rfl | ⟨_, hv_in_U⟩
    · exact h_v_star_in_N
    · exact h_U_sub hv_in_U

  · -- 2. Cardinality Proof
    change (insert (tau.P.val.getLast h_nonempty) (tau.U.erase tau.t)).card = 2 * k

    -- 1. Prove the new vertex is not in the erased set
    have h_not_in : tau.P.val.getLast h_nonempty ∉ tau.U.erase tau.t := by
      simp only [Finset.mem_erase, not_and]
      intro _
      exact h_v_star_notin_U

    -- 2. `simp` natively knows how to pop the +1 out of an insert if you give it the non-membership proof!
    simp [h_not_in]

    -- 3. Resolve the erase cardinality
    rw [Finset.card_erase_of_mem h_t_in_U, h_U_card]

    -- 4. Prove tau.U is strictly positive so Nat subtraction doesn't floor to 0
    have h_pos : 0 < tau.U.card := Finset.card_pos.mpr ⟨tau.t, h_t_in_U⟩
    rw [h_U_card] at h_pos
    omega

/-- Color Lemma 1: Swapping x and y along the path preserves their inequality.
    Because x(v) ≠ y(v) originally, assigning x' = y and y' = x means x' ≠ y'. -/
lemma Phi_Term_coloring_inequality {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k) :
    let tau' := Phi_Term tau k h
    (∀ u ∈ tau'.U, tau'.y u ≠ tau'.x u) ∧
    (∀ v ∈ (Finset.univ.erase s) \ tau'.U, tau'.y v ≠ tau'.x v) := by
  intro tau'

  -- Extract the global inequality for the original tau
  have h_color_U := h.right.right.right.right.right.right.right.left
  have h_color_NU := h.right.right.right.right.right.right.right.right.left
  have h_neq : ∀ v ∈ Finset.univ.erase s, tau.y v ≠ tau.x v := by
    intro v hv
    by_cases h_in_U : v ∈ tau.U
    · exact h_color_U v h_in_U
    · exact h_color_NU v (Finset.mem_sdiff.mpr ⟨hv, h_in_U⟩)

  -- Extract path properties needed to show t ∈ P
  have h_path_def := h.right.right.right.right.right.right.left
  have h_nonempty : tau.P.val ≠ [] := h_path_def.2.fst
  have ht_in_P : tau.t ∈ tau.P.val := by
    have h_head_eq : tau.P.val.head h_nonempty = tau.t := h_path_def.2.snd.1
    generalize h_list_eq : tau.P.val = L at h_nonempty h_head_eq ⊢
    cases L with
    | nil => exact False.elim (h_nonempty rfl)
    | cons a tail =>
      have h_a_eq_t : a = tau.t := h_head_eq
      rw [← h_a_eq_t]
      simp

  -- Prove the inequality holds globally for tau'
  have h_neq_prime : ∀ v ∈ Finset.univ.erase s, tau'.y v ≠ tau'.x v := by
    intro v hv
    have hvs : v ≠ s := (Finset.mem_erase.mp hv).1

    -- Expand tau' definitions into the raw Phi_Term mapping
    change (Phi_Term tau k h).y v ≠ (Phi_Term tau k h).x v
    dsimp [Phi_Term]

    by_cases hv_P : v ∈ tau.P.val
    · -- Case 1: v ∈ P
      -- Simplify the nested if-statements for the swapped values
      rw [if_pos hv_P, if_neg hvs, if_pos hv_P]
      -- We need x v ≠ y v, which is the symmetric of y v ≠ x v
      exact (h_neq v hv).symm

    · -- Case 2: v ∉ P
      -- Prove v ≠ t, because t is inherently inside P
      have hvt : v ≠ tau.t := by
        intro h_eq
        rw [h_eq] at hv_P
        exact hv_P ht_in_P

      -- Simplify the nested if-statements down to the original values
      rw [if_neg hv_P, if_neg hvt, if_neg hvs, if_neg hvs, if_neg hv_P]
      exact h_neq v hv

  -- Apply the global tau' inequality to the two specific subsets requested
  constructor
  · intro u hu
    -- Fetch our U_geom lemma to prove the shifted U is safely inside N
    have h_geom := Phi_Term_U_geom tau k h
    have hu_N : u ∈ Finset.univ.erase s := h_geom.1 hu
    exact h_neq_prime u hu_N

  · intro v hv
    have hv_N : v ∈ Finset.univ.erase s := (Finset.mem_sdiff.mp hv).1
    exact h_neq_prime v hv_N

/-! ### Category 3: Algebraic Evaluation and Cancellation -/

/-- Algebra Lemma 1: The global anchor variables z are invariant under the involution.
    Specifically, the product z_{d(t)} * z_{x(s)} maps to z_{x(s)} * z_{d(v_star)}.
    Because complex multiplication commutes, this is perfectly preserved. -/
lemma evalTerm_z_invariant {s : V} (tau : TermData V C s) (k : ℕ) (h : IsValidTerm tau k)
    (z : C → ℂ) :
    let tau' := Phi_Term tau k h
    -- The new comprehensive Z-product for Phi(tau)
    (z (tau'.d tau'.t) * z (tau'.x s) * ∏ v ∈ (Finset.univ.erase s) \ tau'.U, z (tau'.d v))
    =
    -- The comprehensive Z-product for tau
    (z (tau.d tau.t) * z (tau.x s) * ∏ v ∈ (Finset.univ.erase s) \ tau.U, z (tau.d v)) := by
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
      -- Manually extract the negations without using push_neg
      have hv_neq_vstar : v ≠ v_star := fun h => h_notin_U' (Or.inl h)
      have hv_notin_U_erase : ¬(v ≠ tau.t ∧ v ∈ tau.U) := fun h => h_notin_U' (Or.inr h)

      by_cases h_v_t : v = tau.t
      · exact Or.inl h_v_t
      · exact Or.inr ⟨hv_neq_vstar, ⟨hv_N, fun hv_U => hv_notin_U_erase ⟨h_v_t, hv_U⟩⟩⟩

    · rintro (rfl | ⟨hv_neq_vstar, ⟨hv_N, hv_notin_U⟩⟩)
      · constructor
        · exact Finset.mem_erase.mp (h.1 h_t_in_U)
        · intro h_contra
          rcases h_contra with h_eq | ⟨h_neq, _⟩
          · exact h_t_neq_vstar h_eq
          · exact h_neq rfl
      · constructor
        · exact hv_N
        · intro h_contra
          rcases h_contra with h_eq | ⟨_, hv_in_U⟩
          · exact hv_neq_vstar h_eq
          · exact hv_notin_U hv_in_U

  -- 3. Extract the product over the new tau'.U subset
  have h_t_notin : tau.t ∉ ((Finset.univ.erase s) \ tau.U).erase v_star := by
    simp only [Finset.mem_erase, Finset.mem_sdiff, not_and]
    intro _ _ h_U
    exact h_U h_t_in_U

  have h_prod_tau_prime : (∏ v ∈ (Finset.univ.erase s) \ tau'.U, z (tau'.d v)) =
      z (tau'.d tau.t) * ∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau'.d v) := by
    rw [h_N_U_prime, Finset.prod_insert h_t_notin]

  -- 4. Evaluate the mapped functions under the Involution
  have h_d_t : tau'.d tau.t = tau.x s := by
    change (Phi_Term tau k h).d tau.t = tau.x s
    dsimp [Phi_Term]
    rw [if_pos rfl]

  have h_d_vstar : tau'.d v_star = tau.d tau.t := by
    change (Phi_Term tau k h).d v_star = tau.d tau.t
    dsimp [Phi_Term]
    rw [if_neg h_t_neq_vstar.symm, if_pos rfl]

  have h_x_s : tau'.x s = tau.d v_star := by
    change (Phi_Term tau k h).x s = tau.d v_star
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
    rw [if_neg h_v_neq_t, if_neg h_v_neq_vstar, if_neg h_v_neq_s]

  -- 5. Fold the evaluations back into the products
  have h_prod_eq : (∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau'.d v)) =
                   (∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau.d v)) := by
    refine Finset.prod_congr rfl (fun v hv => by rw [h_d_v v hv])

  -- 6. Reconstruct LHS
  have h_LHS : z (tau'.d tau'.t) * z (tau'.x s) * ∏ v ∈ (Finset.univ.erase s) \ tau'.U, z (tau'.d v) =
      z (tau.d tau.t) * z (tau.d v_star) * (z (tau.x s) * ∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau.d v)) := by
    rw [h_t_prime, h_d_vstar, h_x_s, h_prod_tau_prime, h_d_t, h_prod_eq]

  -- 7. Reconstruct RHS
  have h_RHS_prod : (∏ v ∈ (Finset.univ.erase s) \ tau.U, z (tau.d v)) =
      z (tau.d v_star) * ∏ v ∈ ((Finset.univ.erase s) \ tau.U).erase v_star, z (tau.d v) := by
    have h_insert := Finset.insert_erase h_vstar_in_NU
    -- FIXED: Tell Lean to strictly rewrite ONLY the 1st occurrence (the LHS)
    nth_rw 1 [← h_insert]
    -- Explicitly prove v_star is not in the erased set to bypass the missing lemma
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

