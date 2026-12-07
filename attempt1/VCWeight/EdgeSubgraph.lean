/-
  VCWeight/EdgeSubgraph.lean
  Edge-subgraph expansion of the perfect matching amplitude W.
  Proves that W can be expanded by choosing the neighbor of a fixed anchor vertex.
-/
import VCWeight.Matching

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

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
