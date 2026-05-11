/-
  VCWeight/EndpointPure.lean
  Endpoint-pure edge properties, distinct neighbors, rigidity, and
  non-existence results from Section 5 of "Global Star Syzygies and
  Structural Rigidity in Monochromatic Graphs" (nsyz_pass1.tex).
-/
import VCWeight.Separation
import VCWeight.CubicMatching

-- quiet linter for now
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false


open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable section

/-! ### Theorem 5.1: Tighter endpoint-pure edge property -/

theorem tighter_endpoint_pure
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (u : V) (c : C) :
    ∃ v : V, v ≠ u ∧
      IsEndpointPure w u v c ∧
      (∃ a : C, w u v a c ≠ 0) := by
  have := endpoint_pure_vertex_exists w hw h_mono hC hV hloopless u c;
  obtain ⟨ v, hv₁, hv₂ ⟩ := this;
  refine' ⟨ v, _, _, _ ⟩ <;> simp_all +decide [ IsEndpointPure ];
  · exact fun h => by simp_all +decide [ connectedNeighbors ] ;
  · contrapose! hv₁; simp_all +decide [ connectedNeighbors ] ;
    exact fun h => Finset.mem_filter.mpr ⟨ Finset.mem_erase_of_ne_of_mem h ( Finset.mem_univ _ ), fun a b => by by_cases hb : b = c <;> simp +decide [ * ] ⟩

/-! ### Corollary 5.2: Distinct non-empty endpoint-pure neighbors -/

theorem distinct_endpoint_pure_neighbors
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (u : V) :
    ∃ k : C → V, Function.Injective k ∧
      ∀ c : C, k c ≠ u ∧
        IsEndpointPure w u (k c) c ∧
        (∃ a : C, w u (k c) a c ≠ 0) := by
  obtain ⟨k, hk⟩ : ∃ k : C → V, ∀ c, k c ≠ u ∧ IsEndpointPure w u (k c) c ∧ (∃ a, w u (k c) a c ≠ 0) := by
    exact ⟨ fun c => Classical.choose ( tighter_endpoint_pure w hw h_mono hC hV hloopless u c ), fun c => Classical.choose_spec ( tighter_endpoint_pure w hw h_mono hC hV hloopless u c ) ⟩;
  refine' ⟨ k, _, hk ⟩;
  intro c d hcd;
  have := hk c; have := hk d; simp_all +decide [ IsEndpointPure ] ;
  grind

/-! ### Theorem 5.3: Rigidity for |C| = |V| - 1 -/

lemma rigid_assignment
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hV : Fintype.card V ≥ 4)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (u : V) :
    ∃ k : C → V, Function.Injective k ∧
      (∀ c : C, k c ≠ u ∧ IsEndpointPure w u (k c) c ∧ (∃ a : C, w u (k c) a c ≠ 0)) ∧
      (∀ v : V, v ≠ u → ∃ c : C, k c = v) := by
  obtain ⟨k, hk_inj, hk_distinct⟩ := distinct_endpoint_pure_neighbors w hw h_mono (by omega) hV hloopless u
  have h_card : Finset.card (Finset.image k Finset.univ) = Finset.card (Finset.univ.erase u) := by
    rw [Finset.card_image_of_injective _ hk_inj, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hC_eq]; rfl
  have h_image : Finset.image k Finset.univ = Finset.univ.erase u := by
    exact Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun c _ => Finset.mem_erase_of_ne_of_mem (hk_distinct c |>.1) (Finset.mem_univ _)) (by rw [h_card])
  exact ⟨k, hk_inj, hk_distinct, fun v hv => Finset.mem_image.mp (h_image.symm ▸ Finset.mem_erase_of_ne_of_mem hv (Finset.mem_univ v)) |> Exists.imp fun c => And.right⟩

lemma bipure_of_rigid
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hV : Fintype.card V ≥ 4)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (u : V)
    (k : C → V) (hk_inj : Function.Injective k)
    (hk_prop : ∀ c : C, k c ≠ u ∧ IsEndpointPure w u (k c) c ∧ (∃ a : C, w u (k c) a c ≠ 0))
    (hk_surj : ∀ v : V, v ≠ u → ∃ c : C, k c = v)
    (c : C) :
    IsBiPure w u (k c) c ∧ w u (k c) c c ≠ 0 := by
  have h_symm : ∀ c, IsEndpointPure w (k c) u (Classical.choose (hk_prop c |>.2.2)) := by
    intro c
    obtain ⟨d, hd⟩ := rigid_assignment w hw h_mono hV hC_eq hloopless (k c)
    obtain ⟨e, he⟩ := hd.2.2 u (by specialize hk_prop c; aesop)
    have := Classical.choose_spec (hk_prop c |>.2.2); have := hw (k c) u; simp_all +decide [IsEndpointPure]
    grind +splitImp
  have h_nonzero : w u (k c) c c ≠ 0 := by
    have h_nonzero : ∀ c' ≠ c, w u (k c') c c = 0 := by
      intro c' hc'; have := hk_prop c'; have := this.2.1 c c; aesop
    obtain ⟨v, hv⟩ := nonzero_incident_monochrome_edge w hw h_mono u c
    obtain ⟨c', rfl⟩ := hk_surj v (by aesop); by_cases hc' : c' = c <;> simp_all +decide
  have h_choose : Classical.choose (hk_prop c |>.2.2) = c := by
    have := h_symm c
    exact Classical.not_not.1 fun h => h_nonzero <| hw u (k c) c c ▸ this _ _ (Ne.symm h)
  simp_all +decide [IsBiPure, IsEndpointPure]
  intro a b hab
  cases hab <;> simp_all +decide [hw u (k c) a b]
  have := hk_prop c |>.2.1 a b ‹_›; simp_all +decide [hw u (k c) a b]

theorem rigidity_one_factorization
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hV : Fintype.card V ≥ 4)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0) :
    (∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0) ∧
    (∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c) := by
  refine' ⟨_, _⟩
  · intro u v huv
    obtain ⟨k, hk_inj, hk_prop, hk_surj⟩ := rigid_assignment w hw h_mono hV hC_eq hloopless u
    obtain ⟨c, hc⟩ : ∃ c : C, k c = v := hk_surj v huv.symm
    use c
    constructor
    · have := bipure_of_rigid w hw h_mono hV hC_eq hloopless u k hk_inj hk_prop hk_surj c; aesop
    · obtain ⟨hc₁, hc₂⟩ := hk_prop c
      intro y hy; have := hc₂.1; have := hy.1; simp_all +decide [IsEndpointPure, IsBiPure]; grind
  · intro u c
    obtain ⟨k, hk_inj, hk_prop, hk_surj⟩ := rigid_assignment w hw h_mono hV hC_eq hloopless u
    obtain ⟨v, hv⟩ := bipure_of_rigid w hw h_mono (by linarith) (by linarith) (by tauto) u k hk_inj (fun c => ⟨hk_prop c |>.1, hk_prop c |>.2.1, hk_prop c |>.2.2⟩) (fun v hv => hk_surj v hv) c
    generalize_proofs at *
    exact ⟨k c, hk_prop c |>.1, hv, v⟩

/-! ### 1-factorization infrastructure for Lemma 5.4 -/

/-- The unique bi-pure color of edge (u,v) in the 1-factorization. -/
noncomputable def factorColor
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (u v : V) (huv : u ≠ v) : C :=
  (h_bipure u v huv).choose

lemma factorColor_spec
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (u v : V) (huv : u ≠ v) :
    IsBiPure w u v (factorColor h_bipure u v huv) ∧
      w u v (factorColor h_bipure u v huv) (factorColor h_bipure u v huv) ≠ 0 :=
  (h_bipure u v huv).choose_spec.1

lemma factorColor_unique
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (u v : V) (huv : u ≠ v) (c : C)
    (hc : IsBiPure w u v c ∧ w u v c c ≠ 0) :
    c = factorColor h_bipure u v huv :=
  (h_bipure u v huv).choose_spec.2 c hc

/-- The partner of vertex u for color c in the 1-factorization. -/
noncomputable def factorPartner
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (u : V) (c : C) : V :=
  (h_factor u c).choose

lemma factorPartner_spec
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (u : V) (c : C) :
    factorPartner h_factor u c ≠ u ∧
      w u (factorPartner h_factor u c) c c ≠ 0 ∧
      IsBiPure w u (factorPartner h_factor u c) c :=
  (h_factor u c).choose_spec

/-
Partners for different colors are distinct (from h_bipure uniqueness).
-/
lemma factorPartner_injective
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (u : V) : Function.Injective (factorPartner h_factor u) := by
  intro c₁ c₂ h_eq;
  have := factorPartner_spec h_factor u c₁;
  have := factorPartner_spec h_factor u c₂; simp_all +decide ;
  exact ExistsUnique.unique ( h_bipure u ( factorPartner h_factor u c₂ ) ( by tauto ) ) ( by tauto ) ( by tauto )

/-
For each vertex u and color c, the partner is the unique vertex with
    IsBiPure and non-zero weight.
-/
lemma factorPartner_unique
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (u v : V) (huv : v ≠ u) (c : C)
    (hbp : IsBiPure w u v c) (hw_ne : w u v c c ≠ 0) :
    factorPartner h_factor u c = v := by
  have h_factorPartner_unique : Finset.image (factorPartner h_factor u) (Finset.univ : Finset C) = (Finset.univ : Finset V).erase u := by
    refine' Finset.eq_of_subset_of_card_le ( Finset.image_subset_iff.mpr fun c _ => Finset.mem_erase_of_ne_of_mem ( factorPartner_spec h_factor u c |>.1 ) ( Finset.mem_univ _ ) ) _;
    rw [ Finset.card_image_of_injective _ ( factorPartner_injective h_bipure h_factor u ) ] ; simp +decide [ hC_eq ];
  obtain ⟨c', hc'⟩ : ∃ c' : C, factorPartner h_factor u c' = v := by
    exact Finset.mem_image.mp ( h_factorPartner_unique.symm ▸ Finset.mem_erase_of_ne_of_mem huv ( Finset.mem_univ v ) ) |> Exists.imp fun x hx => hx.2;
  have := factorPartner_spec h_factor u c'; simp_all +decide [ IsBiPure ] ;
  grind

/-
The partner function is an involution.
-/
lemma factorPartner_invol
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hw : IsSymmetricWeight w)
    (u : V) (c : C) :
    factorPartner h_factor (factorPartner h_factor u c) c = u := by
  -- Let `v = factorPartner h_factor u c`.
  set v := factorPartner h_factor u c
  have hv₁ : v ≠ u := (factorPartner_spec h_factor u c).left
  have hv₂ : w u v c c ≠ 0 := (factorPartner_spec h_factor u c).right.left
  have hv₃ : IsBiPure w u v c := (factorPartner_spec h_factor u c).right.right;
  apply factorPartner_unique;
  · exact h_bipure;
  · exact hC_eq;
  · exact hv₁.symm;
  · intro a b hab; rw [ hw ] ; exact hv₃ b a ( by tauto ) ;
  · exact hw v u c c ▸ hv₂

/-- The matching for color c as a set of Sym2 edges. -/
noncomputable def colorMatching
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (c : C) : Finset (Sym2 V) :=
  Finset.univ.image (fun u => Sym2.mk (u, factorPartner h_factor u c))

/-
The color matching is a perfect matching.
-/
lemma colorMatching_isPerfectMatching
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hw : IsSymmetricWeight w) (c : C) :
    IsPerfectMatching (colorMatching h_factor c) := by
  constructor;
  · intro v hv;
    refine' ⟨ Sym2.mk ( v, factorPartner h_factor v c ), _, _ ⟩ <;> simp +decide [ colorMatching ];
    · exact ⟨ v, Or.inl ⟨ rfl, rfl ⟩ ⟩;
    · rintro a ( rfl | rfl ) <;> simp +decide [ factorPartner_invol h_bipure h_factor hC_eq hw ];
  · unfold colorMatching; simp +decide [ factorPartner_spec ] ;

/-
Matchings for distinct colors are disjoint.
-/
lemma colorMatching_disjoint
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (hw : IsSymmetricWeight w) (c d : C) (hcd : c ≠ d) :
    Disjoint (colorMatching h_factor c) (colorMatching h_factor d) := by
  rw [ Finset.disjoint_left ] ; simp_all +decide [ colorMatching ];
  intro a x;
  constructor;
  · contrapose! hcd; have := factorPartner_spec h_factor a c; have := factorPartner_spec h_factor a d; simp_all +decide [ IsBiPure ] ;
    grind +ring;
  · intro hx h_eq
    have := factorPartner_spec h_factor a c
    have := factorPartner_spec h_factor (factorPartner h_factor a c) d
    simp_all +decide [ IsBiPure ];
    have := this.2.1; simp_all +decide [ hw a ( factorPartner h_factor a c ) ] ;

/-
The 1-factorization implies |V| is even.
-/
lemma card_V_even_of_factor
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hw : IsSymmetricWeight w) (c : C) :
    Even (Fintype.card V) := by
  -- Since factorPartner h_factor u c is a fixed-point-free involution, it is a permutation of V with no fixed points.
  have h_perm_no_fixed_points : ∀ u : V, factorPartner h_factor u c ≠ u := by
    exact fun u => factorPartner_spec h_factor u c |>.1;
  -- Since factorPartner h_factor u c is a fixed-point-free involution, it is a permutation of V with no fixed points. Therefore, the cardinality of V must be even.
  have h_card_even : ∃ p : Equiv.Perm V, p * p = 1 ∧ ∀ u : V, p u ≠ u := by
    have h_perm_no_fixed_points : Function.Bijective (fun u : V => factorPartner h_factor u c) := by
      exact Function.bijective_iff_has_inverse.mpr ⟨ fun u => factorPartner h_factor u c, fun u => by simp +decide [ factorPartner_invol h_bipure h_factor hC_eq hw ], fun u => by simp +decide [ factorPartner_invol h_bipure h_factor hC_eq hw ] ⟩;
    use Equiv.ofBijective (fun u : V => factorPartner h_factor u c) h_perm_no_fixed_points;
    simp +decide [ Equiv.Perm.ext_iff ];
    exact ⟨ fun u => factorPartner_invol h_bipure h_factor hC_eq hw u c, by assumption ⟩;
  obtain ⟨ p, hp₁, hp₂ ⟩ := h_card_even;
  -- Since p is a permutation with no fixed points, it must be a product of disjoint 2-cycles.
  have h_prod_2cycles : ∃ s : Finset (Finset V), (∀ t ∈ s, t.card = 2) ∧ (∀ t₁ ∈ s, ∀ t₂ ∈ s, t₁ ≠ t₂ → Disjoint t₁ t₂) ∧ (Finset.biUnion s id = Finset.univ) ∧ (∀ t ∈ s, ∀ u ∈ t, p u ∈ t) := by
    refine' ⟨ Finset.image ( fun u => { u, p u } ) Finset.univ, _, _, _, _ ⟩ <;> simp_all +decide [ Finset.disjoint_left ];
    · exact fun u => Finset.card_pair ( Ne.symm ( hp₂ u ) );
    · simp_all +decide [ Finset.Subset.antisymm_iff, Finset.subset_iff ];
      intro u v huv; specialize huv; replace hp₁ := congr_arg ( fun f => f u ) hp₁; aesop;
    · ext u; simp [Finset.mem_biUnion, Finset.mem_image];
    · exact fun u => by simpa using congr_arg ( fun f => f u ) hp₁;
  obtain ⟨ s, hs₁, hs₂, hs₃, hs₄ ⟩ := h_prod_2cycles; rw [ ← Finset.card_univ, ← hs₃ ] ; rw [ Finset.card_biUnion ] ; simp +decide [ hs₁ ] ;
  · exact even_iff_two_dvd.mpr ( Finset.dvd_sum fun t ht => hs₁ t ht ▸ dvd_rfl );
  · exact fun x hx y hy hxy => hs₂ x hx y hy hxy

/-! ### Helper: partner in a perfect matching -/

/-- The partner of v in a perfect matching M. -/
noncomputable def matchPartner (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) : V :=
  Sym2.Mem.other ((hM.1 v (Finset.mem_univ v)).choose_spec.1.2)

lemma matchPartner_mem (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) :
    Sym2.mk (v, matchPartner M hM v) ∈ M := by
  convert ( hM.1 v ( Finset.mem_univ v ) ).choose_spec.1.1;
  -- By definition of `matchPartner`, we know that `matchPartner M hM v` is the other element in the edge `e` that contains `v`.
  apply Sym2.eq_swap.trans;
  exact Sym2.eq_swap.trans ( Sym2.other_spec _ )

lemma matchPartner_ne (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) :
    matchPartner M hM v ≠ v := by
  exact fun h => hM.2.2 v ( by simpa [ h ] using matchPartner_mem M hM v )

lemma matchPartner_invol (M : Finset (Sym2 V)) (hM : IsPerfectMatching M) (v : V) :
    matchPartner M hM (matchPartner M hM v) = v := by
  unfold matchPartner;
  unfold Sym2.Mem.other;
  grind

/-
If edge {u,v} is in M and v is incident to that edge, then u = matchPartner M hM v.
-/
lemma matchPartner_unique (M : Finset (Sym2 V)) (hM : IsPerfectMatching M)
    (u v : V) (huv : u ≠ v) (he : Sym2.mk (u, v) ∈ M) :
    matchPartner M hM v = u := by
  have := hM.1 v;
  simp +zetaDelta at *;
  have h_unique : ∀ e ∈ M, v ∈ e → e = Sym2.mk (u, v) := by
    exact fun e he' he'' => this.unique ⟨ he', he'' ⟩ ⟨ he, by simp +decide ⟩;
  have := h_unique _ ( matchPartner_mem M hM v ) ( by simp +decide [ Sym2.mem_iff ] ) ; simp +decide [ Sym2.eq_swap ] at this;
  tauto

/-! ### Helper: non-matching edges have zero weight under the induced coloring -/

/-
Under the coloring x(v) = factorColor(v, matchPartner M v), non-matching
    edges evaluate to zero.
-/
lemma edgeWeight_zero_of_not_in_matching
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hw : IsSymmetricWeight w)
    (M : Finset (Sym2 V)) (hM : IsPerfectMatching M)
    (u v : V) (huv : u ≠ v) (he : Sym2.mk (u, v) ∉ M)
    (x : Coloring V C)
    (hx : ∀ v, x v = factorColor h_bipure v (matchPartner M hM v) (matchPartner_ne M hM v).symm) :
    w u v (x u) (x v) = 0 := by
  by_contra h_contra;
  -- By the uniqueness part of h_bipure, if w u v (x u) (x v) ≠ 0, then x u = factorColor h_bipure u v huv and x v = factorColor h_bipure u v huv.
  have h_factorColor_eq : x u = factorColor h_bipure u v huv ∧ x v = factorColor h_bipure u v huv := by
    have h_factorColor_eq : IsBiPure w u v (factorColor h_bipure u v huv) := by
      exact factorColor_spec h_bipure u v huv |>.1;
    have := h_factorColor_eq ( x u ) ( x v ) ; simp_all +decide ;
  have h_factorColor_eq : factorPartner h_factor u (factorColor h_bipure u v huv) = v := by
    apply factorPartner_unique h_bipure h_factor;
    · exact hC_eq;
    · exact huv.symm;
    · exact factorColor_spec h_bipure u v huv |>.1;
    · grind;
  have h_factorColor_eq : matchPartner M hM u = v := by
    have h_factorColor_eq : factorPartner h_factor u (factorColor h_bipure u (matchPartner M hM u) (by
    exact Ne.symm ( matchPartner_ne M hM u ))) = matchPartner M hM u := by
      all_goals generalize_proofs at *;
      apply factorPartner_unique;
      · exact h_bipure;
      · exact hC_eq;
      · lia;
      · exact factorColor_spec h_bipure u ( matchPartner M hM u ) ‹_› |>.1;
      · exact factorColor_spec h_bipure u ( matchPartner M hM u ) ‹_› |>.2
    generalize_proofs at *;
    grind;
  exact he ( by simpa [ h_factorColor_eq ] using matchPartner_mem M hM u )

/-! ### Lemma 5.4: Un-cancelled multi-color states -/

theorem uncancelled_multicolor_state
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (hV : Fintype.card V > 4)
    (hC_eq : Fintype.card C = Fintype.card V - 1)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (h_bipure : ∀ u v : V, u ≠ v → ∃! c : C, IsBiPure w u v c ∧ w u v c c ≠ 0)
    (h_factor : ∀ u : V, ∀ c : C, ∃ v : V, v ≠ u ∧ w u v c c ≠ 0 ∧ IsBiPure w u v c) :
    ∃ x : Coloring V C, ¬IsMonochrome x ∧ W w hw x ≠ 0 := by
  -- By assumption, $|V| \geq 6$.
  have hV6 : 6 ≤ Fintype.card V := by
    have h_card_V_even : Even (Fintype.card V) := by
      apply card_V_even_of_factor h_bipure h_factor hC_eq hw;
      exact Classical.choice ( Fintype.card_pos_iff.mp ( by omega ) );
    exact le_of_not_gt fun h => by interval_cases Fintype.card V ; contradiction;
  -- By assumption, there are 3 distinct colors $c_1, c_2, c_3$.
  obtain ⟨c1, c2, c3, hc1c2, hc1c3, hc2c3⟩ : ∃ c1 c2 c3 : C, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
    have := Fintype.two_lt_card_iff.mp ( by omega : 2 < Fintype.card C ) ; tauto;
  -- By assumption, there exists a fourth matching $M_{mix}$.
  obtain ⟨M_mix, hM_mix⟩ : ∃ M_mix : Finset (Sym2 V), IsPerfectMatching M_mix ∧ M_mix ⊆ colorMatching h_factor c1 ∪ colorMatching h_factor c2 ∪ colorMatching h_factor c3 ∧ M_mix ≠ colorMatching h_factor c1 ∧ M_mix ≠ colorMatching h_factor c2 ∧ M_mix ≠ colorMatching h_factor c3 := by
    apply cubic_graph_fourth_matching hV6 (colorMatching h_factor c1) (colorMatching h_factor c2) (colorMatching h_factor c3) (colorMatching_isPerfectMatching h_bipure h_factor hC_eq hw c1) (colorMatching_isPerfectMatching h_bipure h_factor hC_eq hw c2) (colorMatching_isPerfectMatching h_bipure h_factor hC_eq hw c3) (colorMatching_disjoint h_bipure h_factor hw c1 c2 hc1c2) (colorMatching_disjoint h_bipure h_factor hw c1 c3 hc1c3) (colorMatching_disjoint h_bipure h_factor hw c2 c3 hc2c3);
  refine' ⟨ fun v => factorColor h_bipure v ( matchPartner M_mix hM_mix.1 v ) ( matchPartner_ne M_mix hM_mix.1 v |> Ne.symm ), _, _ ⟩;
  · intro h_monochrome;
    -- If $x$ is monochrome, then for every $v$, $matchPartner M_mix hM_mix.1 v = factorPartner h_factor v c$ for some fixed $c$.
    obtain ⟨c, hc⟩ : ∃ c : C, ∀ v : V, matchPartner M_mix hM_mix.1 v = factorPartner h_factor v c := by
      obtain ⟨c, hc⟩ : ∃ c : C, ∀ v : V, factorColor h_bipure v (matchPartner M_mix hM_mix.1 v) (matchPartner_ne M_mix hM_mix.1 v |> Ne.symm) = c := by
        exact ⟨ _, fun v => h_monochrome v ( Classical.choose ( Finset.card_pos.mp ( pos_of_gt hV ) ) ) ⟩;
      use c;
      intro v
      have h_edge : IsBiPure w v (matchPartner M_mix hM_mix.1 v) c ∧ w v (matchPartner M_mix hM_mix.1 v) c c ≠ 0 := by
        have := factorColor_spec h_bipure v ( matchPartner M_mix hM_mix.1 v ) ( matchPartner_ne M_mix hM_mix.1 v |> Ne.symm );
        grind;
      exact factorPartner_unique h_bipure h_factor hC_eq v ( matchPartner M_mix hM_mix.1 v ) ( matchPartner_ne M_mix hM_mix.1 v ) c h_edge.1 h_edge.2 ▸ rfl;
    have hM_mix_eq : M_mix = colorMatching h_factor c := by
      ext e;
      constructor <;> intro he;
      · obtain ⟨v, hv⟩ : ∃ v : V, e = Sym2.mk (v, matchPartner M_mix hM_mix.1 v) := by
          obtain ⟨v, hv⟩ : ∃ v : V, e = Sym2.mk (v, matchPartner M_mix hM_mix.1 v) := by
            have h_exists_v : ∃ v : V, v ∈ e := by
              exact e.ind ( by tauto )
            obtain ⟨ v, hv ⟩ := h_exists_v;
            have := hM_mix.1.1 v ( Finset.mem_univ v );
            obtain ⟨ e', he', he'' ⟩ := this;
            use v;
            rw [ he'' e ⟨ he, hv ⟩, he'' ( Sym2.mk ( v, matchPartner M_mix hM_mix.1 v ) ) ⟨ matchPartner_mem M_mix hM_mix.1 v, by simp +decide ⟩ ];
          use v;
        simp +decide [ hv, hc ];
        exact Finset.mem_image_of_mem _ ( Finset.mem_univ _ );
      · obtain ⟨ v, hv ⟩ := Finset.mem_image.mp he;
        have := matchPartner_mem M_mix hM_mix.1 v; aesop;
    have hM_mix_eq : Disjoint (colorMatching h_factor c) (colorMatching h_factor c1 ∪ colorMatching h_factor c2 ∪ colorMatching h_factor c3) := by
      have hM_mix_eq : c ≠ c1 ∧ c ≠ c2 ∧ c ≠ c3 := by
        grind;
      simp +decide [ *, Finset.disjoint_union_right ];
      exact ⟨ colorMatching_disjoint h_bipure h_factor hw c c1 hM_mix_eq.1, colorMatching_disjoint h_bipure h_factor hw c c2 hM_mix_eq.2.1, colorMatching_disjoint h_bipure h_factor hw c c3 hM_mix_eq.2.2 ⟩;
    simp_all +decide [ Finset.disjoint_left ];
    have := Finset.card_pos.mp ( show 0 < Finset.card M_mix from ?_ );
    · grind;
    · have := hM_mix.1.1;
      exact Finset.card_pos.mpr ( by obtain ⟨ v, hv ⟩ := Finset.card_pos.mp ( pos_of_gt hV ) ; obtain ⟨ e, he₁, he₂ ⟩ := this v ( Finset.mem_univ v ) |> ExistsUnique.exists; exact ⟨ e, he₁ ⟩ );
  · refine' ne_of_eq_of_ne ( Finset.sum_eq_single M_mix _ _ ) _;
    · intro P hP hP_ne_M_mix
      obtain ⟨e, heP, heM_mix⟩ : ∃ e ∈ P, e ∉ M_mix := by
        contrapose! hP_ne_M_mix;
        have hP_card : P.card = M_mix.card := by
          have hP_card : P.card * 2 = Fintype.card V := by
            have hP_card : ∑ v ∈ Finset.univ, (Finset.filter (fun e => v ∈ e) P).card = P.card * 2 := by
              have hP_card : ∑ v ∈ Finset.univ, (Finset.filter (fun e => v ∈ e) P).card = ∑ e ∈ P, (Finset.filter (fun v => v ∈ e) Finset.univ).card := by
                simp +decide only [Finset.card_filter];
                exact Finset.sum_comm;
              rw [ hP_card, Finset.sum_congr rfl fun e he => show Finset.card ( Finset.filter ( fun v => v ∈ e ) Finset.univ ) = 2 from ?_ ] ; simp +decide [ mul_comm ];
              rcases e with ⟨ u, v ⟩ ; simp +decide [ Sym2.mem_iff ] ;
              rw [ show ( Finset.filter ( fun x => x = u ∨ x = v ) Finset.univ : Finset V ) = { u, v } by ext; simp +decide ] ; by_cases hu : u = v <;> simp +decide [ hu ];
              unfold perfectMatchingsOn at hP; simp_all +decide [ IsPerfectMatchingOn ] ;
            rw [ ← hP_card, Finset.sum_congr rfl fun v hv => Finset.card_eq_one.mpr ?_ ];
            · simp +decide;
            · have := Finset.mem_filter.mp hP |>.2.1 v hv;
              exact ⟨ this.exists.choose, Finset.eq_singleton_iff_unique_mem.mpr ⟨ Finset.mem_filter.mpr ⟨ this.exists.choose_spec.1, this.exists.choose_spec.2 ⟩, fun e he => this.unique ⟨ Finset.mem_filter.mp he |>.1, Finset.mem_filter.mp he |>.2 ⟩ this.exists.choose_spec ⟩ ⟩
          have hM_mix_card : M_mix.card * 2 = Fintype.card V := by
            have := hM_mix.1.1;
            have hM_mix_card : ∑ v : V, (Finset.filter (fun e => v ∈ e) M_mix).card = M_mix.card * 2 := by
              have hM_mix_card : ∑ v : V, (Finset.filter (fun e => v ∈ e) M_mix).card = ∑ e ∈ M_mix, (Finset.filter (fun v => v ∈ e) Finset.univ).card := by
                simp +decide only [Finset.card_filter];
                exact Finset.sum_comm;
              rw [ hM_mix_card, Finset.sum_congr rfl fun e he => show Finset.card ( Finset.filter ( fun v => v ∈ e ) Finset.univ ) = 2 from ?_ ] ; simp +decide [ Finset.card_univ ];
              rcases e with ⟨ u, v ⟩ ; simp +decide [ Finset.filter_eq', Finset.filter_or ] ;
              have := hM_mix.1.2; simp_all +decide [ IsPerfectMatching ] ;
              exact Finset.card_pair ( by rintro rfl; exact this u he );
            rw [ ← hM_mix_card, Finset.sum_congr rfl fun v hv => Finset.card_eq_one.mpr <| by obtain ⟨ e, he₁, he₂ ⟩ := this v hv; exact ⟨ e, Finset.eq_singleton_iff_unique_mem.mpr ⟨ Finset.mem_filter.mpr ⟨ he₁.1, he₁.2 ⟩, fun f hf => he₂ f ⟨ Finset.mem_filter.mp hf |>.1, Finset.mem_filter.mp hf |>.2 ⟩ ⟩ ⟩ ] ; simp +decide
          linarith;
        exact Finset.eq_of_subset_of_card_le hP_ne_M_mix hP_card.ge;
      rw [ Finset.prod_eq_zero heP ];
      obtain ⟨u, v, huv⟩ : ∃ u v : V, e = Sym2.mk (u, v) ∧ u ≠ v := by
        rcases e with ⟨ u, v ⟩;
        by_cases huv : u = v;
        · have := Finset.mem_filter.mp hP; simp_all +decide [ IsPerfectMatchingOn ] ;
        · exact ⟨ u, v, rfl, huv ⟩;
      have := edgeWeight_zero_of_not_in_matching h_bipure h_factor hC_eq hw M_mix hM_mix.1 u v huv.2 ( by aesop ) ( fun v => factorColor h_bipure v ( matchPartner M_mix hM_mix.1 v ) ( matchPartner_ne M_mix hM_mix.1 v |> Ne.symm ) ) ; aesop;
    · exact fun h => False.elim <| h <| Finset.mem_filter.mpr ⟨ Finset.mem_powerset.mpr <| Finset.subset_univ _, hM_mix.1 ⟩;
    · refine' Finset.prod_ne_zero_iff.mpr _;
      intro e he
      obtain ⟨u, v, hu, hv, he_eq⟩ : ∃ u v : V, u ≠ v ∧ e = Sym2.mk (u, v) := by
        rcases e with ⟨ u, v ⟩;
        by_cases huv : u = v;
        · have := hM_mix.1.2.2 v; simp_all +decide ;
        · exact ⟨ u, v, huv, rfl ⟩;
      have h_edge_weight : w u v (factorColor h_bipure u v hu) (factorColor h_bipure v u hu.symm) ≠ 0 := by
        have := factorColor_spec h_bipure u v hu;
        convert this.2 using 1;
        rw [ ← factorColor_unique h_bipure v u hu.symm _ ];
        exact ⟨ fun a b hab => by simpa [ hw v u a b ] using this.1 b a ( by tauto ), by simpa [ hw v u ] using this.2 ⟩;
      have h_matchPartner : matchPartner M_mix hM_mix.1 u = v ∧ matchPartner M_mix hM_mix.1 v = u := by
        have h_matchPartner : matchPartner M_mix hM_mix.1 u = v := by
          apply matchPartner_unique;
          · exact hu.symm;
          · rwa [ Sym2.eq_swap ];
        exact ⟨ h_matchPartner, by rw [ ← h_matchPartner, matchPartner_invol ] ⟩;
      unfold edgeWeight; simp +decide [ *, edgeWeightPair ] ;

/-! ### Corollary 5.5: Non-existence for |C| ≥ |V| − 1 and |V| > 4 -/

theorem no_monochromatic_graph_large
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (hV : Fintype.card V > 4)
    (hC : Fintype.card C ≥ Fintype.card V - 1)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0) :
    ¬IsMonochromaticGraph w hw := by
  by_cases hC_eq : Fintype.card C = Fintype.card V - 1;
  · intro h_mono
    obtain ⟨x, hx_not_mono, hx_W_ne_zero⟩ : ∃ x : Coloring V C, ¬IsMonochrome x ∧ W w hw x ≠ 0 := by
      apply uncancelled_multicolor_state w hw hV hC_eq hloopless (rigidity_one_factorization w hw h_mono (by linarith) hC_eq hloopless).left (rigidity_one_factorization w hw h_mono (by linarith) hC_eq hloopless).right
    exact hx_W_ne_zero (h_mono.2 x hx_not_mono);
  · contrapose! hC_eq;
    obtain ⟨k, hk_inj, hk_prop⟩ : ∃ k : C → V, Function.Injective k ∧ ∀ c : C, k c ≠ Classical.choose (Finset.card_pos.mp (pos_of_gt hV)) ∧ IsEndpointPure w (Classical.choose (Finset.card_pos.mp (pos_of_gt hV))) (k c) c ∧ (∃ a : C, w (Classical.choose (Finset.card_pos.mp (pos_of_gt hV))) (k c) a c ≠ 0) := by
      apply distinct_endpoint_pure_neighbors w hw hC_eq (by
      omega) (by
      linarith) (by
      exact hloopless) (Classical.choose (Finset.card_pos.mp (pos_of_gt hV)));
    have := Fintype.card_le_of_injective ( fun c => ⟨ k c, hk_prop c |>.1 ⟩ : C → { v : V // v ≠ choose ( Finset.card_pos.mp ( pos_of_gt hV ) ) } ) fun a b hab => hk_inj <| by simpa using hab; ; simp_all +decide ;
    omega

end
