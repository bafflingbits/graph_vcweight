/-
  VCWeight/Separation.lean
  Algebraic separation and monochromatic graph structural lemmas from
  Section 4 of "Global Star Syzygies and Structural Rigidity in
  Monochromatic Graphs" (nsyz_pass1.tex).
-/
import VCWeight.StarSyzygy
import Mathlib.GroupTheory.CosetCover
import Mathlib.Analysis.Complex.Polynomial.Basic


-- quiet linter for now
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable section

/-! ### Lemma 4.2: Non-zero incident monochrome edge -/

lemma nonzero_incident_monochrome_edge
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (u : V) (c : C) :
    ∃ v : V, w u v c c ≠ 0 := by
  revert u c;
  have h_mono_eq_one : ∀ c : C, W w hw (monoColoring c) = 1 := by
    exact fun c => h_mono.1 _ ( isMono_monoColoring c );
  intro u c
  by_contra h_contra
  push_neg at h_contra;
  have h_edge_subgraph : W w hw (monoColoring c) = ∑ v ∈ Finset.univ.erase u, (w u v c c) * W_on ((Finset.univ.erase u).erase v) w hw (monoColoring c) := by
    convert edge_subgraph_expansion w hw ( monoColoring c ) u using 1;
  aesop

/-! ### Lemma 4.3: Impossibility of a single non-empty neighbor -/

lemma no_degree_one_vertex
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hC : Fintype.card C > 1) (hV : Fintype.card V ≥ 4)
    (s : V) :
    (connectedNeighbors w s).card ≥ 2 := by
  by_contra h_contra
  have h_card : (connectedNeighbors w s).card ≤ 1 := by bv_omega
  by_cases h_empty : connectedNeighbors w s = ∅
  · have h_empty : ∀ v ∈ Finset.univ.erase s, ∀ a b : C, w s v a b = 0 := by
      simp_all +decide [ Finset.ext_iff, connectedNeighbors ];
      exact fun v hv a b => Finset.mem_filter.mp ( h_empty v hv ) |>.2 a b;
    have := h_mono.1 ( monoColoring ( Classical.choose ( Finset.card_pos.mp ( pos_of_gt hC ) ) ) ) ?_ <;> simp_all +decide [ W ];
    · rw [ edge_subgraph_expansion ] at this;
      rw [ Finset.sum_eq_zero ] at this <;> simp_all +decide [ monoColoring ];
      exact fun v hv => Or.inl ( h_empty v hv _ _ );
    · exact fun _ _ => rfl;
  · obtain ⟨v, hv⟩ : ∃ v, connectedNeighbors w s = {v} := by
      exact Finset.card_eq_one.mp ( le_antisymm h_card ( Finset.card_pos.mpr ( Finset.nonempty_of_ne_empty h_empty ) ) );
    have hW : ∀ x : Coloring V C, W w hw x = w s v (x s) (x v) * W_on ((Finset.univ.erase s).erase v) w hw x := by
      intro x
      have hW : W w hw x = ∑ u ∈ Finset.univ.erase s, w s u (x s) (x u) * W_on ((Finset.univ.erase s).erase u) w hw x := by
        exact edge_subgraph_expansion w hw x s;
      rw [ hW, Finset.sum_eq_single v ] <;> simp_all +decide [ Finset.ext_iff ];
      · intro u hu huv; specialize hv u; simp_all +decide [ connectedNeighbors ] ;
        exact Or.inl ( Finset.mem_filter.mp hv |>.2 _ _ );
      · intro hv_eq_s; have := hv s; simp_all +decide [ connectedNeighbors ];
    obtain ⟨c, d, hcd⟩ : ∃ c d : C, c ≠ d := Fintype.one_lt_card_iff.1 hC
    have hWc : w s v c c * W_on ((Finset.univ.erase s).erase v) w hw (monoColoring c) = 1 := by
      have := h_mono.1 ( monoColoring c ) ( isMono_monoColoring c );
      rw [ ← this, hW ] ; simp +decide [ monoColoring ] ;
    have hWd : w s v d d * W_on ((Finset.univ.erase s).erase v) w hw (monoColoring d) = 1 := by
      have := h_mono.1 ( monoColoring d ) ( isMono_monoColoring d ) ; aesop;
    obtain ⟨u, hu⟩ : ∃ u : V, u ≠ s ∧ u ≠ v := by
      exact Exists.imp ( by aesop ) ( Finset.exists_mem_ne ( show 1 < Finset.card ( Finset.erase Finset.univ s ) from by rw [ Finset.card_erase_of_mem ( Finset.mem_univ s ), Finset.card_univ ] ; omega ) v )
    set x : Coloring V C := fun i => if i = s ∨ i = v then c else d
    have hx_not_mono : ¬IsMonochrome x := by
      intro h_mono_x; have := h_mono_x s u; simp [x] at this; aesop
    have hx_W : W w hw x = w s v c c * W_on ((Finset.univ.erase s).erase v) w hw (monoColoring d) := by
      convert hW x using 2;
      · simp +decide [ x ];
      · refine' Finset.sum_congr rfl fun P hP => _;
        refine' Finset.prod_congr rfl fun e he => _;
        unfold perfectMatchingsOn at hP; simp_all +decide [ Finset.subset_iff ] ;
        rcases e with ⟨ u, v ⟩ ; simp_all +decide [ IsPerfectMatchingOn ] ;
        have := hP.2.1 _ he u; have := hP.2.1 _ he v; simp_all +decide [ edgeWeight ] ;
        unfold edgeWeightPair; aesop;
    have hx_W_ne_zero : W w hw x ≠ 0 := by grind
    exact absurd (h_mono.2 x hx_not_mono) (by simp [hx_W_ne_zero])

/-! ### Theorem 4.4: Algebraic Separation -/

def f_mono_eval (w : EdgeWeight V C) (s : V) (c : C)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C) : ℂ :=
  f_subset w s (connectedNeighbors w s) (monoColoring c) z Λ

/-! #### Step 1: Sum of f_mono_eval is zero -/

lemma sum_mono_eval_zero
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (s : V) (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    ∑ c : C, f_mono_eval w s c z Λ = 0 := by
  have h_conditional_graph_syzygy :
    ∑ x : Coloring V C,
      f_subset w s (connectedNeighbors w s) x z Λ * W w hw x = 0 := by
        exact conditional_graph_syzygy w hw s z Λ hloopless
  have h_split_sum : ∑ x : Coloring V C, f_subset w s (connectedNeighbors w s) x z Λ * W w hw x = ∑ x ∈ Finset.image (fun c => monoColoring c) Finset.univ, f_subset w s (connectedNeighbors w s) x z Λ * W w hw x := by
    rw [ ← Finset.sum_subset ( Finset.subset_univ _ ) ];
    intro x hx hx'; rw [ h_mono.2 x ] ; aesop;
    exact fun h => hx' <| Finset.mem_image.mpr ⟨ x s, Finset.mem_univ _, by ext v; exact h v s ▸ rfl ⟩;
  convert h_conditional_graph_syzygy using 1;
  rw [ h_split_sum, Finset.sum_image ];
  · exact Finset.sum_congr rfl fun c _ => by rw [ h_mono.1 _ ( isMono_monoColoring c ) ] ; simp +decide [ f_mono_eval ] ;
  · intro c hc d hd hcd; replace hcd := congr_fun hcd s; aesop;

/-! #### Step 2: Delta Lambda construction -/

def deltaLambda (c : C) (σ : V → C) : OrientedChoiceVars V C where
  val v a b :=
    if a = c ∧ b = σ v ∧ b ≠ c then 1
    else if b = c ∧ a = σ v ∧ a ≠ c then -1
    else 0
  antisymm v a b := by split_ifs <;> simp_all <;> ring

lemma R_edge_deltaLambda (w : EdgeWeight V C) (s v : V) (c : C) (σ : V → C)
    (hσ : σ v ≠ c) (z : C → ℂ) :
    R_edge w s v (monoColoring c) z (deltaLambda c σ) = P_edge w s v z (σ v) := by
  refine' Finset.sum_congr rfl fun d hd => _;
  rw [ Finset.sum_eq_single ( σ v ) ] <;> simp +decide [ deltaLambda, hσ ];
  · exact fun h => False.elim ( h rfl );
  · aesop;
  · aesop

lemma f_mono_eval_deltaLambda (w : EdgeWeight V C) (s : V) (c : C)
    (σ : V → C) (hσ : ∀ v ∈ connectedNeighbors w s, σ v ≠ c)
    (z : C → ℂ) :
    f_mono_eval w s c z (deltaLambda c σ) =
      z c * ∏ v ∈ connectedNeighbors w s, P_edge w s v z (σ v) := by
  unfold f_mono_eval f_subset;
  exact congrArg₂ _ rfl ( Finset.prod_congr rfl fun v hv => R_edge_deltaLambda _ _ _ _ _ ( hσ v hv ) _ )

lemma f_mono_eval_deltaLambda_other_zero (w : EdgeWeight V C) (s : V) (c d : C)
    (σ : V → C) (hdc : d ≠ c)
    (hσ_mixed : ∃ v₁ ∈ connectedNeighbors w s, ∃ v₂ ∈ connectedNeighbors w s,
      σ v₁ ≠ σ v₂)
    (hσ : ∀ v ∈ connectedNeighbors w s, σ v ≠ c)
    (z : C → ℂ) :
    f_mono_eval w s d z (deltaLambda c σ) = 0 := by
  unfold f_mono_eval;
  obtain ⟨ v₁, hv₁, v₂, hv₂, hne ⟩ := hσ_mixed;
  obtain ⟨v, hv⟩ : ∃ v ∈ connectedNeighbors w s, σ v ≠ d := by grind;
  refine' mul_eq_zero_of_right _ ( Finset.prod_eq_zero hv.1 _ );
  unfold R_edge; simp +decide [ hv, monoColoring ] ;
  unfold deltaLambda; simp +decide [ hv, hdc, hσ ] ;
  simp +decide [ hv.2.symm, Finset.sum_ite ]

/-! #### Step 3: Product is zero for mixed σ -/

/-
For any mixed σ : S → C\{c}, the product z_c * ∏ P_edge is zero for all z.
-/
lemma prod_P_zero_for_mixed_sigma
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (s : V) (c : C) (σ : V → C)
    (hσ : ∀ v ∈ connectedNeighbors w s, σ v ≠ c)
    (hσ_mixed : ∃ v₁ ∈ connectedNeighbors w s, ∃ v₂ ∈ connectedNeighbors w s,
      σ v₁ ≠ σ v₂) :
    ∀ z : C → ℂ, z c * ∏ v ∈ connectedNeighbors w s, P_edge w s v z (σ v) = 0 := by
  intro z;
  have h_sum_zero : ∑ d : C, f_mono_eval w s d z (deltaLambda c σ) = 0 := by
    exact sum_mono_eval_zero w hw h_mono hloopless s z ( deltaLambda c σ );
  rw [ Finset.sum_eq_single c ] at h_sum_zero;
  · rwa [ f_mono_eval_deltaLambda w s c σ hσ z ] at h_sum_zero;
  · exact fun d _ hd => f_mono_eval_deltaLambda_other_zero w s c d σ hd hσ_mixed hσ z;
  · exact fun h => False.elim <| h <| Finset.mem_univ c

/-! #### Step 3b: Avoiding finitely many linear kernels -/

/-- If z_c * ∏_{v ∈ S} L_v(z) = 0 for all z, where each L_v is a nonzero
    linear functional (has some nonzero coefficient), then contradiction. -/
lemma prod_linear_ne_zero_of_all_nonzero
    (S : Finset V) (a : V → C → ℂ) (c : C)
    (h_nonzero : ∀ v ∈ S, ∃ m : C, a v m ≠ 0)
    (h_prod_zero : ∀ z : C → ℂ,
      z c * ∏ v ∈ S, (∑ m : C, z m * a v m) = 0) :
    False := by
  let idx := Option { v : V // v ∈ S }
  let p : idx → Subspace ℂ (C → ℂ) := fun i => match i with
    | none => LinearMap.ker ({
        toFun := fun z => z c
        map_add' := by intro x y; simp
        map_smul' := by intro r x; simp [Pi.smul_apply, smul_eq_mul]
      } : (C → ℂ) →ₗ[ℂ] ℂ)
    | some ⟨v, _⟩ => LinearMap.ker ({
        toFun := fun z => ∑ m : C, z m * a v m
        map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r x; simp [smul_eq_mul, Pi.smul_apply, Finset.mul_sum]; ring_nf
      } : (C → ℂ) →ₗ[ℂ] ℂ)
  have h_not_top : ∀ i, p i ≠ ⊤ := by
    intro i
    match i with
    | none =>
      rw [Ne, Submodule.eq_top_iff']; push_neg
      exact ⟨Pi.single c 1, by simp [p, LinearMap.mem_ker]⟩
    | some ⟨v, hv⟩ =>
      rw [Ne, Submodule.eq_top_iff']; push_neg
      obtain ⟨m, hm⟩ := h_nonzero v hv
      refine ⟨Pi.single m 1, ?_⟩
      simp [p, LinearMap.mem_ker, Pi.single_apply, hm]
  have h_not_cover : ⋃ i, (p i : Set (C → ℂ)) ≠ Set.univ := by
    intro h
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    exact h_not_top i hi
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp h_not_cover
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hz
  push_neg at hz
  have hzc : z c ≠ 0 := by
    have := hz none; simp [p, LinearMap.mem_ker] at this; exact this
  have hzv : ∀ v ∈ S, ∑ m : C, z m * a v m ≠ 0 := by
    intro v hv
    have := hz (some ⟨v, hv⟩); simp [p, LinearMap.mem_ker] at this; exact this
  exact absurd (h_prod_zero z) (mul_ne_zero hzc (Finset.prod_ne_zero_iff.mpr hzv))

/-! #### Step 4: Existence of endpoint-pure vertex -/

set_option maxHeartbeats 800000 in
/-- For each color c, there exists a connected neighbor v₀ such that
    w(s, v₀, m, y) = 0 for all m and all y ≠ c. -/
lemma endpoint_pure_vertex_exists
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (s : V) (c : C) :
    ∃ v ∈ connectedNeighbors w s, ∀ (y : C), y ≠ c → ∀ (m : C), w s v m y = 0 := by
  by_contra h_contra
  push_neg at h_contra
  -- Define global witness functions
  let y_of : V → C := fun v =>
    if hv : v ∈ connectedNeighbors w s then (h_contra v hv).choose else c
  have hy_ne : ∀ v ∈ connectedNeighbors w s, y_of v ≠ c := by
    intro v hv; simp [y_of, hv]; exact (h_contra v hv).choose_spec.1
  have hy_wit : ∀ v ∈ connectedNeighbors w s, ∃ m : C, w s v m (y_of v) ≠ 0 := by
    intro v hv; simp [y_of, hv]; exact (h_contra v hv).choose_spec.2
  have hS2 := no_degree_one_vertex w hw h_mono (by omega) hV s
  by_cases h_mixed : ∃ u₁ ∈ connectedNeighbors w s, ∃ u₂ ∈ connectedNeighbors w s, y_of u₁ ≠ y_of u₂
  · -- Case A: y_of takes 2+ values (mixed)
    exact prod_linear_ne_zero_of_all_nonzero _ (fun v m => w s v m (y_of v)) c hy_wit
      (fun z => by convert prod_P_zero_for_mixed_sigma w hw h_mono hloopless s c y_of hy_ne h_mixed z using 1)
  · -- Case B: y_of is constant on S
    push_neg at h_mixed
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp (show 1 < (connectedNeighbors w s).card by omega)
    set d := y_of v₁
    have hdc : d ≠ c := hy_ne v₁ hv₁
    have h_all_d : ∀ v ∈ connectedNeighbors w s, y_of v = d := fun v hv => h_mixed v hv v₁ hv₁
    -- Get third color e ≠ c, ≠ d
    have h3 : ∃ e : C, e ≠ c ∧ e ≠ d := by
      by_contra h; push_neg at h
      have hall : ∀ x : C, x = c ∨ x = d := fun x => by
        by_contra hx; push_neg at hx; exact absurd (h x hx.1) hx.2
      have : Fintype.card C ≤ 2 := by
        have h1 : Finset.univ ⊆ ({c, d} : Finset C) := by intro x _; simp [hall x]
        calc Fintype.card C = Finset.card (Finset.univ : Finset C) := (Finset.card_univ).symm
          _ ≤ ({c, d} : Finset C).card := Finset.card_le_card h1
          _ ≤ ({d} : Finset C).card + 1 := Finset.card_insert_le c {d}
          _ = 2 := by simp
      omega
    obtain ⟨e, hec, hed⟩ := h3
    by_cases h_some_nonzero : ∃ u ∈ connectedNeighbors w s, ∃ m' : C, w s u m' e ≠ 0
    · obtain ⟨u, hu, m', hm'⟩ := h_some_nonzero
      set σ : V → C := fun v => if v = u then e else d
      have hσ : ∀ v ∈ connectedNeighbors w s, σ v ≠ c := by
        intro v _; simp [σ]; split_ifs <;> [exact hec; exact hdc]
      have hσ_mixed : ∃ u₁ ∈ connectedNeighbors w s, ∃ u₂ ∈ connectedNeighbors w s, σ u₁ ≠ σ u₂ := by
        by_cases hv₁u : v₁ = u
        · refine ⟨v₁, hv₁, v₂, hv₂, ?_⟩
          simp only [σ, hv₁u, ite_true]
          rw [if_neg (show v₂ ≠ u from hv₁u ▸ hv12.symm)]
          exact hed
        · refine ⟨u, hu, v₁, hv₁, ?_⟩
          simp only [σ, ite_true, if_neg hv₁u]
          exact hed
      exact prod_linear_ne_zero_of_all_nonzero _ (fun v m => w s v m (σ v)) c
        (fun v hv => by
          simp only [σ]; split_ifs with h
          · subst h; exact ⟨m', hm'⟩
          · rw [← h_all_d v hv]; exact hy_wit v hv)
        (fun z => by convert prod_P_zero_for_mixed_sigma w hw h_mono hloopless s c σ hσ hσ_mixed z using 1)
    · push_neg at h_some_nonzero
      obtain ⟨v, hv⟩ := nonzero_incident_monochrome_edge w hw h_mono s e
      have hv_in : v ∈ connectedNeighbors w s := by
        rw [mem_connectedNeighbors_iff]
        exact ⟨fun heq => hv (heq ▸ hloopless v e e), e, e, hv⟩
      exact hv (h_some_nonzero v hv_in e)

/-! #### Main theorem -/

theorem algebraic_separation
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (hloopless : ∀ v : V, ∀ a b : C, w v v a b = 0)
    (s : V) (c : C)
    (z : C → ℂ) (Λ : OrientedChoiceVars V C) :
    f_mono_eval w s c z Λ = 0 := by
  -- By endpoint_pure_vertex_exists, there exists v₀ ∈ S with w(s,v₀,m,y) = 0 for all m, y ≠ c
  obtain ⟨v₀, hv₀, hpure⟩ := endpoint_pure_vertex_exists w hw h_mono hC hV hloopless s c
  -- The R_edge factor at v₀ is zero
  unfold f_mono_eval f_subset
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero hv₀
  -- R_edge at v₀ is zero because all w(s,v₀,d,y) = 0 for y ≠ c
  unfold R_edge
  simp only [monoColoring]
  apply Finset.sum_eq_zero
  intro d _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.mem_erase] at hy
  apply mul_eq_zero_of_right
  exact hpure y hy.1 d

end
