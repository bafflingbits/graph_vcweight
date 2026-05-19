/-
From another informal latex proofs (+ the other code compiling) incremental
attempt with Aristotle. This attempt was not continued, but kept the output
because of the interesting attempt at the polynomial identities.
-/

import Mathlib
import WGraphCalc.StarSyzygy

/-!
# Monochromatic Graphs and Algebraic Separation

Formalizations of the definitions and theorem statements from Section 4
("Monochromatic Graphs and Algebraic Separation") of `nsyz_pass2a.tex`.

## Overview

We formalize:

* **Non-empty neighbors**: the set of vertices `v ≠ s` with at least one non-zero
  edge weight to the anchor `s`.
* **Lemma `nonzero_incident_monochrome_edge`** (Lemma 4.1): In a monochromatic graph,
  every vertex has a non-zero monochrome edge for every color.
* **Lemma `no_single_nonEmpty_neighbor`** (Lemma 4.2): In a monochromatic graph with
  `|C| > 1` and `|V| ≥ 4`, every vertex has at least two non-empty neighbors.
* **`P_coeff`**: The weighted coefficient `P_{v,y} = ∑_m z_m · w(s, v, m, y)`.
* **`monochromeTestFnEval`**: The evaluation of the subset test function on a
  uniform monochromatic coloring.
* **Theorem `algebraic_separation`** (Theorem 4.3): For a monochromatic graph with
  `|C| > 2` and `|V| ≥ 4`, the conditional syzygy separates by color.
-/

open Classical Finset
open scoped BigOperators
open PerfectMatchingSum

set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]

-- ============================================================================
-- Non-empty neighbors
-- ============================================================================

/-- The **non-empty neighbors** of anchor `s`: vertices `v ≠ s` such that
there exists at least one non-zero edge weight `w(s, v, a, b)`.
Equivalently, `(V \ {s}) \ D` where `D = disconnectedVertices G s`. -/
noncomputable def nonEmptyNeighbors (G : VCGraph V C R) (s : V) : Finset V :=
  (Finset.univ.erase s) \ disconnectedVertices G s

/-
============================================================================
Lemma 4.1: Non-Zero Incident Monochrome Edge
============================================================================

**Non-Zero Incident Monochrome Edge (Lemma 4.1).**
In a monochromatic graph, for every vertex `u` and color `c`,
there exists a vertex `v` such that `w(u, v, c, c) ≠ 0`.

*Proof idea.* Since `W(c, c, …, c) = 1 ≠ 0`, there exists a perfect matching
whose product of monochrome-`c` edge weights is non-zero. The vertex `u` must
be incident to some edge `(u, v)` in this matching, and that edge weight
`w(u, v, c, c)` must be non-zero.
-/
theorem nonzero_incident_monochrome_edge
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    (u : V) (c : C) :
    ∃ v : V, v ≠ u ∧ G.w u v c c ≠ 0 := by
  have h_sum_ne_zero : W G Finset.univ (fun _ => c) ≠ 0 := by
    exact hG.1 _ ⟨ c, fun _ => rfl ⟩ ▸ one_ne_zero;
  contrapose! h_sum_ne_zero;
  refine' Finset.sum_eq_zero fun M hM => _;
  -- Since $M$ is a perfect matching, there exists an edge $e \in M$ such that $u \in e$.
  obtain ⟨e, heM, heu⟩ : ∃ e ∈ M, u ∈ e := by
    exact ExistsUnique.exists ( hG.1 ( fun _ => c ) ⟨ c, fun _ => rfl ⟩ |> fun h => by simpa [ h ] using ( Finset.mem_filter.mp hM ).2.1 u ( Finset.mem_univ u ) );
  -- Since $e$ is an edge in $M$ and $u \in e$, we have $e = s(u, v)$ for some $v$.
  obtain ⟨v, hv⟩ : ∃ v, e = s(u, v) := by
    rcases e with ⟨ ⟨ v, w ⟩ ⟩ ; aesop;
  by_cases hvu : v = u <;> simp_all +decide [ evalEdge_mk ];
  · exact absurd ( hM.2.2 _ heM ) ( by simp +decide );
  · exact Finset.prod_eq_zero heM ( by simp +decide [ evalEdge_mk, h_sum_ne_zero v hvu ] )

/-
============================================================================
Lemma 4.2: Impossibility of a Single Non-Empty Neighbor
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
    [LinearOrder V]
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
lemma nonEmptyNeighbors_nonempty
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
lemma W_congr_coloring [LinearOrder V]
    (G : VCGraph V C R) (U : Finset V) (x y : V → C)
    (h : ∀ v ∈ U, x v = y v) :
    W G U x = W G U y := by
  refine' Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => _;
  -- Since $e \in PM U$, we know that both endpoints of $e$ are in $U$.
  have heU : ∀ v ∈ e, v ∈ U := by
    exact ( Finset.mem_filter.mp hM ).2.2.1 e he;
  exact?

/-
In a monochromatic graph, the residual matching amplitude W(V\{s,v}, c,...,c) is nonzero
    for any monochrome color c, provided w(s,v,c,c) ≠ 0.
-/
lemma W_residual_monochrome_ne_zero [LinearOrder V]
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    (s v : V) (hsv : s ≠ v) (c : C)
    (h_disc : ∀ u : V, u ≠ s → u ≠ v → ∀ a b : C, G.w s u a b = 0) :
    W G ((Finset.univ.erase s).erase v) (fun _ => c) ≠ 0 := by
  have hW_c : W G Finset.univ (fun _ => c) = G.w s v c c * W G ((Finset.univ.erase s).erase v) (fun _ => c) := by
    convert W_factor_single_neighbor G s v hsv h_disc _;
  have := hG.1 ( fun _ => c ) ⟨ c, fun _ => rfl ⟩ ; aesop;

theorem no_single_nonEmpty_neighbor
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
-- P-coefficient and monochrome evaluation
-- ============================================================================

/-- **P-coefficient.**
`P_{v,y} = ∑_{m ∈ C} z_m · w(s, v, m, y)`, the weighted sum of edge weights
at vertex `v` with target color `y`, weighted by the anchor variables `z_m`. -/
noncomputable def P_coeff (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s v : V) (y : C) : S :=
  ∑ m : C, vars.z m * ι (G.w s v m y)

/-- **Monochrome evaluation of the subset test function.**
The evaluation of `f_{N \ D}` on the uniform coloring `x(v) = c` for all `v`. -/
noncomputable def monochromeTestFnEval (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (c : C) : S :=
  subsetTestFn G ι vars s (nonEmptyNeighbors G s) (fun _ => c)

/-
**Expansion of the monochrome evaluation.**
The monochrome evaluation expands as:
`f_{N\D}(all, c) = z_c · ∏_{v ∈ N\D} (∑_{y ≠ c} λ_{v, c→y} · P_{v,y})`.
-/
theorem monochromeTestFnEval_expand
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (c : C) :
    monochromeTestFnEval G ι vars s c =
    vars.z c * ∏ v ∈ nonEmptyNeighbors G s,
      ∑ y ∈ Finset.univ.filter (· ≠ c),
        vars.lam v c y * P_coeff G ι vars s v y := by
  unfold monochromeTestFnEval subsetTestFn P_coeff;
  simp +decide [ extendedR, Finset.mul_sum _ _ _, mul_assoc, mul_comm, mul_left_comm, Finset.sum_mul ];
  exact Or.inl ( Finset.prod_congr rfl fun _ _ => Finset.sum_comm )

/-
============================================================================
Theorem 4.3: Algebraic Separation
============================================================================

**Algebraic Separation (Theorem 4.3).**
For a monochromatic graph with `|C| > 2` and `|V| ≥ 4`, the conditional syzygy
separates by color: `f_{N\D}(all, c) = 0` for every color `c`.

**Monochromatic Syzygy.**
For a monochromatic graph, the conditional syzygy reduces to:
`∑_c monochromeTestFnEval G ι vars s c = 0`.

This follows because only monochrome colorings contribute (multicolor gives W=0).
-/
theorem monochromatic_syzygy
    [LinearOrder V]
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S)
    (hG : IsMonochromaticGraph G)
    (s : V) :
    ∑ c : C, monochromeTestFnEval G ι vars s c = 0 := by
  -- By definition of conditional syzygy, we have:
  have h_cond : ∑ x : V → C, subsetTestFn G ι vars s (nonEmptyNeighbors G s) x * ι (W G Finset.univ x) = 0 := by
    convert conditional_graph_syzygy G ι vars s using 1;
  -- Since `G` is monochromatic, only monochrome colorings contribute to the sum.
  have h_monochrome : ∀ x : V → C, Multicolor x → ι (W G Finset.univ x) = 0 := by
    exact fun x hx => by rw [ hG.2 x hx, map_zero ] ;
  rw [ ← h_cond, ← Finset.sum_subset ( show Finset.image ( fun c => fun _ => c ) Finset.univ ⊆ Finset.univ from Finset.subset_univ _ ) ];
  · refine' Finset.sum_bij ( fun c _ => fun _ => c ) _ _ _ _ <;> simp +decide;
    · exact fun a₁ a₂ h => congr_fun h s;
    · intro c; specialize hG; have := hG.1 ( fun _ => c ) ⟨ c, fun _ => rfl ⟩ ; aesop;
  · intro x _ hx; specialize h_monochrome x; simp_all +decide [ Multicolor ] ;
    exact Or.inr ( h_monochrome fun ⟨ c, hc ⟩ => hx c <| funext fun v => hc v ▸ rfl )

/-
Product of linear forms with disjoint variable sets: if the product is zero
for all choices of variables, then some factor is identically zero (i.e., all
its coefficients are zero). Proof by induction on |F|.
-/
lemma prod_linear_forms_vanish
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (T : Finset β)
    (a : α → β → S)
    (h : ∀ t : α → β → S,
      ∏ v ∈ F, ∑ y ∈ T, t v y * a v y = 0) :
    ∃ v₀ ∈ F, ∀ y ∈ T, a v₀ y = 0 := by
  induction' F using Finset.induction with v F hv ih generalizing a;
  · simpa using h 0;
  · by_cases h_cases : ∀ y ∈ T, a v y = 0;
    · exact ⟨ v, Finset.mem_insert_self _ _, h_cases ⟩;
    · -- Choose t such that the v factor is nonzero:
      obtain ⟨y₀, hy₀⟩ : ∃ y₀ ∈ T, a v y₀ ≠ 0 := by
        exact by push_neg at h_cases; exact h_cases;
      set t : α → β → S := fun i y => if i = v then if y = y₀ then 1 else 0 else 0;
      specialize ih ( fun i y => a i y ) ( fun t' => ?_ );
      · specialize h ( fun i y => if i = v then if y = y₀ then 1 else 0 else t' i y ) ; simp_all +decide [ Finset.prod_insert, Finset.sum_ite ] ;
        rw [ Finset.prod_congr rfl fun x hx => if_neg ( by aesop ) ] at h ; aesop;
      · exact ⟨ ih.choose, Finset.mem_insert_of_mem ih.choose_spec.1, ih.choose_spec.2 ⟩

/-
In a monochromatic graph with |C| > 2 and |V| ≥ 4, for every anchor s and
color c, the product of linear forms (using weights in the c-column) is zero.
This implies some vertex has all off-diagonal c-column weights zero.
-/
lemma monochromatic_offdiag_vanish
    [LinearOrder V]
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (d : C) :
    ∃ v₀ ∈ nonEmptyNeighbors G s, ∀ y : C, y ≠ d → G.w s v₀ d y = 0 := by
  convert prod_linear_forms_vanish ( nonEmptyNeighbors G s ) ( Finset.univ.filter ( fun y => y ≠ d ) ) ( fun v y => G.w s v d y ) ?_ using 1;
  · simp +decide [ Finset.mem_filter ];
  · intro t
    set vars : SyzygyVars V C R := {
      z := fun c => if c = d then 1 else 0
      lam := fun v a b => if a = d then if b = d then 0 else t v b else if b = d then -t v a else 0
      lam_antisymm := by
        grind +extAll
      lam_diag := by
        grind +ring
    };
    all_goals generalize_proofs at *;
    convert monochromatic_syzygy G ( RingHom.id R ) vars hG s using 1;
    unfold monochromeTestFnEval; simp +decide [ vars ] ;
    unfold subsetTestFn; simp +decide [ Finset.prod_ite, Finset.filter_ne' ] ;
    unfold extendedR; simp +decide [ Finset.sum_ite, Finset.filter_ne' ] ;

theorem algebraic_separation
    [LinearOrder V]
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S)
    (hG : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C) :
    monochromeTestFnEval G ι vars s c = 0 := by
  sorry

