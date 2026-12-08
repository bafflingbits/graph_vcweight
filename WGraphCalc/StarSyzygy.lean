import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import WGraphCalc.Basic
import WGraphCalc.PerfectMatching

/-!
# Global Star Syzygies and Structural Rigidity

Formalizations of the definitions, theorems, and corollaries from
"Global Star Syzygies and Structural Rigidity in Monochromatic Graphs"
(nsyz_pass2a.tex), up to and including the Conditional Graph Syzygy corollary.

## Overview

We introduce formal "choice variables" (the λ and z variables) and define the
extended R-edge and subset test function. We then state the Subset Column
Collapse theorem, the Global Star Syzygy, and the Conditional Graph Syzygy.
-/

open Classical
open Finset
open scoped BigOperators
open PerfectMatchingSum

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]

-- ============================================================================
-- Section 2: The Generalized Extended R-Edge
-- ============================================================================

/-- Bundle of formal syzygy variables over a commutative ring `S`.

  * `z c` — the global anchor variable for color `c`.
  * `lam v a b` — the oriented choice variable `λ_{v, a→b}`.
    Anti-symmetry and vanishing-on-diagonal are enforced by the fields
    `lam_antisymm` and `lam_diag`.
-/
structure SyzygyVars (V C S : Type*) [CommRing S] where
  /-- Global anchor variable indexed by color. -/
  z : C → S
  /-- Oriented choice variable: `lam v a b` represents `λ_{v, a→b}`. -/
  lam : V → C → C → S
  /-- Anti-symmetry: `λ_{v, a→b} = -λ_{v, b→a}` -/
  lam_antisymm : ∀ v a b, lam v a b = -lam v b a
  /-- Diagonal vanishing: `λ_{v, a→a} = 0` -/
  lam_diag : ∀ v a, lam v a a = 0

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Generalized Extended R-edge.**
For anchor vertex `s`, non-anchor vertex `v`, and coloring `x`,
`R_v(x) = ∑_{d} z_d · ∑_{y ≠ x(v)} λ_{v, x(v)→y} · w(s, v, d, y)`. -/
noncomputable def extendedR (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s v : V) (x : V → C) : S :=
  ∑ d : C, vars.z d * ∑ y ∈ Finset.univ.filter (· ≠ x v),
    vars.lam v (x v) y * ι (G.w s v d y)

-- ============================================================================
-- Section 3: Subset Column Collapse and Conditional Syzygies
-- ============================================================================

/-- **Subset Test Function.**
For anchor `s`, subset `U ⊆ V \ {s}`, and coloring `x`,
`f_U(x) = z_{x(s)} · ∏_{v ∈ U} R_v(x)`. -/
noncomputable def subsetTestFn (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (U : Finset V) (x : V → C) : S :=
  vars.z (x s) * ∏ v ∈ U, extendedR G ι vars s v x

-- ============================================================================
-- Helper lemmas for the Subset Column Collapse proof
-- ============================================================================

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] in
/-- Evaluation of an edge on a concrete ordered pair. -/
lemma evalEdge_mk (G : VCGraph V C R) (x : V → C) (u v : V) :
    evalEdge G x s(u, v) = G.w u v (x u) (x v) := by
  simp [evalEdge, Sym2.lift]

omit [Fintype V] [DecidableEq C] [Fintype C] in
/-- If `s(u, v)` is not in `M'`, then the product over `insert s(u,v) M'` factors. -/
lemma prod_insert_pair (G : VCGraph V C R) (x : V → C) (u v : V)
    (M' : Finset (Sym2 V)) (hnotin : s(u, v) ∉ M') :
    ∏ e ∈ insert s(u, v) M', evalEdge G x e =
    G.w u v (x u) (x v) * ∏ e ∈ M', evalEdge G x e := by
  rw [Finset.prod_insert hnotin, evalEdge_mk]

/-
W expanded at vertex s: choosing the partner of s in each perfect matching.
-/
omit [DecidableEq C] [Fintype C] in
lemma W_expand (G : VCGraph V C R) (x : V → C) (s : V) :
    W G Finset.univ x =
    ∑ v ∈ Finset.univ.erase s,
      G.w s v (x s) (x v) * W G ((Finset.univ.erase s).erase v) x := by
  convert sum_perfectMatchings_eq Finset.univ s ( Finset.mem_univ s ) _ using 1;
  refine' Finset.sum_congr rfl fun v hv => _;
  rw [ Finset.sum_congr rfl fun M' hM' => Finset.prod_insert ?_ ];
  · simp +decide [ W, evalEdge_mk, Finset.mul_sum _ _ _ ];
  · exact pair_not_mem_erase hv ( by simpa using hM' )

/-- Sum of an antisymmetric function over ordered pairs {(a,b) | a ≠ b} is zero. -/
lemma antisymm_off_diag_sum_eq_zero [Fintype α] [DecidableEq α]
    (f : α → α → S) (hanti : ∀ a b, a ≠ b → f a b + f b a = 0) :
    ∑ a : α, ∑ b ∈ Finset.univ.filter (· ≠ a), f a b = 0 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_involution (fun (p : Σ _ : α, α) _ => ⟨p.2, p.1⟩)
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    exact hanti a b (Ne.symm hp)
  · intro ⟨a, b⟩ hp _
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    simp only [ne_eq, Sigma.mk.inj_iff, not_and]
    intro hab
    subst hab
    exact absurd rfl hp
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    exact Ne.symm hp
  · intro ⟨a, b⟩ _; rfl

/-
The R_u · w column is antisymmetric.
    Specifically, for fixed u:
    Rw(c,d) := ∑_i ∑_{y≠i} λ(u,i,y) * w(s,u,d,y) * w(s,u,c,i)
    satisfies Rw(c,d) + Rw(d,c) = 0.
-/
omit [DecidableEq V] [Fintype V] in
lemma column_Rw_antisymm (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s u : V) (c d : C) :
    (∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i),
      vars.lam u i y * ι (G.w s u d y) * ι (G.w s u c i)) +
    (∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i),
      vars.lam u i y * ι (G.w s u c y) * ι (G.w s u d i)) = 0 := by
  -- By pairing each term with its swapped counterpart, we can show that the sum is zero.
  have h_pair : ∑ i : C, ∑ y ∈ Finset.univ.filter (fun y => y ≠ i), vars.lam u i y * ι (G.w s u d y) * ι (G.w s u c i) = ∑ i : C, ∑ y ∈ Finset.univ.filter (fun y => y ≠ i), -vars.lam u i y * ι (G.w s u c y) * ι (G.w s u d i) := by
    rw [ Finset.sum_sigma', Finset.sum_sigma' ];
    apply Finset.sum_bij (fun x _ => ⟨x.snd, x.fst⟩);
    · grind;
    · aesop;
    · aesop;
    · intro a ha; rw [ vars.lam_antisymm ] ; ring;
  simp_all +decide [mul_assoc]

/-
The diagonal column vanishes: Rw(c,c) = 0
-/
omit [DecidableEq V] [Fintype V] in
lemma column_Rw_diag (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s u : V) (c : C) :
    ∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i),
      vars.lam u i y * ι (G.w s u c y) * ι (G.w s u c i) = 0 := by
  convert antisymm_off_diag_sum_eq_zero _ _;
  intro a b hab; rw [ vars.lam_antisymm u a b ] ; ring;

/-
The full column sum ∑_c ∑_d z_c z_d Rw(c,d) = 0
-/
omit [DecidableEq V] [Fintype V] in
lemma column_full_sum_eq_zero (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s u : V) :
    ∑ c : C, ∑ d : C, vars.z c * vars.z d *
      (∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i),
        vars.lam u i y * ι (G.w s u d y) * ι (G.w s u c i)) = 0 := by
  -- Apply the lemma that the sum of an antisymmetric function over ordered pairs is zero.
  have h_sum_zero : ∑ c : C, ∑ d : C, vars.z c * vars.z d * (∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i), vars.lam u i y * ι (G.w s u d y) * ι (G.w s u c i)) = 0 := by
    have h_antisymm : ∀ c d, c ≠ d → vars.z c * vars.z d * (∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i), vars.lam u i y * ι (G.w s u d y) * ι (G.w s u c i)) + vars.z d * vars.z c * (∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i), vars.lam u i y * ι (G.w s u c y) * ι (G.w s u d i)) = 0 := by
      intro c d hcd
      have h_sum_zero : ∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i), vars.lam u i y * ι (G.w s u d y) * ι (G.w s u c i) + ∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i), vars.lam u i y * ι (G.w s u c y) * ι (G.w s u d i) = 0 := by
        exact column_Rw_antisymm G ι vars s u c d;
      convert congr_arg ( fun x => vars.z c * vars.z d * x ) h_sum_zero using 1 <;> ring
    have h_diag_zero : ∀ c : C, vars.z c * vars.z c * (∑ i : C, ∑ y ∈ Finset.univ.filter (· ≠ i), vars.lam u i y * ι (G.w s u c y) * ι (G.w s u c i)) = 0 := by
      exact fun c => by rw [ column_Rw_diag G ι vars s u c, MulZeroClass.mul_zero ] ;
    convert antisymm_off_diag_sum_eq_zero ( fun c d => vars.z c * vars.z d * ∑ i : C, ∑ y ∈ Finset.univ.filter ( fun y => y ≠ i ), vars.lam u i y * ι ( G.w s u d y ) * ι ( G.w s u c i ) ) _ using 1;
    · exact Finset.sum_congr rfl fun c hc => by rw [ Finset.sum_filter_of_ne ] ; aesop;
    · exact fun c d hcd => by simpa only [ mul_comm ] using h_antisymm c d hcd;
  exact h_sum_zero

/-- Key fiber decomposition: summing over V → C can be decomposed by fixing the value at v. -/
lemma sum_fiber_eq {β : Type*} [AddCommMonoid β] (v : V) (f : (V → C) → β) :
    ∑ x : V → C, f x =
    ∑ c : C, ∑ x ∈ Finset.univ.filter (fun x : V → C => x v = c), f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x v)]
  intro x _; exact Finset.mem_univ _

/-
If g depends only on x(s) and x(u), K doesn't depend on x(s) or x(u),
    and ∑_{c,i} g(c,i) = 0, then ∑_x g(x s, x u) * K(x) = 0.
-/
set_option maxHeartbeats 300000 in -- actually just barely above the default, needs ~ 210k
lemma sum_independent_factor_vanishes
    (s u : V) (hsu : s ≠ u)
    (g : C → C → S) (K : (V → C) → S)
    (hK_s : ∀ x c, K (Function.update x s c) = K x)
    (hK_u : ∀ x c, K (Function.update x u c) = K x)
    (hg : ∑ c : C, ∑ i : C, g c i = 0) :
    ∑ x : V → C, g (x s) (x u) * K x = 0 := by
  have h_fiber : ∑ x : V → C, g (x s) (x u) * K x = ∑ c : C, ∑ i : C, g c i * ∑ x ∈ Finset.univ.filter (fun x : V → C => x s = c ∧ x u = i), K x := by
    simp +decide only [Finset.mul_sum _ _ _];
    simp +decide only [sum_sigma'];
    refine' Finset.sum_bij ( fun x _ => ⟨ x s, x u, x ⟩ ) _ _ _ _ <;> simp +decide;
    exact fun b hb₁ hb₂ => ⟨ b.snd.snd, by aesop ⟩;
  -- By the properties of K, we know that for any fixed c and i, the sum ∑ x with x s = c ∧ x u = i, K x is independent of c and i.
  have h_indep : ∀ c i c' i', ∑ x ∈ Finset.univ.filter (fun x : V → C => x s = c ∧ x u = i), K x = ∑ x ∈ Finset.univ.filter (fun x : V → C => x s = c' ∧ x u = i'), K x := by
    intro c i c' i';
    apply Finset.sum_bij (fun x hx => Function.update (Function.update x s c') u i');
    · simp +contextual [hsu];
    · simp +contextual [funext_iff];
      intro a₁ ha₁ ha₂ a₂ ha₃ ha₄ h x; specialize h x; by_cases hx : x = s <;> by_cases hx' : x = u <;> simp_all +decide [ Function.update_apply ] ;
    · intro b hb
      use Function.update (Function.update b s c) u i;
      grind +extAll;
    · grind;
  -- By the properties of K, we know that for any fixed c and i, the sum ∑ x with x s = c ∧ x u = i, K x is independent of c and i. Let's denote this common value by S.
  obtain ⟨S, hS⟩ : ∃ S : S, ∀ c i, ∑ x ∈ Finset.univ.filter (fun x : V → C => x s = c ∧ x u = i), K x = S := by
    rcases isEmpty_or_nonempty C with ( hC | hC );
    · exact ⟨ 0, fun c i => False.elim <| hC.elim c ⟩;
    · exact ⟨ _, fun c i => h_indep c i hC.some hC.some ⟩;
  simp_all +decide [← Finset.sum_mul]

/-
The single-column vanishing: for u ∈ U, the u-column of the expansion vanishes.
    ∑_x f_U(x) * w(s,u,x(s),x(u)) * W(N\u, x) = 0
-/
lemma single_column_vanishes
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (U : Finset V)
    (u : V) (hu : u ∈ U) (hU : U ⊆ Finset.univ.erase s) :
    ∑ x : V → C,
      subsetTestFn G ι vars s U x *
        (ι (G.w s u (x s) (x u)) * ι (W G ((Finset.univ.erase s).erase u) x)) = 0 := by
  -- Extract the R_u factor from the product: ∏ v ∈ U, R_v(x) = R_u(x) * ∏ v ∈ U.erase u, R_v(x).
  have hR : ∀ x : V → C, subsetTestFn G ι vars s U x = (extendedR G ι vars s u x) * (∏ v ∈ U.erase u, extendedR G ι vars s v x) * vars.z (x s) := by
    intro x
    simp [subsetTestFn];
    rw [ ← Finset.mul_prod_erase _ _ hu, mul_comm ];
  -- Define g(c, i) and K(x) as described.
  set g : C → C → S := fun c i =>
    vars.z c *
      (∑ d : C, vars.z d *
        (∑ y ∈ (Finset.univ.filter (· ≠ i)), vars.lam u i y * ι (G.w s u d y))) *
      ι (G.w s u c i)

  set K : (V → C) → S := fun x =>
    (∏ v ∈ U.erase u, extendedR G ι vars s v x) *
      ι (W G ((Finset.univ.erase s).erase u) x);
  -- Show that $K$ is invariant under updates at $s$ and $u$.
  have hK_s : ∀ x c, K (Function.update x s c) = K x := by
    intro x c
    simp [K, extendedR];
    congr! 1;
    · refine' Finset.prod_congr rfl fun v hv => _;
      rw [ Function.update_of_ne ( by intro h; have := hU ( Finset.mem_of_mem_erase hv ) ; aesop ) ];
    · refine' congr_arg _ ( Finset.sum_congr rfl fun M hM => _ );
      refine' Finset.prod_congr rfl fun e he => evalEdge_congr _ _ _ _ _;
      intro v hv; by_cases h : v = s <;> simp_all +decide [ Function.update_apply ] ;
      have := hM.2.1 e he s hv; aesop;
  have hK_u : ∀ x c, K (Function.update x u c) = K x := by
    intro x c
    simp [K, extendedR];
    refine' congrArg₂ _ ( Finset.prod_congr rfl fun v hv => _ ) ( congr_arg _ _ );
    · simp +decide [ show v ≠ u from by aesop ];
    · refine' Finset.sum_congr rfl fun M hM => Finset.prod_congr rfl fun e he => _;
      apply evalEdge_congr;
      intro v hv; by_cases hv' : v = u <;> simp_all +decide [ Function.update_apply ] ;
      have := hM.2.1 e he u hv; aesop;
  have hg : ∑ c : C, ∑ i : C, g c i = 0 := by
    convert column_full_sum_eq_zero G ι vars s u using 1;
    simp +decide only [Finset.mul_sum _ _ _, mul_comm, mul_left_comm, mul_assoc, g];
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring );
  -- Apply the sum_independent_factor_vanishes lemma.
  have h_sum : ∑ x : V → C, g (x s) (x u) * K x = 0 := by
    apply sum_independent_factor_vanishes s u (by
    exact fun h => by simpa [ h ] using hU hu;) g K hK_s hK_u hg;
  convert h_sum using 2 ; simp +decide [ hR, g, K ] ; ring_nf;
  unfold extendedR; ring;

/-
**Subset Column Collapse (Theorem 3.2).**
For any anchor `s` and subset `U ⊆ V \ {s}`, expanding `W(x)` on `s`
and summing over the full color space collapses all expansion columns
whose target vertex lies in `U`.
-/
theorem subset_column_collapse
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (U : Finset V)
    (hU : U ⊆ Finset.univ.erase s) :
    ∑ x : V → C,
      subsetTestFn G ι vars s U x * ι (W G Finset.univ x) =
    ∑ x : V → C,
      subsetTestFn G ι vars s U x *
        ∑ v ∈ (Finset.univ.erase s) \ U,
          ι (G.w s v (x s) (x v)) * ι (W G ((Finset.univ.erase s).erase v) x) := by
  have h_split : ∑ x : V → C, subsetTestFn G ι vars s U x * ι (W G Finset.univ x) =
    ∑ x : V → C, subsetTestFn G ι vars s U x * (∑ v ∈ Finset.univ.erase s, ι (G.w s v (x s) (x v)) * ι (W G ((Finset.univ.erase s).erase v) x)) := by
      refine' Finset.sum_congr rfl fun x _ => _;
      rw [ W_expand ];
      simp +decide [ map_sum, map_mul ];
      congr! 2;
  -- Apply the lemma that allows us to split the sum over a set into a sum over a subset and a sum over the complement.
  have h_split : ∑ x : V → C, subsetTestFn G ι vars s U x * (∑ v ∈ Finset.univ.erase s, ι (G.w s v (x s) (x v)) * ι (W G ((Finset.univ.erase s).erase v) x)) =
    ∑ x : V → C, subsetTestFn G ι vars s U x * (∑ v ∈ U, ι (G.w s v (x s) (x v)) * ι (W G ((Finset.univ.erase s).erase v) x)) +
    ∑ x : V → C, subsetTestFn G ι vars s U x * (∑ v ∈ Finset.univ.erase s \ U, ι (G.w s v (x s) (x v)) * ι (W G ((Finset.univ.erase s).erase v) x)) := by
      rw [ ← Finset.sum_add_distrib, Finset.sum_congr rfl ];
      intro x hx; rw [ ← mul_add, ← Finset.sum_union ( Finset.disjoint_sdiff ), Finset.union_sdiff_of_subset hU ] ;
  have h_zero : ∑ x : V → C, subsetTestFn G ι vars s U x * (∑ v ∈ U, ι (G.w s v (x s) (x v)) * ι (W G ((Finset.univ.erase s).erase v) x)) = 0 := by
    have h_zero : ∑ x : V → C, ∑ v ∈ U, subsetTestFn G ι vars s U x * ι (G.w s v (x s) (x v)) * ι (W G ((Finset.univ.erase s).erase v) x) = 0 := by
      rw [ Finset.sum_comm ];
      exact Finset.sum_eq_zero fun v hv => by simpa only [ mul_assoc ] using single_column_vanishes G ι vars s U v hv hU;
    simpa only [ mul_assoc, Finset.mul_sum _ _ _ ] using h_zero;
  grind

/-- **Global Star Syzygy (Corollary 3.3).**
Choosing `U = V \ {s}` collapses all columns, yielding
`∑_{x} f_{V\{s}}(x) · W(x) = 0`. -/
theorem global_star_syzygy
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) :
    ∑ x : V → C,
      subsetTestFn G ι vars s (Finset.univ.erase s) x *
        ι (W G Finset.univ x) = 0 := by
  rw [subset_column_collapse G ι vars s (Finset.univ.erase s) (Finset.Subset.refl _)]
  simp

/-- **Disconnected Vertices (Definition 3.4).**
For a graph `G` and anchor `s`, the set of vertices `v ≠ s` such that
`w(s, v, a, b) = 0` for all colors `a, b`. -/
noncomputable def disconnectedVertices (G : VCGraph V C R) (s : V) : Finset V :=
  (Finset.univ.erase s).filter fun v =>
    ∀ a b : C, G.w s v a b = 0

/-- **Conditional Graph Syzygy (Corollary 3.5).**
Let `U = (V \ {s}) \ D` where `D` is the set of disconnected vertices.
Then `∑_{x} f_U(x) · W(x) = 0`.

*Proof sketch.* By the Subset Column Collapse with this choice of `U`,
the RHS reduces to the sum of columns for `v ∈ D`. But for `v ∈ D`, all edge
weights `w(s, v, ·, ·) = 0`, so each such column vanishes. -/
theorem conditional_graph_syzygy
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) :
    let U := (Finset.univ.erase s) \ (disconnectedVertices G s)
    ∑ x : V → C,
      subsetTestFn G ι vars s U x *
        ι (W G Finset.univ x) = 0 := by
  intro U
  rw [subset_column_collapse G ι vars s U (Finset.sdiff_subset)]
  apply Finset.sum_eq_zero
  intro x _
  suffices h : ∀ v ∈ (Finset.univ.erase s) \ U, ι (G.w s v (x s) (x v)) = 0 by
    rw [mul_comm]
    rw [Finset.sum_congr rfl (fun v hv => by rw [h v hv, zero_mul])]
    simp
  intro v hv
  have hvD : v ∈ disconnectedVertices G s := by
    simp only [U, disconnectedVertices] at hv ⊢
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
               Finset.mem_filter] at hv ⊢
    tauto
  simp [disconnectedVertices] at hvD
  rw [hvD.2 (x s) (x v)]
  simp
