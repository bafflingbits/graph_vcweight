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

variable {V C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]
variable {R S : Type*} [CommRing R] [CommRing S]

-- ============================================================================
-- Non-empty neighbors
-- ============================================================================

/-- The **non-empty neighbors** of anchor `s`: vertices `v ≠ s` such that
there exists at least one non-zero edge weight `w(s, v, a, b)`.
Equivalently, `(V \ {s}) \ D` where `D = disconnectedVertices G s`. -/
noncomputable def nonEmptyNeighbors (G : VCGraph V C R) (s : V) : Finset V :=
  (Finset.univ.erase s) \ disconnectedVertices G s

-- ============================================================================
-- Lemma 4.1: Non-Zero Incident Monochrome Edge
-- ============================================================================

/-- **Non-Zero Incident Monochrome Edge (Lemma 4.1).**
In a monochromatic graph, for every vertex `u` and color `c`,
there exists a vertex `v` such that `w(u, v, c, c) ≠ 0`.

*Proof idea.* Since `W(c, c, …, c) = 1 ≠ 0`, there exists a perfect matching
whose product of monochrome-`c` edge weights is non-zero. The vertex `u` must
be incident to some edge `(u, v)` in this matching, and that edge weight
`w(u, v, c, c)` must be non-zero. -/
theorem nonzero_incident_monochrome_edge
    [LinearOrder V] [Nontrivial R]
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    (u : V) (c : C) :
    ∃ v : V, G.w u v c c ≠ 0 := by sorry

-- ============================================================================
-- Lemma 4.2: Impossibility of a Single Non-Empty Neighbor
-- ============================================================================

/-- **Impossibility of a Single Non-Empty Neighbor (Lemma 4.2).**
In a monochromatic graph with `|C| > 1` and `|V| ≥ 4`, no vertex can have
fewer than two non-empty neighbors: `|N \ D| ≥ 2`.

*Proof idea.* Assume `s` has exactly one non-empty neighbor `v`. Then every
perfect matching must use the edge `(s, v)`, so `W(x)` factors as
`w(s, v, x(s), x(v)) · W(V \ {s, v}, x)`. Choosing a bi-color state
`x(s) = x(v) = c`, `x(u) = d` for `u ∉ {s, v}` with `c ≠ d` yields
`W(x) ≠ 0` for a multicolor coloring, contradicting monochromaticity. -/
theorem no_single_nonEmpty_neighbor
    [LinearOrder V] [Nontrivial R]
    (G : VCGraph V C R) (hG : IsMonochromaticGraph G)
    (hC : Fintype.card C > 1) (hV : Fintype.card V ≥ 4)
    (s : V) :
    (nonEmptyNeighbors G s).card ≥ 2 := by sorry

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

/-- **Expansion of the monochrome evaluation.**
The monochrome evaluation expands as:
`f_{N\D}(all, c) = z_c · ∏_{v ∈ N\D} (∑_{y ≠ c} λ_{v, c→y} · P_{v,y})`. -/
theorem monochromeTestFnEval_expand
    (G : VCGraph V C R) (ι : R →+* S)
    (vars : SyzygyVars V C S) (s : V) (c : C) :
    monochromeTestFnEval G ι vars s c =
    vars.z c * ∏ v ∈ nonEmptyNeighbors G s,
      ∑ y ∈ Finset.univ.filter (· ≠ c),
        vars.lam v c y * P_coeff G ι vars s v y := by sorry

-- ============================================================================
-- Theorem 4.3: Algebraic Separation
-- ============================================================================

/-- **Algebraic Separation (Theorem 4.3).**
For a monochromatic graph with `|C| > 2` and `|V| ≥ 4`, the conditional syzygy
separates by color: `f_{N\D}(all, c) = 0` for every color `c`.

*Proof idea.* The syzygy `∑_c f(all, c) = 0` must hold monomial-by-monomial
in the `λ`-variables:

1. **Mixed monomials** (selecting ≥ 2 distinct target colors across the
   neighborhood) are each produced by exactly one anchor color, so they must
   individually vanish.
2. **Pure monomials** (selecting the same target color `b` for every neighbor)
   are shown to vanish by contradiction: if the coefficient `∏ P_{v,b}` were
   non-zero, then varying one vertex to a different target color `c` produces
   a mixed monomial whose coefficient `P_{v₁,c} · ∏_{v≠v₁} P_{v,b}` must be
   zero. Since `∏_{v≠v₁} P_{v,b} ≠ 0` and we are in an integral domain,
   `P_{v₁,c} = 0` for all `v₁` and all `c ≠ b`. But `P_{v,c} = 0` implies
   `w(s,v,m,c) = 0` for all `m`, contradicting Lemma 4.1 (which requires a
   non-zero monochrome edge for every color). -/
theorem algebraic_separation
    [LinearOrder V] [Nontrivial R]
    (G : VCGraph V C R) (ι : R →+* S) [IsDomain S]
    (vars : SyzygyVars V C S)
    (hG : IsMonochromaticGraph G)
    (hC : Fintype.card C > 2) (hV : Fintype.card V ≥ 4)
    (s : V) (c : C) :
    monochromeTestFnEval G ι vars s c = 0 := by sorry
