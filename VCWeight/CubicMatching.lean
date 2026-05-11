/-
  VCWeight/CubicMatching.lean
  Statement of the well-known theorem that any cubic graph formed by the
  union of 3 disjoint perfect matchings on |V| ≥ 6 vertices contains at
  least a fourth perfect matching drawn strictly from their edges.

  Referenced in Lemma 5.4 of "Global Star Syzygies and Structural Rigidity
  in Monochromatic Graphs" (nsyz_pass1.tex).
-/
import VCWeight.Matching

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cubic Graph Fourth Matching Theorem.** Any cubic graph formed by the
    union of 3 disjoint perfect matchings on `|V| ≥ 6` vertices contains at
    least a fourth perfect matching `M_mix` formed strictly from a subset of
    their edges, such that `M_mix` is distinct from `M₁`, `M₂`, and `M₃`.

    This is a well-known result in graph theory; the 3-edge-colorable cubic
    graph on ≥ 6 vertices has at least 4 perfect matchings. -/
theorem cubic_graph_fourth_matching
    (hV : Fintype.card V ≥ 6)
    (M1 M2 M3 : Finset (Sym2 V))
    (hM1 : IsPerfectMatching M1)
    (hM2 : IsPerfectMatching M2)
    (hM3 : IsPerfectMatching M3)
    (h_disj12 : Disjoint M1 M2)
    (h_disj13 : Disjoint M1 M3)
    (h_disj23 : Disjoint M2 M3) :
    ∃ M_mix : Finset (Sym2 V),
      IsPerfectMatching M_mix ∧
      M_mix ⊆ M1 ∪ M2 ∪ M3 ∧
      M_mix ≠ M1 ∧ M_mix ≠ M2 ∧ M_mix ≠ M3 := by
  sorry
