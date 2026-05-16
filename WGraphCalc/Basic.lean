import WGraphCalc.PerfectMatching

/-!
# Basic Graph Object Definitions and Properties

Core definitions for vertex-color-weighted graphs (VCGraph) and their
perfect matching amplitudes.
-/

open Sym2 Finset
open scoped BigOperators
open PerfectMatchingSum

variable {V C R : Type*} [CommRing R] [DecidableEq V] [Fintype V] [LinearOrder V]

/-- The bundled graph structure -/
structure VCGraph (V C R : Type*) [CommRing R] where
  w : V → V → C → C → R
  symm : ∀ u v c d, w u v c d = w v u d c

/-- Evaluate an unordered edge by lifting the weight function -/
def evalEdge (G : VCGraph V C R) (x : V → C) (e : Sym2 V) : R :=
  Sym2.lift ⟨
    fun u v => G.w u v (x u) (x v),
    by
      intro u v
      exact G.symm u v (x u) (x v)
  ⟩ e

omit [DecidableEq V] [Fintype V] [LinearOrder V] in
/-- The "ghost dependency" congr lemma: if two colorings agree on the edge, the evaluation is equal -/
lemma evalEdge_congr (G : VCGraph V C R) (e : Sym2 V) (x y : V → C)
    (h : ∀ v ∈ e, x v = y v) :
    evalEdge G x e = evalEdge G y e := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hu : x u = y u := h u (by simp)
    have hv : x v = y v := h v (by simp)
    simp [evalEdge, hu, hv]

/-- The abstract algebraic definition of the weight polynomial -/
def W (G : VCGraph V C R) (U : Finset V) (x : V → C) : R :=
  ∑ M ∈ PM U, ∏ e ∈ M, evalEdge G x e

/-- A coloring is monochromatic if all vertices map to the same color. -/
def Monochrome {V C : Type*} (x : V → C) : Prop :=
  ∃ c : C, ∀ v : V, x v = c

/-- A coloring is multicolor if it is not monochromatic. -/
def Multicolor {V C : Type*} (x : V → C) : Prop :=
  ¬ Monochrome x

/--
The abstract property of being a monochromatic graph.
Notice this uses the abstract algebraic polynomial `W`.
-/
def IsMonochromaticGraph {V C R : Type*} [CommRing R] [DecidableEq V] [Fintype V]
    (G : VCGraph V C R) : Prop :=
  (∀ x : V → C, Monochrome x → W G Finset.univ x = 1) ∧
  (∀ x : V → C, Multicolor x → W G Finset.univ x = 0)

lemma W_empty_eq_one {V C R : Type*} [CommRing R] [DecidableEq V] [Fintype V]
    (G : VCGraph V C R) (x : V → C) :
    W G ∅ x = 1 := by
  simp [W, PM_empty]
