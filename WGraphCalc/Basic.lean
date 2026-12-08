import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sym

/-!
# Basic VCGraph Object Definitions and Properties

Core definitions for vertex-color-weighted graphs (VCGraph) and their
perfect matching amplitudes.

-/

open Sym2 Finset
open scoped BigOperators

variable {V C R : Type*} [CommRing R] [DecidableEq V] [Fintype V] [LinearOrder V]

/-- The bundled graph structure -/
structure VCGraph (V C R : Type*) [CommRing R] where
  w : V → V → C → C → R
  symm : ∀ u v c d, w u v c d = w v u d c

/-- Evaluate an unordered edge using a given vertex coloring and the weight function -/
def evalEdge (G : VCGraph V C R) (x : V → C) (e : Sym2 V) : R :=
  Sym2.lift ⟨
    fun u v => G.w u v (x u) (x v),
    by
      intro u v
      exact G.symm u v (x u) (x v)
  ⟩ e

/-- A perfect matching on a subset `U` of vertices. Each vertex in `U` belongs to
    exactly one edge in `M`, all edge endpoints lie in `U`, and no edge is a self-loop. -/
def IsPerfectMatchingOn (U : Finset V) (M : Finset (Sym2 V)) : Prop :=
  (∀ v ∈ U, ∃! e, e ∈ M ∧ v ∈ e) ∧
  (∀ e ∈ M, ∀ v, v ∈ e → v ∈ U) ∧
  (∀ e ∈ M, ¬ e.IsDiag)

/-- A perfect matching on the full vertex set. -/
def IsPerfectMatching (M : Finset (Sym2 V)) : Prop :=
  IsPerfectMatchingOn Finset.univ M

/-- Lets Lean automatically check whether `M` is a perfect matching on `U`
    using the IsPerfectMatchingOn definition -/
instance decidableIsPerfectMatchingOn (U : Finset V) (M : Finset (Sym2 V)) :
    Decidable (IsPerfectMatchingOn U M) := by
  unfold IsPerfectMatchingOn
  haveI : ∀ (v : V), Decidable (∃! e, e ∈ M ∧ v ∈ e) := fun v => Fintype.decidableExistsFintype
  infer_instance


/-- The set of all perfect matchings of `U`. -/
def PM (U : Finset V) : Finset (Finset (Sym2 V)) :=
  Finset.univ.filter (IsPerfectMatchingOn U ·)

/-- Weight of a vertex coloring, defined in terms of the edge weights. -/
def W (G : VCGraph V C R) (U : Finset V) (x : V → C) : R :=
  ∑ M ∈ PM U, ∏ e ∈ M, evalEdge G x e

/-- A vertex coloring is monochromate if all vertices map to the same color. -/
def Monochrome {V C : Type*} (x : V → C) : Prop :=
  ∃ c : C, ∀ v : V, x v = c

/-- A coloring is multicolor if it is not monochrome. -/
def Multicolor {V C : Type*} (x : V → C) : Prop :=
  ¬ Monochrome x

/-- A graph is Monochromatic if the weights of all monochrome vertex colorings are one,
    and the weights of all multicolor vertex colorings are zero. -/
def IsMonochromaticGraph {V C R : Type*} [CommRing R] [DecidableEq V] [Fintype V]
    (G : VCGraph V C R) : Prop :=
  (∀ x : V → C, Monochrome x → W G Finset.univ x = 1) ∧
  (∀ x : V → C, Multicolor x → W G Finset.univ x = 0)


-- ============================================================
-- Basic helpers
-- ============================================================

omit [DecidableEq V] [Fintype V] [LinearOrder V] in
/-- The "ghost dependency" congr lemma: if two colorings agree on the edge,
    the evaluation is equal -/
lemma evalEdge_congr (G : VCGraph V C R) (e : Sym2 V) (x y : V → C)
    (h : ∀ v ∈ e, x v = y v) :
    evalEdge G x e = evalEdge G y e := by
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hu : x u = y u := h u (by simp)
    have hv : x v = y v := h v (by simp)
    simp [evalEdge, hu, hv]

