/-
  VCWeight/Matching.lean
  Perfect matching definitions and the perfect matching amplitude W.
-/
import VCWeight.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Finset.Sym

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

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
