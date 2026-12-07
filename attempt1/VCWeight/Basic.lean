/-
  VCWeight/Basic.lean
  Core types and definitions for vertex coloring weight polynomials.
  Based on Section 1 of "Generalized Syzygies and z-Color Rotations
  in Vertex Coloring Weight Polynomials".
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic


open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A vertex coloring assigns a color to each vertex. -/
abbrev Coloring (V C : Type*) := V → C

/-- An edge weight function assigns a complex weight to each edge parameterized
    by endpoint colors. `w v₁ v₂ c₁ c₂` is the weight of the edge from v₁ to v₂
    with color c₁ at v₁ and c₂ at v₂. -/
abbrev EdgeWeight (V C : Type*) := V → V → C → C → ℂ

/-- A weight function is symmetric if `w v₁ v₂ c₁ c₂ = w v₂ v₁ c₂ c₁`
    (undirected edge symmetry). -/
def IsSymmetricWeight (w : EdgeWeight V C) : Prop :=
  ∀ v1 v2 c1 c2, w v1 v2 c1 c2 = w v2 v1 c2 c1

/-- The weight of a specific edge under a coloring. -/
noncomputable def edgeWeightPair (w : EdgeWeight V C) (x : Coloring V C) (u v : V) : ℂ :=
  w u v (x u) (x v)

set_option linter.unusedSectionVars false in
lemma edgeWeightPair_symm {w : EdgeWeight V C} (hw : IsSymmetricWeight w)
    (x : Coloring V C) (u v : V) :
    edgeWeightPair w x u v = edgeWeightPair w x v u := by
  dsimp [edgeWeightPair]
  exact hw u v (x u) (x v)

/-- Edge weight lifted to `Sym2 V` using the symmetry property. -/
noncomputable def edgeWeight (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (x : Coloring V C) : Sym2 V → ℂ :=
  Sym2.lift ⟨edgeWeightPair w x, edgeWeightPair_symm hw x⟩

/-- A monochrome coloring assigns the same color to every vertex. -/
def IsMonochrome (x : Coloring V C) : Prop :=
  ∀ u v : V, x u = x v

/-- The constant coloring assigning color `a` to every vertex. -/
noncomputable def monoColoring (a : C) : Coloring V C := fun _ => a

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
lemma isMono_monoColoring (a : C) : IsMonochrome (monoColoring a : Coloring V C) := by
  intro u v; rfl
