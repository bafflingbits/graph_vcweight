/-
  VCWeight/Monochromatic.lean
  Monochromatic graph definitions and basic properties.
  Based on Section 4 of "Global Star Syzygies and Structural Rigidity
  in Monochromatic Graphs" (nsyz_pass1).
-/
import VCWeight.Matching

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A graph is *monochromatic* if `W(x) = 1` for every monochrome coloring
    and `W(x) = 0` for every non-monochrome coloring. -/
def IsMonochromaticGraph (w : EdgeWeight V C) (hw : IsSymmetricWeight w) : Prop :=
  (∀ x : Coloring V C, IsMonochrome x → W w hw x = 1) ∧
  (∀ x : Coloring V C, ¬IsMonochrome x → W w hw x = 0)

/-! ### Disconnected and connected vertices -/

/-- The set of vertices in `V \ {s}` that are completely disconnected from `s`
    (all edge weights to `s` are zero). -/
noncomputable def disconnectedVertices (w : EdgeWeight V C) (s : V) : Finset V :=
  (Finset.univ.erase s).filter (fun v => ∀ a b : C, w s v a b = 0)

/-- The set of vertices in `V \ {s}` that are connected to `s` by at least one
    non-zero edge weight. This is `N \ D` in the paper. -/
noncomputable def connectedNeighbors (w : EdgeWeight V C) (s : V) : Finset V :=
  (Finset.univ.erase s) \ disconnectedVertices w s

omit [DecidableEq C] in
lemma mem_connectedNeighbors_iff (w : EdgeWeight V C) (s v : V) :
    v ∈ connectedNeighbors w s ↔
      v ≠ s ∧ ∃ a b : C, w s v a b ≠ 0 := by
  constructor
  · intro hv
    simp only [connectedNeighbors, disconnectedVertices, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_erase, Finset.mem_univ] at hv
    obtain ⟨⟨hvs, _⟩, hconn⟩ := hv
    refine ⟨hvs, ?_⟩
    by_contra h
    push_neg at h
    exact hconn ⟨⟨hvs, trivial⟩, h⟩
  · intro ⟨hvs, a, b, hab⟩
    simp only [connectedNeighbors, disconnectedVertices, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_erase, Finset.mem_univ]
    exact ⟨⟨hvs, trivial⟩, fun ⟨_, hall⟩ => hab (hall a b)⟩

omit [DecidableEq C] in
lemma connectedNeighbors_subset (w : EdgeWeight V C) (s : V) :
    connectedNeighbors w s ⊆ Finset.univ.erase s :=
  Finset.sdiff_subset

/-! ### Endpoint-pure edges -/

/-- An edge `(u, v)` is *endpoint-pure for color `c` at `v`* if the only
    non-zero weights on that edge have second color equal to `c`. -/
def IsEndpointPure (w : EdgeWeight V C) (u v : V) (c : C) : Prop :=
  ∀ a : C, ∀ b : C, b ≠ c → w u v a b = 0

/-- An edge `(u, v)` is *bi-pure for color `c`* if the only non-zero weight
    is `w(u, v, c, c)`. -/
def IsBiPure (w : EdgeWeight V C) (u v : V) (c : C) : Prop :=
  ∀ a b : C, (a ≠ c ∨ b ≠ c) → w u v a b = 0

/-- The linear functional `P_{v,y} = ∑_m z_m · w(s, v, m, y)`, which arises
    in the evaluation of the monochrome states in the conditional syzygy. -/
noncomputable def P_edge (w : EdgeWeight V C) (s v : V) (z : C → ℂ) (y : C) : ℂ :=
  ∑ m : C, z m * w s v m y
