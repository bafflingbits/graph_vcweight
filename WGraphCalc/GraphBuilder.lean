import WGraphCalc.Basic

/-!
# Graph Builder

Utility for constructing `VCGraph` instances from explicit edge data lists.
-/

-- A type alias to keep our lists clean: (u, v, cu, cv, weight)
abbrev EdgeData (n m : ℕ) (R : Type*) := Fin n × Fin n × Fin m × Fin m × R

/--
A boolean check to see if an edge matches our lookup.
It checks both the direct orientation and the flipped orientation.
-/
def isMatch {n m : ℕ} {R : Type*} (u v : Fin n) (cu cv : Fin m) (edge : EdgeData n m R) : Bool :=
  let ⟨u', v', cu', cv', _⟩ := edge
  (u == u' && v == v' && cu == cu' && cv == cv') ||
  (u == v' && v == u' && cu == cv' && cv == cu')

/--
Because of how we defined `isMatch`, swapping (u, v) and (cu, cv)
is mathematically equivalent to swapping the left and right sides of the || operator.
-/
lemma isMatch_symm {n m : ℕ} {R : Type*} (u v : Fin n) (cu cv : Fin m) (edge : EdgeData n m R) :
    isMatch u v cu cv edge = isMatch v u cv cu edge := by
  rcases edge with ⟨u', v', cu', cv', w⟩
  dsimp [isMatch]
  have h_tautology : ∀ (b1 b2 b3 b4 b5 b6 b7 b8 : Bool),
    (b1 && b2 && b3 && b4 || b5 && b6 && b7 && b8) =
    (b6 && b5 && b8 && b7 || b2 && b1 && b4 && b3) := by
    decide
  exact h_tautology (u == u') (v == v') (cu == cu') (cv == cv')
                    (u == v') (v == u') (cu == cv') (cv == cu')

/-- The lookup function that searches the list for a match -/
def lookupWeight {n m : ℕ} {R : Type*} [CommRing R]
    (edges : List (EdgeData n m R)) (u v : Fin n) (cu cv : Fin m) : R :=
  match edges.find? (isMatch u v cu cv) with
  | some ⟨_, _, _, _, w⟩ => w
  | none => 0

/--
The unified constructor!
It builds the graph and automatically discharges the symmetry proof.
-/
def buildGraph {n m : ℕ} {R : Type*} [CommRing R]
    (edges : List (EdgeData n m R)) : VCGraph (Fin n) (Fin m) R :=
  { w := lookupWeight edges,
    symm := by
      intro u v cu cv
      dsimp [lookupWeight]
      have h : isMatch (R := R) u v cu cv = isMatch (R := R) v u cv cu := by
        ext edge
        exact isMatch_symm u v cu cv edge
      rw [h]
  }
