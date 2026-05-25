
import Mathlib
import WGraphCalc.Basic
import WGraphCalc.PerfectMatching

open Sym2 Finset
open scoped BigOperators
open PerfectMatchingSum

variable {V C R : Type*} [CommRing R] [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C]

/-- A multi-edge has at least two distinct color assignments that evaluate to non-zero. -/
def IsMultiedge (G : VCGraph V C R) (u v : V) : Prop :=
  ∃ a b c d : C, (a ≠ c ∨ b ≠ d) ∧ G.w u v a b ≠ 0 ∧ G.w u v c d ≠ 0

/-- A multi-color edge has at least one assignment of distinct colors that evaluates to non-zero. -/
def IsMulticolorEdge (G : VCGraph V C R) (u v : V) : Prop :=
  ∃ a b : C, a ≠ b ∧ G.w u v a b ≠ 0

/-!
================================================================================
1. THE PARITY-LOCKED INVOLUTION PROPERTY
================================================================================
We define a structure that strictly enforces the bridge, shadow, and parity
cancellation rules from the paper.
-/

/-- The formal definition of a graph governed by a Parity-Locked Involution. -/
structure ParityLockedInvolution (G : VCGraph V C R) (pi : V ≃ V) where
  -- 1. Fixed-point-free involution
  pi_fixed_point_free : ∀ v, pi v ≠ v
  pi_involution : ∀ v, pi (pi v) = v

  -- 2. The Bridge Edges (Monochrome weight 1)
  bridge_weight_mono : ∀ v c, G.w v (pi v) c c = 1
  bridge_weight_multi : ∀ v c d, c ≠ d → G.w v (pi v) c d = 0

  -- 3. Multi-edges are strictly multi-color
  multi_multicolor_only : ∀ u v c, u ≠ pi v → G.w u v c c = 0

  -- 4. Shadow Symmetry and Parity Cancellation
  -- If (u, v) evaluates to non-zero for (c, d), its shadow (pi u, pi v)
  -- must cancel the product of their respective bridges.
  parity_cancellation : ∀ u v c d,
    u ≠ pi v → c ≠ d → G.w u v c d ≠ 0 →
    G.w u v c d * G.w (pi u) (pi v) c d = -1

  -- 5. Transition Uniqueness (Degree Restriction)
  -- For any vertex and any specific color transition (c -> d), there is at most
  -- ONE active multi-edge available. This isolates the 4-cycles.
  degree_restriction : ∀ v c d, c ≠ d →
    ∃! u, u ≠ pi v ∧ G.w v u c d ≠ 0

  -- 6. Isolation
  -- All edges outside the bridges and the designated multi-edges evaluate to 0.
  -- (Implicitly handled by the degree restriction above combined with the weights).

section ParityLockedProperties

variable {G : VCGraph V C R} {pi : V ≃ V}

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] in
/-- Any Parity-Locked graph automatically contains multi-edges on its bridges. -/
lemma multiedge_of_parityLocked [Nontrivial R] (h_parity : ParityLockedInvolution G pi)
    (v : V) (c d : C) (h_neq : c ≠ d) :
    IsMultiedge G v (pi v) := by
  use c, c, d, d
  -- (a ≠ c ∨ b ≠ d) is satisfied by c ≠ d
  refine ⟨Or.inl h_neq, ?_, ?_⟩
  · rw [h_parity.bridge_weight_mono v c]
    exact one_ne_zero
  · rw [h_parity.bridge_weight_mono v d]
    exact one_ne_zero

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] in
/-- Any Parity-Locked graph automatically contains multi-color edges. -/
lemma multicolor_of_parityLocked (h_parity : ParityLockedInvolution G pi)
    (v : V) (c d : C) (h_neq : c ≠ d) :
    ∃ u, IsMulticolorEdge G v u := by
  -- Destructure the ExistsUnique: ⟨witness, ⟨property_part1, property_part2⟩, uniqueness_proof⟩
  obtain ⟨u, ⟨_, hu_nz⟩, _⟩ := h_parity.degree_restriction v c d h_neq
  use u, c, d
  --exact ⟨h_neq, hu_nz⟩

end ParityLockedProperties


section MasterTheorem

/-!
================================================================================
2. THE 4-CYCLE DEFINITIONS
================================================================================
-/

/-- The two bridge edges associated with the transition vertices (u, v). -/
def cycleBridges (pi : V ≃ V) (u v : V) : Finset (Sym2 V) :=
  {s(u, pi u), s(v, pi v)}

/-- The two multi-edges associated with the transition vertices (u, v). -/
def cycleMultis (pi : V ≃ V) (u v : V) : Finset (Sym2 V) :=
  {s(u, v), s(pi u, pi v)}

/-- The core geometric toggle: swaps bridges for multi-edges and vice versa.
    If the matching does not fully contain either set, it does nothing. -/
def toggleCycle (pi : V ≃ V) (u v : V) (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if cycleBridges pi u v ⊆ M then
    (M \ cycleBridges pi u v) ∪ cycleMultis pi u v
  else if cycleMultis pi u v ⊆ M then
    (M \ cycleMultis pi u v) ∪ cycleBridges pi u v
  else
    M

/-!
================================================================================
3. THE DETERMINISTIC TARGET SELECTORS
================================================================================
We isolate a 4-cycle by searching the coloring `x` for a single active multi-edge.
-/

section DeterministicTarget

variable (G : VCGraph V C R) {pi : V ≃ V}

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] in
/-- A state is "active" if it contains at least one active (non-zero) multi-edge. -/
def IsActiveState (x : V → C) : Prop :=
  ∃ v u, x v ≠ x u ∧ G.w v u (x v) (x u) ≠ 0

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] in
/-- Extract the active vertex `v`. -/
noncomputable def targetV (x : V → C) (h_active : IsActiveState G x) : V :=
  Classical.choose h_active

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] in
/-- Extract the active target `u` (the equivalent of v + 2). -/
noncomputable def targetU (x : V → C) (h_active : IsActiveState G x) : V :=
  Classical.choose (Classical.choose_spec h_active)

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] in
/-- Properties of the extracted multi-edge. -/
lemma target_active_spec (x : V → C) (h_active : IsActiveState G x) :
    x (targetV G x h_active) ≠ x (targetU G x h_active) ∧
    G.w (targetV G x h_active) (targetU G x h_active) (x (targetV G x h_active)) (x (targetU G x h_active)) ≠ 0 :=
  Classical.choose_spec (Classical.choose_spec h_active)

end DeterministicTarget

/-!
================================================================================
4. THE DETERMINISTIC TOGGLE AND INVOLUTION LEMMAS
================================================================================
-/

variable (G : VCGraph V C R) (pi : V ≃ V)
variable (h_parity : ParityLockedInvolution G pi)
variable (x : V → C)

/-- The isolated product of edge weights for a single perfect matching. -/
def W_pm (M : Finset (Sym2 V)) : R :=
  ∏ e ∈ M, evalEdge G x e

omit [DecidableEq C] [Fintype C] in
lemma W_eq_sum_W_pm :
    W G Finset.univ x = ∑ M ∈ PM Finset.univ, W_pm G x M := by
  rfl

open Classical in
/-- The deterministic Involution toggle.
    Uses Dependent If-Then-Else (dite) to safely pass the active proof to the extractors. -/
noncomputable def Phi (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if h_active : IsActiveState G x then
    let v := targetV G x h_active
    let u := targetU G x h_active
    toggleCycle pi u v M
  else
    M

-- Add h_multi to ensure these lemmas are only evaluated in the Multicolor branch!
variable (h_multi : Multicolor x)

-- 1. Φ_x preserves the domain: Toggling a perfect matching yields a perfect matching.
lemma Phi_preserves_PM (G : VCGraph V C R) (pi : V ≃ V) (h_parity : ParityLockedInvolution G pi)
    (x : V → C) (h_multi : Multicolor x) :
    ∀ M ∈ PM (Finset.univ : Finset V),
    Phi G pi x M ∈ PM (Finset.univ : Finset V) := by
  sorry

-- 2. Φ_x is a strict involution: Applying it twice returns the original matching.
lemma Phi_involution (G : VCGraph V C R) (pi : V ≃ V) (h_parity : ParityLockedInvolution G pi)
    (x : V → C) (h_multi : Multicolor x) :
    ∀ M ∈ PM (Finset.univ : Finset V),
    Phi G pi x (Phi G pi x M) = M := by
  sorry

-- 3. Parity Cancellation: If Φ_x modifies M, their amplitudes perfectly cancel.
lemma Phi_cancel (G : VCGraph V C R) (pi : V ≃ V) (h_parity : ParityLockedInvolution G pi)
    (x : V → C) (h_multi : Multicolor x) :
    ∀ M ∈ PM (Finset.univ : Finset V),
    M ≠ Phi G pi x M →
    W_pm G x M + W_pm G x (Phi G pi x M) = 0 := by
  sorry

-- 4. Fixed-Point Annihilation: If Φ_x does nothing, M must contain a zero-weight edge.
lemma Phi_fixed_zero (G : VCGraph V C R) (pi : V ≃ V) (h_parity : ParityLockedInvolution G pi)
    (x : V → C) (h_multi : Multicolor x) :
    ∀ M ∈ PM (Finset.univ : Finset V),
    Phi G pi x M = M →
    W_pm G x M = 0 := by
  sorry

-- 5. Helper lemma combining these properties
/--
If the coloring x is monochromatic, the only non-zero perfect matching
is the canonical bridge matching, and its total weight evaluates to exactly 1.

Proof Strategy:
Show that any matching containing a non-bridge edge evaluates to 0.
Then show the pure bridge matching evaluates to ∏ 1 = 1.
-/
lemma w_eq_one_of_monochrome (h_parity : ParityLockedInvolution G pi)
    (x : V → C) (h_mono : Monochrome x) :
    W G Finset.univ x = 1 := by
  sorry

/--
If a coloring is Multicolor, there exists at least one active multi-edge.
-/
lemma active_of_multicolor (h_parity : ParityLockedInvolution G pi) {x : V → C} (h_multi : Multicolor x) :
    IsActiveState G x := by
  sorry


/-!
================================================================================
5. THE MAIN THEOREM: PARITY LOCKED -> MONOCHROMATIC
================================================================================
-/

/-- The Master Cancellation Theorem: Any graph satisfying the Parity-Locked Involution
    property is mathematically forced to be a monochromatic graph. -/
theorem parity_locked_monochromatic [Nonempty V] (h_parity : ParityLockedInvolution G pi) :
    IsMonochromaticGraph G := by
  -- Split the definition into its two core requirements
  constructor

  · -- Case 1: For Monochrome state `x`: W(x) = 1
    intro x h_mono
    exact w_eq_one_of_monochrome G pi h_parity x h_mono

  · -- Case 2: For Multicolor state `x`: W(x) = 0
    -- We apply `Finset.sum_involution` using our deterministic `Phi` toggle.
    intro x h_multi
    rw [W_eq_sum_W_pm]

    -- Lean 4's sum_involution requires exactly 4 proof obligations in this strict order:
    -- 1. Unconditional Cancellation, 2. Domain Preservation, 3. Fixed Point Zero, 4. Involution.
    refine Finset.sum_involution (f := W_pm G x) (fun M _ => Phi G pi x M) ?_ ?_ ?_ ?_

    · -- Obligation 1: Unconditional Parity Cancellation
      -- We must prove W_pm M + W_pm (Phi M) = 0 for ALL matchings.
      intro M hM
      by_cases h_eq : Phi G pi x M = M
      · have h_z := Phi_fixed_zero G pi h_parity x h_multi M hM h_eq

        -- Evaluate the anonymous function so `rw` can see the raw `Phi`
        change W_pm G x M + W_pm G x (Phi G pi x M) = 0

        -- Substitute the fixed point, apply the zero weight, and compute 0 + 0 = 0
        rw [h_eq, h_z, add_zero]

      · -- If it's not a fixed point, they perfectly cancel
        exact Phi_cancel G pi h_parity x h_multi M hM (Ne.symm h_eq)

    · -- Obligation 2: Fixed Point Annihilation (Contrapositive)
      -- Mathlib 4 expects: W_pm G x M ≠ 0 → Phi M ≠ M
      intro M hM h_nz h_eq
      -- If Phi M = M, then W_pm M = 0, which contradicts h_nz
      apply h_nz
      exact Phi_fixed_zero G pi h_parity x h_multi M hM h_eq

    · -- Obligation 3: Domain Preservation
      intro M hM
      exact Phi_preserves_PM G pi h_parity x h_multi M hM

    · -- Obligation 4: Strict Involution
      intro M hM
      exact Phi_involution G pi h_parity x h_multi M hM

end MasterTheorem

/-!
================================================================================
6. GRAPH BUILDERS FOR 4k+2 AND 4k
================================================================================
We construct the specific adjacency matrices / weight functions for the two families.
-/

section GraphBuilders

variable (R : Type*) [CommRing R]

/-- The bijection defining the involution pi(2m) = 2m+1 for both graph families. -/
def cycleInvolution {m : ℕ} [NeZero m] : ZMod m ≃ ZMod m where
  toFun := fun v => if m % 2 = 0 then (if v.val % 2 = 0 then v + 1 else v - 1) else v
  invFun := fun v => if m % 2 = 0 then (if v.val % 2 = 0 then v + 1 else v - 1) else v
  left_inv := fun v => by
    dsimp
    by_cases hm : m % 2 = 0
    · simp only [if_pos hm]

      -- Safely establish 1 < m without division
      have h_m_pos : 1 < m := by
        have h_nz : m ≠ 0 := NeZero.ne m
        omega
      haveI : Fact (1 < m) := ⟨h_m_pos⟩

      by_cases h : v.val % 2 = 0
      · have eq1 : v + 1 - 1 = v := by ring
        have h_val : (v + 1).val = v.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one m]
          -- Explicitly provide the upper bound so omega can do the parity math natively
          have h_v_lt : v.val < m := ZMod.val_lt v
          apply Nat.mod_eq_of_lt
          omega
        have h2 : ¬((v + 1).val % 2 = 0) := by rw [h_val]; omega
        rw [if_pos h, if_neg h2, eq1]
      · have eq1 : v - 1 + 1 = v := by ring
        have h_val : (v - 1).val = v.val - 1 := by
          have h_one : (1 : ZMod m).val = 1 := ZMod.val_one m
          have h_le : (1 : ZMod m).val ≤ v.val := by
            rw [h_one]
            -- Since v is odd (¬ v.val % 2 = 0), omega knows v >= 1
            omega
          have hs := ZMod.val_sub h_le
          rw [h_one] at hs
          exact hs
        have h2 : (v - 1).val % 2 = 0 := by rw [h_val]; omega
        rw [if_neg h, if_pos h2, eq1]
    · simp only [if_neg hm]
  right_inv := fun v => by
    dsimp
    by_cases hm : m % 2 = 0
    · simp only [if_pos hm]

      have h_m_pos : 1 < m := by
        have h_nz : m ≠ 0 := NeZero.ne m
        omega
      haveI : Fact (1 < m) := ⟨h_m_pos⟩

      by_cases h : v.val % 2 = 0
      · have eq1 : v + 1 - 1 = v := by ring
        have h_val : (v + 1).val = v.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one m]
          have h_v_lt : v.val < m := ZMod.val_lt v
          apply Nat.mod_eq_of_lt
          omega
        have h2 : ¬((v + 1).val % 2 = 0) := by rw [h_val]; omega
        rw [if_pos h, if_neg h2, eq1]
      · have eq1 : v - 1 + 1 = v := by ring
        have h_val : (v - 1).val = v.val - 1 := by
          have h_one : (1 : ZMod m).val = 1 := ZMod.val_one m
          have h_le : (1 : ZMod m).val ≤ v.val := by
            rw [h_one]
            omega
          have hs := ZMod.val_sub h_le
          rw [h_one] at hs
          exact hs
        have h2 : (v - 1).val % 2 = 0 := by rw [h_val]; omega
        rw [if_neg h, if_pos h2, eq1]
    · simp only [if_neg hm]

/-- Graph Builder for |V| = 4k + 2.
    Constructs the two disjoint cycles (one positive, one negative).
    Uses strict directional color-coding to satisfy the degree restriction axiom. -/
def build4k2Graph (k : ℕ) : VCGraph (ZMod (4 * k + 2)) (ZMod 2) R where
  w := fun u v c d =>
    -- Bridge edges: Monochromatic only
    if c = d ∧ ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) then 1

    -- Even Cycle (Positive): Strictly directed color activation (1 -> 0 forward, 0 -> 1 backward)
    else if ((u.val % 2 = 0 ∧ v = u + 2 ∧ c = 1 ∧ d = 0) ∨
             (v.val % 2 = 0 ∧ u = v + 2 ∧ c = 0 ∧ d = 1)) then 1

    -- Odd Cycle (Negative): Strictly directed color activation (1 -> 0 forward, 0 -> 1 backward)
    else if ((u.val % 2 = 1 ∧ v = u + 2 ∧ c = 1 ∧ d = 0) ∨
             (v.val % 2 = 1 ∧ u = v + 2 ∧ c = 0 ∧ d = 1)) then -1

    else 0

  symm := by
    intro u v c d
    have hc : c = d ↔ d = c := by constructor <;> rintro rfl <;> rfl
    have h_br : ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) ↔
                ((v.val % 2 = 0 ∧ u = v + 1) ∨ (u.val % 2 = 0 ∧ v = u + 1)) := Or.comm

    -- Symmetry proof for the directional even cycle
    have h_even : ((u.val % 2 = 0 ∧ v = u + 2 ∧ c = 1 ∧ d = 0) ∨
                   (v.val % 2 = 0 ∧ u = v + 2 ∧ c = 0 ∧ d = 1)) ↔
                  ((v.val % 2 = 0 ∧ u = v + 2 ∧ d = 1 ∧ c = 0) ∨
                   (u.val % 2 = 0 ∧ v = u + 2 ∧ d = 0 ∧ c = 1)) := by
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩

    -- Symmetry proof for the directional odd cycle
    have h_odd : ((u.val % 2 = 1 ∧ v = u + 2 ∧ c = 1 ∧ d = 0) ∨
                  (v.val % 2 = 1 ∧ u = v + 2 ∧ c = 0 ∧ d = 1)) ↔
                 ((v.val % 2 = 1 ∧ u = v + 2 ∧ d = 1 ∧ c = 0) ∨
                  (u.val % 2 = 1 ∧ v = u + 2 ∧ d = 0 ∧ c = 1)) := by
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩

    simp only [hc, h_br, h_even, h_odd]

/-- Graph Builder for |V| = 4k.
    Constructs the single contiguous, directionally color-coded 4k-cycle. -/
def build4kGraph (k : ℕ) : VCGraph (ZMod (4 * k)) (ZMod 2) R where
  w := fun u v c d =>
    -- Bridge edges: Monochromatic only
    if c = d ∧ ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) then 1

    -- Cross-edge (0,3): Positive directional (1 -> 0 forward, 0 -> 1 backward)
    else if ((u = 0 ∧ v = 3 ∧ c = 1 ∧ d = 0) ∨
             (v = 0 ∧ u = 3 ∧ c = 0 ∧ d = 1)) then 1

    -- Cross-edge (1,2): Negative directional (Shadow)
    else if ((u = 1 ∧ v = 2 ∧ c = 1 ∧ d = 0) ∨
             (v = 1 ∧ u = 2 ∧ c = 0 ∧ d = 1)) then -1

    -- Even Path: Positive directional (excluding 0)
    else if ((u.val % 2 = 0 ∧ v = u + 2 ∧ u ≠ 0 ∧ v ≠ 0 ∧ c = 1 ∧ d = 0) ∨
             (v.val % 2 = 0 ∧ u = v + 2 ∧ v ≠ 0 ∧ u ≠ 0 ∧ c = 0 ∧ d = 1)) then 1

    -- Odd Path: Negative directional (excluding 1)
    else if ((u.val % 2 = 1 ∧ v = u + 2 ∧ u ≠ 1 ∧ v ≠ 1 ∧ c = 1 ∧ d = 0) ∨
             (v.val % 2 = 1 ∧ u = v + 2 ∧ v ≠ 1 ∧ u ≠ 1 ∧ c = 0 ∧ d = 1)) then -1

    else 0

  symm := by
    intro u v c d
    dsimp
    have hc : c = d ↔ d = c := by constructor <;> rintro rfl <;> rfl
    have h_br : ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) ↔
                ((v.val % 2 = 0 ∧ u = v + 1) ∨ (u.val % 2 = 0 ∧ v = u + 1)) := Or.comm

    -- Symmetry proof for Cross-edge (0,3)
    have h_c1 : ((u = 0 ∧ v = 3 ∧ c = 1 ∧ d = 0) ∨ (v = 0 ∧ u = 3 ∧ c = 0 ∧ d = 1)) ↔
                ((v = 0 ∧ u = 3 ∧ d = 1 ∧ c = 0) ∨ (u = 0 ∧ v = 3 ∧ d = 0 ∧ c = 1)) := by
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩

    -- Symmetry proof for Cross-edge (1,2)
    have h_c2 : ((u = 1 ∧ v = 2 ∧ c = 1 ∧ d = 0) ∨ (v = 1 ∧ u = 2 ∧ c = 0 ∧ d = 1)) ↔
                ((v = 1 ∧ u = 2 ∧ d = 1 ∧ c = 0) ∨ (u = 1 ∧ v = 2 ∧ d = 0 ∧ c = 1)) := by
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inr ⟨h1, h2, h4, h3⟩
        · exact Or.inl ⟨h1, h2, h4, h3⟩

    -- Symmetry proof for Even Path
    have h_even : ((u.val % 2 = 0 ∧ v = u + 2 ∧ u ≠ 0 ∧ v ≠ 0 ∧ c = 1 ∧ d = 0) ∨
                   (v.val % 2 = 0 ∧ u = v + 2 ∧ v ≠ 0 ∧ u ≠ 0 ∧ c = 0 ∧ d = 1)) ↔
                  ((v.val % 2 = 0 ∧ u = v + 2 ∧ v ≠ 0 ∧ u ≠ 0 ∧ d = 1 ∧ c = 0) ∨
                   (u.val % 2 = 0 ∧ v = u + 2 ∧ u ≠ 0 ∧ v ≠ 0 ∧ d = 0 ∧ c = 1)) := by
      constructor
      · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩)
        · exact Or.inr ⟨h1, h2, h3, h4, h6, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4, h6, h5⟩
      · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩)
        · exact Or.inr ⟨h1, h2, h3, h4, h6, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4, h6, h5⟩

    -- Symmetry proof for Odd Path
    have h_odd : ((u.val % 2 = 1 ∧ v = u + 2 ∧ u ≠ 1 ∧ v ≠ 1 ∧ c = 1 ∧ d = 0) ∨
                  (v.val % 2 = 1 ∧ u = v + 2 ∧ v ≠ 1 ∧ u ≠ 1 ∧ c = 0 ∧ d = 1)) ↔
                 ((v.val % 2 = 1 ∧ u = v + 2 ∧ v ≠ 1 ∧ u ≠ 1 ∧ d = 1 ∧ c = 0) ∨
                  (u.val % 2 = 1 ∧ v = u + 2 ∧ u ≠ 1 ∧ v ≠ 1 ∧ d = 0 ∧ c = 1)) := by
      constructor
      · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩)
        · exact Or.inr ⟨h1, h2, h3, h4, h6, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4, h6, h5⟩
      · rintro (⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩)
        · exact Or.inr ⟨h1, h2, h3, h4, h6, h5⟩
        · exact Or.inl ⟨h1, h2, h3, h4, h6, h5⟩

    simp only [hc, h_br, h_c1, h_c2, h_even, h_odd]


/-!
================================================================================
7. VERIFICATION AND EXISTENCE THEOREMS
================================================================================
-/

/-- Prove that the 4k+2 construction satisfies the structural phase-lock rules. -/
lemma build4k2_isParityLocked {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    ParityLockedInvolution (build4k2Graph R k) cycleInvolution := by
  sorry

/-- Prove that the 4k construction satisfies the structural phase-lock rules.
    Requires k ≠ 0 so that ZMod (4*k) is finite. -/
lemma build4k_isParityLocked {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    ParityLockedInvolution (build4kGraph R k) cycleInvolution := by
  sorry

/-- Final Theorem: The 4k+2 graph is monochromatic. -/
theorem build4k2_isMonochromatic {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    IsMonochromaticGraph (build4k2Graph R k) :=
  parity_locked_monochromatic (build4k2Graph R k) cycleInvolution (build4k2_isParityLocked k)

/-- Final Theorem: The 4k graph is monochromatic.
    Requires k ≠ 0 so that ZMod (4*k) is finite. -/
theorem build4k_isMonochromatic {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    IsMonochromaticGraph (build4kGraph R k) :=
  parity_locked_monochromatic (build4kGraph R k) cycleInvolution (build4k_isParityLocked k)

end GraphBuilders

section ExistenceSummary

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- For |V| = 4k + 2, the graph is monochromatic, has multi-edges, and has multicolor edges. -/
theorem summary_4k2_graph (k : ℕ) [NeZero k] :
    IsMonochromaticGraph (build4k2Graph R k) ∧
    (∃ u v, IsMultiedge (build4k2Graph R k) u v) ∧
    (∃ u v, IsMulticolorEdge (build4k2Graph R k) u v) := by
  refine ⟨build4k2_isMonochromatic k, ?_, ?_⟩
  · -- Supply vertex 0 and the two colors 0 and 1
    use 0, cycleInvolution 0
    exact multiedge_of_parityLocked (build4k2_isParityLocked k) 0 0 1 (by decide)
  · -- Extract the target vertex from the degree restriction
    have h_multi := multicolor_of_parityLocked (build4k2_isParityLocked (R := R) k) 0 0 1 (by decide)
    obtain ⟨u, hu⟩ := h_multi
    exact ⟨0, u, hu⟩

/-- For |V| = 4k, the graph is monochromatic, has multi-edges, and has multicolor edges.
    Requires k ≠ 0 so that |V| ≥ 4. -/
theorem summary_4k_graph (k : ℕ) [NeZero k] :
    IsMonochromaticGraph (build4kGraph R k) ∧
    (∃ u v, IsMultiedge (build4kGraph R k) u v) ∧
    (∃ u v, IsMulticolorEdge (build4kGraph R k) u v) := by
  refine ⟨build4k_isMonochromatic k, ?_, ?_⟩
  · -- Supply vertex 0 and the two colors 0 and 1
    use 0, cycleInvolution 0
    exact multiedge_of_parityLocked (build4k_isParityLocked k) 0 0 1 (by decide)
  · -- Extract the target vertex from the degree restriction
    have h_multi := multicolor_of_parityLocked (build4k_isParityLocked (R := R) k) 0 0 1 (by decide)
    obtain ⟨u, hu⟩ := h_multi
    exact ⟨0, u, hu⟩

end ExistenceSummary

section AbstractExistence

variable (R : Type*) [CommRing R] [Nontrivial R]

/-!
================================================================================
8. GRAPH ISOMORPHISM UTILITIES
================================================================================
It obviously does not matter how we label V and C,
but to convert an explicit construction on a specific V,C,
to an existence proof not referencing the details of the construction,
we need to actually prove that how we label V and C does not effect the properties.

NOTE: With a little more work this could be wrapped in a structure that
mathlib understands to allow tactics to use the isomorphism for us.
That would make additional construction -> existence statements flow easily.
Something to consider for the future.
-/

/-- Helper to transfer a graph across bijections for V and C. -/
def mapGraph {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C') : VCGraph V C R where
  w := fun u v c d => G.w (equivV u) (equivV v) (equivC c) (equivC d)
  symm := fun u v c d => G.symm (equivV u) (equivV v) (equivC c) (equivC d)

omit [DecidableEq C] [Fintype C] [Nontrivial R] in
lemma mapGraph_isMonochromatic {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C')
    (hG : IsMonochromaticGraph G) : IsMonochromaticGraph (mapGraph R G equivV equivC) := by

  -- Unroll the definition of the monochromatic property
  unfold IsMonochromaticGraph at hG ⊢
  obtain ⟨hG_mono, hG_multi⟩ := hG

  -- 1. Construct the edge bijection E : Sym2 V ≃ Sym2 V'
  let E : Sym2 V ≃ Sym2 V' := Equiv.mk (Sym2.map equivV) (Sym2.map equivV.symm)
    (fun e => by induction e using Sym2.inductionOn with | hf a b => simp)
    (fun e => by induction e using Sym2.inductionOn with | hf a b => simp)

  -- 2. Build local geometric helpers for E to avoid 'dsimp' failures on edge membership
  have h_v_in_E : ∀ e v, v ∈ e ↔ equivV v ∈ E e := by
    intro e v
    induction e using Sym2.inductionOn with | hf a b =>
    change v ∈ Sym2.mk (a, b) ↔ equivV v ∈ Sym2.mk (equivV a, equivV b)
    simp only [Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · left; rfl
      · right; rfl
    · rintro h
      rcases h with h | h
      · left; exact equivV.injective h
      · right; exact equivV.injective h

  have h_v_in_E_symm : ∀ e' v', v' ∈ e' ↔ equivV.symm v' ∈ E.symm e' := by
    intro e' v'
    induction e' using Sym2.inductionOn with | hf a b =>
    change v' ∈ Sym2.mk (a, b) ↔ equivV.symm v' ∈ Sym2.mk (equivV.symm a, equivV.symm b)
    simp only [Sym2.mem_iff]
    constructor
    · rintro (rfl | rfl)
      · left; rfl
      · right; rfl
    · rintro h
      rcases h with h | h
      · left; exact equivV.symm.injective h
      · right; exact equivV.symm.injective h

  have h_diag_E : ∀ e, (E e).IsDiag ↔ e.IsDiag := by
    intro e
    induction e using Sym2.inductionOn with | hf a b =>
    change (Sym2.mk (equivV a, equivV b)).IsDiag ↔ (Sym2.mk (a, b)).IsDiag
    simp only [Sym2.mk_isDiag_iff]
    constructor
    · intro h
      exact equivV.injective h
    · intro h; rw [h]

  have h_diag_E_symm : ∀ e', (E.symm e').IsDiag ↔ e'.IsDiag := by
    intro e'
    induction e' using Sym2.inductionOn with | hf a b =>
    change (Sym2.mk (equivV.symm a, equivV.symm b)).IsDiag ↔ (Sym2.mk (a, b)).IsDiag
    simp only [Sym2.mk_isDiag_iff]
    constructor
    · intro h
      exact equivV.symm.injective h
    · intro h; rw [h]

  -- 3. The Core Translation: Evaluate the full weight polynomial W(x) mapped across E
  have W_eq : ∀ x : V → C, W (mapGraph R G equivV equivC) Finset.univ x = W G Finset.univ (fun v' => equivC (x (equivV.symm v'))) := by
    intro x
    let x' := fun v' => equivC (x (equivV.symm v'))
    unfold W

    -- Map the sum perfectly from PM V to PM V'
    refine Finset.sum_bij (fun M _ => Finset.image E M) ?_ ?_ ?_ ?_

    · -- Obligation 1: Domain Preservation (M maps to a valid matching M')
      intro M hM
      simp only [PM, mem_filter, mem_univ, true_and] at hM ⊢
      unfold IsPerfectMatchingOn at hM ⊢
      rcases hM with ⟨hM1, hM2, hM3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v' _
        let v := equivV.symm v'
        rcases hM1 v (mem_univ v) with ⟨e, ⟨heM, hev⟩, he_uniq⟩
        use E e
        refine ⟨⟨mem_image_of_mem E heM, ?_⟩, ?_⟩
        · have h_eq : v' = equivV v := (equivV.apply_symm_apply v').symm
          rw [h_eq]
          exact (h_v_in_E e v).mp hev
        · intro e' ⟨he'M, he'v'⟩
          rcases mem_image.mp he'M with ⟨e_orig, he_origM, rfl⟩
          have hev_orig : v ∈ e_orig := by
            apply (h_v_in_E e_orig v).mpr
            have h_eq : equivV v = v' := equivV.apply_symm_apply v'
            rwa [h_eq]
          have h_eq2 := he_uniq e_orig ⟨he_origM, hev_orig⟩
          rw [h_eq2]
      · intro e' he' v' hv'
        exact mem_univ v'
      · intro e' he' hdiag
        rcases mem_image.mp he' with ⟨e, heM, rfl⟩
        apply hM3 e heM
        exact (h_diag_E e).mp hdiag

    · -- Obligation 2: Injectivity (E forms an injective map of matchings)
      intro M1 hM1 M2 hM2 heq

      -- Evaluate the anonymous function application to expose the raw Finset equality
      change Finset.image E M1 = Finset.image E M2 at heq

      ext e
      constructor
      · intro he
        have h_in : E e ∈ Finset.image E M2 := by rw [← heq]; exact mem_image_of_mem E he
        rcases mem_image.mp h_in with ⟨e2, he2, he2eq⟩
        rwa [E.injective he2eq] at he2
      · intro he
        have h_in : E e ∈ Finset.image E M1 := by rw [heq]; exact mem_image_of_mem E he
        rcases mem_image.mp h_in with ⟨e1, he1, he1eq⟩
        rwa [E.injective he1eq] at he1

    · -- Obligation 3: Surjectivity (E spans every valid matching in V')
      intro M' hM'
      use Finset.image E.symm M'
      refine ⟨?_, ?_⟩
      · simp only [PM, mem_filter, mem_univ, true_and] at hM' ⊢
        unfold IsPerfectMatchingOn at hM' ⊢
        rcases hM' with ⟨hM1, hM2, hM3⟩
        refine ⟨?_, ?_, ?_⟩
        · intro v _
          let v' := equivV v
          rcases hM1 v' (mem_univ v') with ⟨e', ⟨he'M', he'v'⟩, he'_uniq⟩
          use E.symm e'
          refine ⟨⟨mem_image_of_mem E.symm he'M', ?_⟩, ?_⟩
          · have h_eq : v = equivV.symm v' := (equivV.symm_apply_apply v).symm
            rw [h_eq]
            exact (h_v_in_E_symm e' v').mp he'v'
          · intro e ⟨heM, hev⟩
            rcases mem_image.mp heM with ⟨e'_orig, he'_origM, rfl⟩
            have hev' : v' ∈ e'_orig := by
              apply (h_v_in_E_symm e'_orig v').mpr
              have h_eq : equivV.symm v' = v := equivV.symm_apply_apply v
              rwa [h_eq]
            have h_eq2 := he'_uniq e'_orig ⟨he'_origM, hev'⟩
            rw [h_eq2]
        · intro e he x hx
          exact mem_univ x
        · intro e he hdiag
          rcases mem_image.mp he with ⟨e', he'M', rfl⟩
          apply hM3 e' he'M'
          exact (h_diag_E_symm e').mp hdiag
      · -- Evaluate the anonymous function application to expose the nested images
        change Finset.image E (Finset.image E.symm M') = M'
        rw [Finset.image_image]
        have h_id : E ∘ E.symm = id := funext E.apply_symm_apply
        rw [h_id, Finset.image_id]

    · -- Obligation 4: Value Equality (Products evaluate identically point-wise)
      intro M hM
      change ∏ e ∈ M, evalEdge (mapGraph R G equivV equivC) x e = ∏ e ∈ Finset.image E M, evalEdge G x' e
      rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        intro e he
        induction e using Sym2.inductionOn with | hf a b =>
        -- Expose the base evalEdge structure and swap out evaluations
        change G.w (equivV a) (equivV b) (equivC (x a)) (equivC (x b)) = G.w (equivV a) (equivV b) (x' (equivV a)) (x' (equivV b))
        change G.w (equivV a) (equivV b) (equivC (x a)) (equivC (x b)) = G.w (equivV a) (equivV b) (equivC (x (equivV.symm (equivV a)))) (equivC (x (equivV.symm (equivV b))))
        rw [equivV.symm_apply_apply, equivV.symm_apply_apply]
      · intro a _ b _ hab
        exact E.injective hab

  -- 4. Apply our W(x) translation to finish the logical branches
  constructor
  · intro x hx_mono
    let x' : V' → C' := fun v' => equivC (x (equivV.symm v'))
    have hx'_mono : Monochrome x' := by
      rcases hx_mono with ⟨c, hc⟩
      use equivC c
      intro v'
      change equivC (x (equivV.symm v')) = equivC c
      rw [hc (equivV.symm v')]
    have h_W := hG_mono x' hx'_mono
    rw [W_eq x]
    exact h_W

  · intro x hx_multi
    let x' : V' → C' := fun v' => equivC (x (equivV.symm v'))
    have hx'_multi : Multicolor x' := by
      intro h_mono
      apply hx_multi
      rcases h_mono with ⟨c', hc'⟩
      use equivC.symm c'
      intro v
      have h1 := hc' (equivV v)
      change equivC (x (equivV.symm (equivV v))) = c' at h1
      rw [equivV.symm_apply_apply] at h1
      exact equivC.injective (by rw [h1, Equiv.apply_symm_apply])
    have h_W := hG_multi x' hx'_multi
    rw [W_eq x]
    exact h_W

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] [Nontrivial R] in
lemma mapGraph_has_multiedge {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C')
    (hG : ∃ u v, IsMultiedge G u v) : ∃ u v, IsMultiedge (mapGraph R G equivV equivC) u v := by

  -- 1. Unpack the existential witnesses from the original graph G
  rcases hG with ⟨u', v', a', b', c', d', h_neq', h_nz1', h_nz2'⟩

  -- 2. Pass the witnesses backward through the equivalences to V and C
  use equivV.symm u', equivV.symm v'
  use equivC.symm a', equivC.symm b', equivC.symm c', equivC.symm d'

  -- 3. Simplify the mapped weight evaluation for the first color pair
  have h_eval1 : (mapGraph R G equivV equivC).w (equivV.symm u') (equivV.symm v') (equivC.symm a') (equivC.symm b') = G.w u' v' a' b' := by
    change G.w (equivV (equivV.symm u')) (equivV (equivV.symm v')) (equivC (equivC.symm a')) (equivC (equivC.symm b')) = _
    rw [equivV.apply_symm_apply, equivV.apply_symm_apply, equivC.apply_symm_apply, equivC.apply_symm_apply]

  -- 4. Simplify the mapped weight evaluation for the second color pair
  have h_eval2 : (mapGraph R G equivV equivC).w (equivV.symm u') (equivV.symm v') (equivC.symm c') (equivC.symm d') = G.w u' v' c' d' := by
    change G.w (equivV (equivV.symm u')) (equivV (equivV.symm v')) (equivC (equivC.symm c')) (equivC (equivC.symm d')) = _
    rw [equivV.apply_symm_apply, equivV.apply_symm_apply, equivC.apply_symm_apply, equivC.apply_symm_apply]

  refine ⟨?_, ?_, ?_⟩
  · -- 5. Prove that the mapped colors remain distinct by passing equality back through equivC
    rcases h_neq' with h_ac | h_bd
    · left
      intro h_eq
      have h_eq' : equivC (equivC.symm a') = equivC (equivC.symm c') := congrArg equivC h_eq
      rw [equivC.apply_symm_apply, equivC.apply_symm_apply] at h_eq'
      exact h_ac h_eq'
    · right
      intro h_eq
      have h_eq' : equivC (equivC.symm b') = equivC (equivC.symm d') := congrArg equivC h_eq
      rw [equivC.apply_symm_apply, equivC.apply_symm_apply] at h_eq'
      exact h_bd h_eq'

  · -- 6. The first weight is identically the non-zero weight from G
    rw [h_eval1]
    exact h_nz1'

  · -- 7. The second weight is identically the non-zero weight from G
    rw [h_eval2]
    exact h_nz2'

omit [DecidableEq V] [Fintype V] [DecidableEq C] [Fintype C] [Nontrivial R] in
lemma mapGraph_has_multicolor {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C')
    (hG : ∃ u v, IsMulticolorEdge G u v) : ∃ u v, IsMulticolorEdge (mapGraph R G equivV equivC) u v := by

  -- 1. Unpack the existential witnesses from the original graph G
  rcases hG with ⟨u', v', c', d', h_neq', h_nz'⟩

  -- 2. Pass the witnesses backward through the equivalences to V and C
  use equivV.symm u', equivV.symm v'
  use equivC.symm c', equivC.symm d'

  -- 3. Simplify the mapped weight evaluation
  have h_eval : (mapGraph R G equivV equivC).w (equivV.symm u') (equivV.symm v') (equivC.symm c') (equivC.symm d') = G.w u' v' c' d' := by
    change G.w (equivV (equivV.symm u')) (equivV (equivV.symm v')) (equivC (equivC.symm c')) (equivC (equivC.symm d')) = _
    rw [equivV.apply_symm_apply, equivV.apply_symm_apply, equivC.apply_symm_apply, equivC.apply_symm_apply]

  refine ⟨?_, ?_⟩
  · -- 4. Prove that the mapped colors remain distinct by passing equality back through equivC
    intro h_eq
    have h_eq' : equivC (equivC.symm c') = equivC (equivC.symm d') := congrArg equivC h_eq
    rw [equivC.apply_symm_apply, equivC.apply_symm_apply] at h_eq'
    exact h_neq' h_eq'

  · -- 5. The mapped weight is identically the non-zero weight from G
    rw [h_eval]
    exact h_nz'


/-!
================================================================================
9. THE CAPSTONE EXISTENCE THEOREM
================================================================================
-/

omit [DecidableEq C] in
/-- For any even vertex set |V| ≥ 4 and any 2-color set, there exists a monochromatic
    graph that contains both multi-edges and multi-color edges. -/
theorem exists_monochromatic_with_multiedges
    (hV_even : Even (Fintype.card V))
    (hV_ge_4 : Fintype.card V ≥ 4)
    (hC_card : Fintype.card C = 2) :
    ∃ G : VCGraph V C R,
      IsMonochromaticGraph G ∧
      (∃ u v, IsMultiedge G u v) ∧
      (∃ u v, IsMulticolorEdge G u v) := by

  -- Unpack the 'Even' hypothesis into an explicit arithmetic equation for omega
  obtain ⟨m, hm_even⟩ := hV_even

  -- Because |V| is even, it must fall into exactly one of two modulo 4 classes.
  have h_cases : (Fintype.card V) % 4 = 0 ∨ (Fintype.card V) % 4 = 2 := by omega

  -- Resolve the arbitrary color bijection
  have h_equivC : Nonempty (C ≃ ZMod 2) :=
    ⟨Fintype.equivOfCardEq (by rw [hC_card, ZMod.card])⟩
  let equivC := Classical.choice h_equivC

  rcases h_cases with h4k | h4k2

  · -- Case 1: |V| = 4k
    have h_k : ∃ k, Fintype.card V = 4 * k := ⟨Fintype.card V / 4, by omega⟩
    obtain ⟨k, hk_eq⟩ := h_k

    -- Because |V| ≥ 4, k cannot be 0. We inject this into the typeclass system.
    have h_k_ne_zero : k ≠ 0 := by omega
    haveI : NeZero k := ⟨h_k_ne_zero⟩

    have h_equivV : Nonempty (V ≃ ZMod (4 * k)) :=
      ⟨Fintype.equivOfCardEq (by rw [hk_eq, ZMod.card])⟩
    let equivV := Classical.choice h_equivV

    let G_base := build4kGraph R k
    use mapGraph R G_base equivV equivC

    have h_sum := summary_4k_graph R k
    refine ⟨?_, ?_, ?_⟩
    · exact mapGraph_isMonochromatic R G_base equivV equivC h_sum.1
    · exact mapGraph_has_multiedge R G_base equivV equivC h_sum.2.1
    · exact mapGraph_has_multicolor R G_base equivV equivC h_sum.2.2

  · -- Case 2: |V| = 4k + 2
    have h_k : ∃ k, Fintype.card V = 4 * k + 2 := ⟨Fintype.card V / 4, by omega⟩
    obtain ⟨k, hk_eq⟩ := h_k

    -- Because |V| ≥ 4 and |V| % 4 = 2, the smallest possible |V| is 6.
    -- Thus, k ≥ 1. Omega handles this seamlessly.
    have h_k_ne_zero : k ≠ 0 := by omega
    haveI : NeZero k := ⟨h_k_ne_zero⟩

    have h_equivV : Nonempty (V ≃ ZMod (4 * k + 2)) :=
      ⟨Fintype.equivOfCardEq (by rw [hk_eq, ZMod.card])⟩
    let equivV := Classical.choice h_equivV

    let G_base := build4k2Graph R k
    use mapGraph R G_base equivV equivC

    have h_sum := summary_4k2_graph R k
    refine ⟨?_, ?_, ?_⟩
    · exact mapGraph_isMonochromatic R G_base equivV equivC h_sum.1
    · exact mapGraph_has_multiedge R G_base equivV equivC h_sum.2.1
    · exact mapGraph_has_multicolor R G_base equivV equivC h_sum.2.2

end AbstractExistence
