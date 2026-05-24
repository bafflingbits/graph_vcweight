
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


/-!
================================================================================
2. THE MASTER CANCELLATION THEOREM
================================================================================
-/

section MasterTheorem

variable (G : VCGraph V C R) (pi : V ≃ V)

-- (The toggleCycle and Phi definitions from the previous scaffolding would go here,
-- operating over the `pi` provided to the theorem.)

/-- The Master Cancellation Theorem: Any graph satisfying the Parity-Locked Involution
    property is mathematically forced to be a monochromatic graph. -/
theorem MasterCancellation (h_parity : ParityLockedInvolution G pi) :
    IsMonochromaticGraph G := by
  -- Proof Strategy:
  -- 1. For Monochrome state `x`: Multi-edges are 0, only bridges survive (weight 1).
  -- 2. For Multicolor state `x`: Apply `Finset.sum_involution` using the `Phi`
  --    toggle on the target transition deterministically isolated by `x`.
  sorry

end MasterTheorem

/-!
================================================================================
3. GRAPH BUILDERS FOR 4k+2 AND 4k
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
    Constructs the two disjoint cycles (one positive, one negative). -/
def build4k2Graph (k : ℕ) : VCGraph (ZMod (4 * k + 2)) (ZMod 2) R where
  w := fun u v c d =>
    if c = d ∧ ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) then 1
    else if c ≠ d ∧ ((u.val % 2 = 0 ∧ v = u + 2) ∨ (v.val % 2 = 0 ∧ u = v + 2)) then 1
    else if c ≠ d ∧ ((u.val % 2 = 1 ∧ v = u + 2) ∨ (v.val % 2 = 1 ∧ u = v + 2)) then -1
    else 0
  symm := by
    intro u v c d
    dsimp
    have hc : c = d ↔ d = c := by constructor <;> rintro rfl <;> rfl
    have hne : c ≠ d ↔ d ≠ c := ne_comm
    have h_br : ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) ↔
                ((v.val % 2 = 0 ∧ u = v + 1) ∨ (u.val % 2 = 0 ∧ v = u + 1)) := Or.comm
    have h_mu : ((u.val % 2 = 0 ∧ v = u + 2) ∨ (v.val % 2 = 0 ∧ u = v + 2)) ↔
                ((v.val % 2 = 0 ∧ u = v + 2) ∨ (u.val % 2 = 0 ∧ v = u + 2)) := Or.comm
    have h_sh : ((u.val % 2 = 1 ∧ v = u + 2) ∨ (v.val % 2 = 1 ∧ u = v + 2)) ↔
                ((v.val % 2 = 1 ∧ u = v + 2) ∨ (u.val % 2 = 1 ∧ v = u + 2)) := Or.comm
    simp only [hc, h_br, h_mu, h_sh]

/-- Graph Builder for |V| = 4k.
    Constructs the single contiguous, weaved cycle. -/
def build4kGraph (k : ℕ) : VCGraph (ZMod (4 * k)) (ZMod 2) R where
  w := fun u v c d =>
    if c = d ∧ ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) then 1
    else if c ≠ d ∧ ((u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3)) then 1
    else if c ≠ d ∧ ((u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2)) then -1
    else if c ≠ d ∧ ((u.val % 2 = 0 ∧ v = u + 2 ∧ u ≠ 0 ∧ v ≠ 0) ∨
                     (v.val % 2 = 0 ∧ u = v + 2 ∧ v ≠ 0 ∧ u ≠ 0)) then 1
    else if c ≠ d ∧ ((u.val % 2 = 1 ∧ v = u + 2 ∧ u ≠ 1 ∧ v ≠ 1) ∨
                     (v.val % 2 = 1 ∧ u = v + 2 ∧ v ≠ 1 ∧ u ≠ 1)) then -1
    else 0
  symm := by
    intro u v c d
    dsimp
    have hc : c = d ↔ d = c := by constructor <;> rintro rfl <;> rfl
    have hne : c ≠ d ↔ d ≠ c := ne_comm
    have h_br : ((u.val % 2 = 0 ∧ v = u + 1) ∨ (v.val % 2 = 0 ∧ u = v + 1)) ↔
                ((v.val % 2 = 0 ∧ u = v + 1) ∨ (u.val % 2 = 0 ∧ v = u + 1)) := Or.comm
    have h_c1 : ((u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3)) ↔ ((v = 0 ∧ u = 3) ∨ (u = 0 ∧ v = 3)) := Or.comm
    have h_c2 : ((u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2)) ↔ ((v = 1 ∧ u = 2) ∨ (u = 1 ∧ v = 2)) := Or.comm
    have h_p1 : ((u.val % 2 = 0 ∧ v = u + 2 ∧ u ≠ 0 ∧ v ≠ 0) ∨
                 (v.val % 2 = 0 ∧ u = v + 2 ∧ v ≠ 0 ∧ u ≠ 0)) ↔
                ((v.val % 2 = 0 ∧ u = v + 2 ∧ v ≠ 0 ∧ u ≠ 0) ∨
                 (u.val % 2 = 0 ∧ v = u + 2 ∧ u ≠ 0 ∧ v ≠ 0)) := Or.comm
    have h_p2 : ((u.val % 2 = 1 ∧ v = u + 2 ∧ u ≠ 1 ∧ v ≠ 1) ∨
                 (v.val % 2 = 1 ∧ u = v + 2 ∧ v ≠ 1 ∧ u ≠ 1)) ↔
                ((v.val % 2 = 1 ∧ u = v + 2 ∧ v ≠ 1 ∧ u ≠ 1) ∨
                 (u.val % 2 = 1 ∧ v = u + 2 ∧ u ≠ 1 ∧ v ≠ 1)) := Or.comm
    simp only [hc, h_br, h_c1, h_c2, h_p1, h_p2]

/-!
================================================================================
4. VERIFICATION AND EXISTENCE THEOREMS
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
  MasterCancellation (build4k2Graph R k) cycleInvolution (build4k2_isParityLocked k)

/-- Final Theorem: The 4k graph is monochromatic.
    Requires k ≠ 0 so that ZMod (4*k) is finite. -/
theorem build4k_isMonochromatic {R : Type*} [CommRing R] (k : ℕ) [NeZero k] :
    IsMonochromaticGraph (build4kGraph R k) :=
  MasterCancellation (build4kGraph R k) cycleInvolution (build4k_isParityLocked k)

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
1. GRAPH ISOMORPHISM UTILITIES
================================================================================
To state the theorem over an arbitrary finite type V and C, we must transfer
the properties from our specific ZMod graph builders.
-/

/-- Helper to transfer a graph across bijections for V and C. -/
def mapGraph {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C') : VCGraph V C R where
  w := fun u v c d => G.w (equivV u) (equivV v) (equivC c) (equivC d)
  symm := fun u v c d => G.symm (equivV u) (equivV v) (equivC c) (equivC d)

lemma mapGraph_isMonochromatic {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C')
    (hG : IsMonochromaticGraph G) : IsMonochromaticGraph (mapGraph R G equivV equivC) := by
  sorry

lemma mapGraph_has_multiedge {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C')
    (hG : ∃ u v, IsMultiedge G u v) : ∃ u v, IsMultiedge (mapGraph R G equivV equivC) u v := by
  sorry

lemma mapGraph_has_multicolor {V' C' : Type*} [DecidableEq V'] [Fintype V'] [DecidableEq C'] [Fintype C']
    (G : VCGraph V' C' R) (equivV : V ≃ V') (equivC : C ≃ C')
    (hG : ∃ u v, IsMulticolorEdge G u v) : ∃ u v, IsMulticolorEdge (mapGraph R G equivV equivC) u v := by
  sorry

/-!
================================================================================
2. THE CAPSTONE EXISTENCE THEOREM
================================================================================
-/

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
