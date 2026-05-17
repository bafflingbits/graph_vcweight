import WGraphCalc.WCalcToolkit
import WGraphCalc.GraphBuilder

/-!
# Example Explicit Graphs and Existence Proof

Demonstrates the graph builder and proves the existence of a 4-vertex,
3-color monochromatic graph over ℚ.
-/

open PerfectMatchingSum

-- A 4-vertex graph with some rational weights
def myEdges : List (EdgeData 4 2 ℚ) :=
  [
    (0, 1, 0, 0, 2),   -- Edge on (0,1) both colored 0, weight 2
    (2, 3, 1, 1, 3),   -- Edge on (2,3) both colored 1, weight 3
    (0, 2, 0, 1, 5),   -- Edge on (0,2) colored 0 and 1, weight 5
    (1, 3, 0, 1, 7)    -- Edge on (1,3) colored 0 and 1, weight 7
  ]

-- Lean infers R = ℚ from the list. The symmetry proof is handled invisibly.
def myGraph := buildGraph myEdges

/-
-- ==== explicit calculation tests

-- Let's test the basic weight lookups:
#eval myGraph.w 0 1 0 0  -- Returns 2
#eval myGraph.w 1 0 0 0  -- Returns 2 (Symmetry works!)
#eval myGraph.w 0 1 1 1  -- Returns 0 (Not in list)

-- Define a coloring where vertices 0,1 are color 0, and 2,3 are color 1
def myColoring : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1

/-
Let's compute the edge-subgraph expansion over the full graph (Finset.univ).
Math check for myColoring:
Matching 1: (0,1) & (2,3) -> weight = 2 * 3 = 6
Matching 2: (0,2) & (1,3) -> weight = 5 * 7 = 35
Matching 3: (0,3) & (1,2) -> weights are 0 -> 0
Total Sum should be 41.
-/
#eval W_eval myGraph myColoring  -- Returns 41

-/


/-- Define the data for an explicit 4-vertex, 3-color graph construction. -/
def monoEdges : List (EdgeData 4 3 ℚ) :=
  [
    (0, 1, 0, 0, 1),
    (2, 3, 0, 0, 1),
    (0, 2, 1, 1, -2),
    -- We explicitly cast to ℚ to help the parser recognize the fraction
    (1, 3, 1, 1, (-1/2 : ℚ)),
    (0, 3, 2, 2, 1),
    (1, 2, 2, 2, 1)
  ]

/-- Instantiate the graph using our robust builder. -/
def monoGraph : VCGraph (Fin 4) (Fin 3) ℚ := buildGraph monoEdges

-- ============================================================================
-- THE EXISTENTIAL PROOF (Rational Arithmetic Unlocked)
-- ============================================================================

lemma finRange_complete {m : ℕ} (c : Fin m) : c ∈ List.finRange m := by
  exact List.mem_finRange c

theorem exists_monochromatic_graph_V4_C3 :
    ∃ G : VCGraph (Fin 4) (Fin 3) ℚ, IsMonochromaticGraph G := by
  use monoGraph

  -- 1. Deploy the Ultimate Execution Bridge to swap to Arrays
  simp_rw [isMonochromaticGraph_eq_list_all monoGraph (List.finRange 3) finRange_complete]

  -- 2. Swap the fused evaluator for our new Firewall Evaluator
  simp_rw [W_list_eval_eq_evalTrace]

  -- 3. THE TACTICAL HANDOFF:

  -- Stage A: Evaluate opaque function calls into static ground-truth arrays
  have h_v : List.finRange 4 = [0, 1, 2, 3] := rfl
  have h_c : List.finRange 3 = [0, 1, 2] := rfl
  rw [h_v, h_c]

  -- Stage B: Total State Space Unrolling
  simp [generatePMs, generateColorings, expectedWeight, isMonochromeList,
        List.all, evalTrace, listToColoring, monoGraph, monoEdges, buildGraph,
        lookupWeight, isMatch]

  -- Stage C: The Algebraic Execution
  norm_num
