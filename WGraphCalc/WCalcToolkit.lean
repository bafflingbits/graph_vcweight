import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Cases
import WGraphCalc.Basic
import WGraphCalc.PerfectMatching

/-!
# W Calculation Toolkit

Computational evaluation bridge: `W_list_eval`, list↔finset isomorphism,
coloring array bridge, and the generic evaluator API.
-/

open Sym2 Finset
open scoped BigOperators
open PerfectMatchingSum

-- ============================================================================
-- THE COMPUTATIONAL LIST BRIDGE (FUEL PATTERN)
-- ============================================================================

/--
A pure-data recursive evaluator using the "Fuel" pattern and Structural Anchor.
-/
def W_list_eval {V : Type*} [DecidableEq V] {C R : Type*} [CommRing R]
    (fuel : ℕ) (G : VCGraph V C R) (x : V → C) (U : List V) : R :=
  match fuel, U with
  | _, [] => 1      -- Base case 1: List is empty (Perfect matching achieved!)
  | 0, _ => 0       -- FIX: Out of fuel but vertices remain. Invalid path, return 0!
  | fuel' + 1, hd :: tl =>
    if (hd :: tl).length % 2 ≠ 0 then
      0
    else
      (tl.map (fun u =>
        G.w hd u (x hd) (x u) * W_list_eval fuel' G x (tl.erase u)
      )).sum

-- ============================================================================
-- THE FINAL BOSS: LIST vs FINSET ISOMORPHISM
-- ============================================================================

-- ----------------------------------------------------------------------------
-- PART A: ISOLATED MATHLIB TRANSLATIONS (The Topological Gap)
-- ----------------------------------------------------------------------------

lemma sum_list_eq_sum_finset {α R : Type*} [DecidableEq α] [CommRing R]
    (l : List α) (h_nodup : l.Nodup) (f : α → R) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x :=
  (List.sum_toFinset f h_nodup).symm

lemma list_erase_toFinset {α : Type*} [DecidableEq α] (l : List α) (a : α) (hl : l.Nodup) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_erase]
  constructor
  · intro hmem
    exact ⟨fun heq => by subst heq; exact hl.not_mem_erase hmem, List.mem_of_mem_erase hmem⟩
  · rintro ⟨hne, hmem⟩
    exact (List.mem_erase_of_ne hne).mpr hmem

-- ----------------------------------------------------------------------------
-- PART B: THE STRUCTURAL QUOTIENT BRIDGE
-- ----------------------------------------------------------------------------

/-- Extra fuel doesn't change W_list_eval when fuel ≥ list length -/
lemma W_list_eval_fuel_ge {V : Type*} [DecidableEq V] {C R : Type*} [CommRing R]
    (G : VCGraph V C R) (x : V → C) (U : List V) (fuel1 fuel2 : ℕ)
    (h1 : U.length ≤ fuel1) (h2 : U.length ≤ fuel2) :
    W_list_eval fuel1 G x U = W_list_eval fuel2 G x U := by
  induction' h : U.length using Nat.strong_induction_on with k ih generalizing fuel1 fuel2 U
  rcases fuel1 with (_ | fuel1) <;> rcases fuel2 with (_ | fuel2) <;> simp_all +decide
  · rfl
  · rfl
  · rcases U with (_ | ⟨u, _ | ⟨v, U⟩⟩) <;> simp_all +decide [W_list_eval]
    grind +qlia

/-- For Nodup lists, toFinset.card = length -/
lemma nodup_toFinset_card_eq_length {V : Type*} [DecidableEq V]
    (l : List V) (h : l.Nodup) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup h

/-- For Nodup (hd :: tl), (hd :: tl).toFinset.erase hd = tl.toFinset -/
lemma cons_toFinset_erase_head {V : Type*} [DecidableEq V]
    (hd : V) (tl : List V) (h : (hd :: tl).Nodup) :
    (hd :: tl).toFinset.erase hd = tl.toFinset := by
  ext x; simp [Finset.mem_erase]; grind

/-- s(hd, u) ∉ M' when M' is a matching on S and hd ∉ S -/
lemma pair_not_in_matching_of_not_in_vertex_set {V : Type*} [DecidableEq V] [Fintype V]
    {M' : Finset (Sym2 V)} {S : Finset V} {hd u : V}
    (hM' : IsPerfectMatchingOn S M') (hhd : hd ∉ S) :
    s(hd, u) ∉ M' :=
  fun h => hhd <| hM'.2.1 _ h _ <| Sym2.mem_iff.mpr <| by simp +decide

/--
This structurally implements the recursion, proving that your `W_list_eval` loop
is mathematically identical to your `sum_perfectMatchings_eq` decomposition!

Uses strong induction on list length to handle the recursive call on `tl.erase u`.
-/
lemma W_list_toFinset_eq {V : Type*} [DecidableEq V] [Fintype V] [LinearOrder V]
    {C R : Type*} [CommRing R]
    (G : VCGraph V C R) (x : V → C) (U : List V) (h_nodup : U.Nodup) :
    W G U.toFinset x = W_list_eval U.length G x U := by
  -- Use strong induction on U.length
  suffices strong_ih : ∀ (n : ℕ) (U : List V), U.length = n → U.Nodup →
      W G U.toFinset x = W_list_eval U.length G x U from
    strong_ih U.length U rfl h_nodup
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro U hlen hnodup
  cases U with
  | nil =>
    -- Base case: Empty list evaluates to 1 on both sides
    simp [W_list_eval]
    exact W_empty_eq_one G x
  | cons hd tl =>
    -- Extract the Nodup properties for the tail
    have h_tl_nodup : tl.Nodup := (List.nodup_cons.mp hnodup).2
    have h_hd_not_in_tl : hd ∉ tl := (List.nodup_cons.mp hnodup).1

    -- Force Lean to evaluate the match expression
    change W G (hd :: tl).toFinset x =
      if (hd :: tl).length % 2 ≠ 0 then 0
      else (tl.map (fun u => G.w hd u (x hd) (x u) * W_list_eval tl.length G x (tl.erase u))).sum

    by_cases h_odd : (hd :: tl).length % 2 ≠ 0
    · -- CASE 1: Odd Length. The `if` evaluates to 0!
      rw [if_pos h_odd]
      have h_card : (hd :: tl).toFinset.card % 2 ≠ 0 := by
        rwa [nodup_toFinset_card_eq_length _ hnodup]
      unfold W
      exact pm_odd_eq_zero (R := R) _ h_card _

    · -- CASE 2: Even Length. The `if` falls through to the sum.
      rw [if_neg h_odd]
      unfold W

      have h_hd_mem : hd ∈ (hd :: tl).toFinset := by simp
      rw [PerfectMatchingSum.sum_perfectMatchings_eq (hd :: tl).toFinset hd h_hd_mem]

      have h_erase_hd : (hd :: tl).toFinset.erase hd = tl.toFinset :=
        cons_toFinset_erase_head hd tl hnodup

      rw [h_erase_hd]
      rw [sum_list_eq_sum_finset tl h_tl_nodup]

      apply Finset.sum_congr rfl
      intro u hu

      -- Step C: Extract the anchor edge weight from the product
      have h_prod : ∀ M' ∈ PM (tl.toFinset.erase u),
          ∏ e ∈ insert s(hd, u) M', evalEdge G x e =
          G.w hd u (x hd) (x u) * ∏ e ∈ M', evalEdge G x e := by
        intro M' hM'
        have hM'_isPM := (mem_PM.mp hM')
        have h_hd_not_in_S : hd ∉ tl.toFinset.erase u := by
          simp [Finset.mem_erase, List.mem_toFinset]; exact fun _ => h_hd_not_in_tl
        have h_not_mem : s(hd, u) ∉ M' :=
          pair_not_in_matching_of_not_in_vertex_set hM'_isPM h_hd_not_in_S
        rw [Finset.prod_insert h_not_mem]
        simp [evalEdge]

      have h_inner_sum : (∑ M' ∈ PM (tl.toFinset.erase u), ∏ e ∈ insert s(hd, u) M', evalEdge G x e) =
          ∑ M' ∈ PM (tl.toFinset.erase u), (G.w hd u (x hd) (x u) * ∏ e ∈ M', evalEdge G x e) := by
        apply Finset.sum_congr rfl
        exact h_prod
      rw [h_inner_sum]

      rw [← Finset.mul_sum]

      have h_W_def : (∑ M' ∈ PM (tl.toFinset.erase u), ∏ e ∈ M', evalEdge G x e) =
          W G (tl.toFinset.erase u) x := rfl
      rw [h_W_def]

      rw [← list_erase_toFinset tl u h_tl_nodup]

      -- Step G: Apply strong induction hypothesis to tl.erase u
      have h_erase_nodup : (tl.erase u).Nodup := h_tl_nodup.erase u
      have h_erase_len_lt : (tl.erase u).length < n := by
        rw [← hlen]; exact Nat.lt_succ_of_le List.length_erase_le
      -- IH gives: W G (tl.erase u).toFinset x = W_list_eval (tl.erase u).length G x (tl.erase u)
      have h_ih_erase := ih (tl.erase u).length h_erase_len_lt (tl.erase u) rfl h_erase_nodup
      -- We need: W G (tl.erase u).toFinset x = W_list_eval tl.length G x (tl.erase u)
      -- Use fuel invariance to bridge the gap
      congr 1
      rw [h_ih_erase]
      exact W_list_eval_fuel_ge G x (tl.erase u) (tl.erase u).length tl.length
        (le_refl _) (List.length_erase_le)

/-- CALCULATION EQUIVALENCE
The generalized abstract-to-computable bridge for ANY graph of size `n`.
-/
lemma W_Fin_eq_list_eval {n : ℕ} {C R : Type*} [CommRing R] [DecidableEq C]
    (G : VCGraph (Fin n) C R) (x : Fin n → C) :
    W G Finset.univ x = W_list_eval n G x (List.finRange n) := by
  have h_len : (List.finRange n).length = n := List.length_finRange
  have h_univ : (List.finRange n).toFinset = Finset.univ := List.toFinset_finRange n
  have h_nodup : (List.finRange n).Nodup := List.nodup_finRange n
  rw [← h_univ]
  have h_eq := W_list_toFinset_eq G x (List.finRange n) h_nodup
  rw [h_len] at h_eq
  exact h_eq

/--
A convenient, user-friendly wrapper for evaluating graphs.
-/
def W_eval {n : ℕ} {C R : Type*} [CommRing R]
    (G : VCGraph (Fin n) C R) (x : Fin n → C) : R :=
  W_list_eval n G x (List.finRange n)

-- ============================================================================
-- THE COLORING ARRAY BRIDGE
-- ============================================================================

/--
Recursively generates all possible lists of length `n` using the provided `colors`.
-/
def generateColorings {C : Type*} : ℕ → List C → List (List C)
  | 0, _ => [[]]
  | n + 1, colors => do
    let c ← colors
    let list ← generateColorings n colors
    pure (c :: list)

/--
Converts a raw List of colors into a function `Fin n → C`.
-/
def listToColoring {n : ℕ} {C : Type*} [Inhabited C] (colorList : List C) : Fin n → C :=
  fun v => colorList.getD v.val default

/--
This lemma is the bedrock of our bridge. It proves exactly what our recursive
generator produces.
-/
lemma mem_generateColorings {C : Type*} (n : ℕ) (colors : List C) (l : List C) :
    l ∈ generateColorings n colors ↔ l.length = n ∧ ∀ c ∈ l, c ∈ colors := by
  induction n generalizing l with
  | zero =>
    simp [generateColorings]
    rintro rfl
    simp
  | succ n ih =>
    simp [generateColorings, List.mem_flatMap]
    constructor
    · -- Forward direction
      rintro ⟨c, hc, list, hlist, rfl⟩
      rw [ih] at hlist
      simp [hlist.1, hc]
      exact hlist.2
    · -- Reverse direction
      cases l with
      | nil => simp
      | cons hd tl =>
        simp only [List.length_cons, Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
        rintro ⟨hlen, hhd, htl⟩
        exact ⟨hd, hhd, tl, (ih tl).mpr ⟨hlen, htl⟩, rfl⟩

/--
Proves that our generator misses nothing.
-/
lemma generateColorings_surjective {n : ℕ} {C : Type*} [DecidableEq C] [Inhabited C]
    (colors : List C) (h_colors : ∀ c : C, c ∈ colors) (x : Fin n → C) :
    ∃ l ∈ generateColorings n colors, x = listToColoring l := by
  let targetList := List.ofFn x
  use targetList
  constructor
  · rw [mem_generateColorings n colors targetList]
    constructor
    · exact List.length_ofFn
    · intro c hc
      rw [List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      exact h_colors (x i)
  · ext v
    unfold listToColoring
    have h_bound : v.val < (List.ofFn x).length := by simp
    rw [List.getD_eq_getElem _ _ h_bound]
    simp

/--
Proves that a mathematical `∀ x` over a function space
is exactly equal to running a fast boolean `.all` loop over our generated data lists.
-/
lemma forall_coloring_eq_list_all {n : ℕ} {C : Type*} [DecidableEq C] [Inhabited C]
    (colors : List C) (h_colors : ∀ c : C, c ∈ colors) 
    (P : (Fin n → C) → Prop) [DecidablePred P] :
    (∀ x : Fin n → C, P x) ↔
    (generateColorings n colors).all (fun cList => decide (P (listToColoring cList))) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h_forall cList _
    exact decide_eq_true (h_forall (listToColoring cList))
  · intro h_all x
    obtain ⟨l, hl_mem, rfl⟩ := generateColorings_surjective colors h_colors x
    have h_pass := h_all l hl_mem
    exact of_decide_eq_true h_pass

-- ============================================================================
-- THE PURE DATA PROPERTY BRIDGE
-- ============================================================================

/-- A lightning-fast, purely computational check for monochromatic arrays. -/
def isMonochromeList {C : Type*} [DecidableEq C] (l : List C) : Bool :=
  match l with
  | [] => true
  | hd :: tl => tl.all (fun c => c == hd)

/-- The target output directly on the array. -/
def expectedWeight (R : Type*) [CommRing R] {C : Type*} [DecidableEq C] (l : List C) : R :=
  if isMonochromeList l then 1 else 0

/--
Proves that our abstract mathematical `Monochrome` definition perfectly
matches the fast boolean list check.
-/
lemma monochrome_eq_list_check {n : ℕ} {C : Type*} [DecidableEq C] [Inhabited C]
    (l : List C) (hlen : l.length = n) :
    Monochrome (listToColoring (n := n) l) ↔ isMonochromeList l = true := by
  unfold Monochrome
  cases l with
  | nil =>
    simp [isMonochromeList]
    have hn : n = 0 := by exact hlen.symm
    subst hn
    use default
    intro v
    exact Fin.elim0 v
  | cons hd tl =>
    simp only [isMonochromeList, List.all_eq_true, beq_iff_eq]
    constructor
    · -- Forward direction: Math -> Data
      rintro ⟨c, hc⟩
      have h_n_pos : 0 < n := by rw [← hlen]; exact Nat.zero_lt_succ _
      have h_zero := hc ⟨0, h_n_pos⟩
      unfold listToColoring at h_zero
      have h_hd : hd = c := h_zero
      subst h_hd
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have h_idx : i + 1 < n := by
        rw [← hlen]
        exact Nat.succ_lt_succ hi
      have h_val := hc ⟨i + 1, h_idx⟩
      unfold listToColoring at h_val
      have h_getD : (hd :: tl).getD (i + 1) default = tl.getD i default := rfl
      rw [h_getD] at h_val
      rw [List.getD_eq_getElem _ _ hi] at h_val
      exact h_val
    · -- Reverse direction: Data -> Math
      intro h_all
      use hd
      intro v
      unfold listToColoring
      cases hv : v.val with
      | zero => rfl
      | succ i =>
        have h_i_bound : i < tl.length := by
          have h_v_bound := v.isLt
          rw [hv, ← hlen] at h_v_bound
          exact Nat.lt_of_succ_lt_succ h_v_bound
        have h_getD : (hd :: tl).getD (i + 1) default = tl.getD i default := rfl
        rw [h_getD]
        rw [List.getD_eq_getElem _ _ h_i_bound]
        apply h_all
        exact List.getElem_mem h_i_bound

/--
Proves that the abstract dual-condition is mathematically exactly equal to
asserting that EVERY generated array produces its expected weight.
-/
lemma isMonochromaticGraph_eq_list_all {n : ℕ} {C R : Type*}
    [CommRing R] [DecidableEq R] [DecidableEq C] [Inhabited C]
    (G : VCGraph (Fin n) C R) (colors : List C) (h_colors : ∀ c, c ∈ colors) :
    IsMonochromaticGraph G ↔
    (generateColorings n colors).all (fun l =>
      decide (W_list_eval n G (listToColoring l) (List.finRange n) = expectedWeight R l)
    ) = true := by
  unfold IsMonochromaticGraph Multicolor
  rw [List.all_eq_true]
  constructor
  · rintro ⟨h_mono, h_multi⟩ l hl_mem
    have hlen : l.length = n := ((mem_generateColorings n colors l).mp hl_mem).1
    have h_W := W_Fin_eq_list_eval G (listToColoring l)
    apply decide_eq_true
    unfold expectedWeight
    cases h_mono_list : isMonochromeList l
    · simp
      rw [← h_W]
      apply h_multi
      intro h_contra
      have h_true := (monochrome_eq_list_check l hlen).mp h_contra
      rw [h_mono_list] at h_true
      contradiction
    · simp
      rw [← h_W]
      apply h_mono
      exact (monochrome_eq_list_check l hlen).mpr h_mono_list
  · intro h_all
    constructor
    · intro x hx_mono
      obtain ⟨l, hl_mem, rfl⟩ := generateColorings_surjective colors h_colors x
      have hlen : l.length = n := ((mem_generateColorings n colors l).mp hl_mem).1
      have h_W := W_Fin_eq_list_eval G (listToColoring l)
      have h_pass := of_decide_eq_true (h_all l hl_mem)
      unfold expectedWeight at h_pass
      have h_mono_list : isMonochromeList l = true := (monochrome_eq_list_check l hlen).mp hx_mono
      simp [h_mono_list] at h_pass
      rw [h_W]
      exact h_pass
    · intro x hx_multi
      obtain ⟨l, hl_mem, rfl⟩ := generateColorings_surjective colors h_colors x
      have hlen : l.length = n := ((mem_generateColorings n colors l).mp hl_mem).1
      have h_W := W_Fin_eq_list_eval G (listToColoring l)
      have h_pass := of_decide_eq_true (h_all l hl_mem)
      unfold expectedWeight at h_pass
      have h_mono_list : isMonochromeList l = false := by
        cases h : isMonochromeList l
        · rfl
        · have h_contra := (monochrome_eq_list_check l hlen).mpr h
          contradiction
      simp [h_mono_list] at h_pass
      rw [h_W]
      exact h_pass

-- ============================================================================
-- THE COMBINATORIAL FIREWALL
-- ============================================================================

/--
Generates all perfect matchings of a list of vertices as raw pairs.
-/
def generatePMs {V : Type*} [DecidableEq V] [LinearOrder V] (fuel : ℕ) (U : List V) : List (List (V × V)) :=
  match fuel, U with
  | _, [] => [[]]
  | 0, _ => []
  | fuel' + 1, hd :: tl =>
    if (hd :: tl).length % 2 ≠ 0 then []
    else
      tl.flatMap (fun u =>
        (generatePMs fuel' (tl.erase u)).map (fun M =>
          (hd, u) :: M
        )
      )

/--
Takes a static list of perfect matchings and evaluates the ring arithmetic.
-/
def evalTrace {n : ℕ} {C R : Type*} [CommRing R]
    (G : VCGraph (Fin n) C R) (x : Fin n → C) (pms : List (List (Fin n × Fin n))) : R :=
  (pms.map (fun M =>
    (M.map (fun edge => G.w edge.1 edge.2 (x edge.1) (x edge.2))).prod
  )).sum

lemma sum_map_flatMap {α β R : Type*} [AddCommMonoid R]
    (l : List α) (f : α → List β) (g : β → R) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    calc (((hd :: tl).flatMap f).map g).sum
      _ = ((f hd ++ tl.flatMap f).map g).sum := rfl
      _ = ((f hd).map g ++ (tl.flatMap f).map g).sum := by rw [List.map_append]
      _ = ((f hd).map g).sum + ((tl.flatMap f).map g).sum := by rw [List.sum_append]
      _ = ((f hd).map g).sum + (tl.map (fun a => ((f a).map g).sum)).sum := by rw [ih]
      _ = ((hd :: tl).map (fun a => ((f a).map g).sum)).sum := by rw [List.map_cons, List.sum_cons]

lemma sum_map_mul_left {α R : Type*} [CommRing R] (l : List α) (f : α → R) (c : R) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    calc ((hd :: tl).map (fun a => c * f a)).sum
      _ = c * f hd + (tl.map (fun a => c * f a)).sum := by rw [List.map_cons, List.sum_cons]
      _ = c * f hd + c * (tl.map f).sum := by rw [ih]
      _ = c * (f hd + (tl.map f).sum) := by rw [← mul_add]
      _ = c * ((hd :: tl).map f).sum := by rw [List.map_cons, List.sum_cons]

/-- THE FIREWALL BRIDGE: Proves the fused evaluator equals the trace evaluator. -/
lemma W_list_eval_eq_evalTrace {n : ℕ} {C R : Type*} [CommRing R] [DecidableEq C]
    (fuel : ℕ) (G : VCGraph (Fin n) C R) (x : Fin n → C) (U : List (Fin n)) :
    W_list_eval fuel G x U = evalTrace G x (generatePMs fuel U) := by
  induction fuel generalizing U with
  | zero =>
    cases U <;> simp [W_list_eval, generatePMs, evalTrace]
  | succ fuel' ih =>
    cases U with
    | nil => simp [W_list_eval, generatePMs, evalTrace]
    | cons hd tl =>
      unfold W_list_eval generatePMs
      split
      · simp [evalTrace]
      · unfold evalTrace
        rw [sum_map_flatMap]
        apply congr_arg List.sum
        apply congr_arg (fun F => List.map F tl)
        ext u
        simp [List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
        rw [sum_map_mul_left]
        have h_inner := ih (tl.erase u)
        unfold evalTrace at h_inner
        rw [← h_inner]

-- ============================================================================
-- THE GENERIC EVALUATOR API
-- ============================================================================

/--
A pure-data computational evaluator.
-/
def IsMonochromaticGraph_eval {n : ℕ} {C R : Type*}
    [CommRing R] [DecidableEq R] [DecidableEq C] [Inhabited C]
    (G : VCGraph (Fin n) C R) (colors : List C) : Bool :=
  (generateColorings n colors).all (fun l =>
    decide (evalTrace G (listToColoring l) (generatePMs n (List.finRange n)) = expectedWeight R l)
  )

/--
Proves that running our pure-data evaluator is mathematically identical
to the abstract definition of IsMonochromaticGraph.
-/
lemma isMonochromaticGraph_eq_eval {n : ℕ} {C R : Type*}
    [CommRing R] [DecidableEq R] [DecidableEq C] [Inhabited C]
    (G : VCGraph (Fin n) C R) (colors : List C) (h_colors : ∀ c, c ∈ colors) :
    IsMonochromaticGraph G ↔ IsMonochromaticGraph_eval G colors = true := by
  unfold IsMonochromaticGraph_eval
  rw [isMonochromaticGraph_eq_list_all G colors h_colors]
  simp_rw [W_list_eval_eq_evalTrace]
