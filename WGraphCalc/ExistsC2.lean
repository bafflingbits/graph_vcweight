
import Mathlib
import WGraphCalc.Basic
import WGraphCalc.SimpleCycles

/-!
# Monochromatic Graph Existence (|C| = 2, Even |V|)

This file formalizes the existence of a monochromatic graph for 2 colors
and any even number of vertices. It achieves this by bypassing the extraction
of geometric matchings, and instead defining a graph's weight function strictly
over a Fintype bijection to `ZMod (2 * m)`.

## Proof Strategy

1. **The Topological Weight Function:** Define `zmodCycleWeight` on `ZMod (2 * m)`.
   Edges strictly link $2k$ to $2k+1$ for Color 0, and $2k+1$ to $2k+2$ for Color 1.
   All other geometric or color configurations evaluate to 0.

2. **The Annihilation Lemma:** Establish that any perfect matching containing a
   single 0-weight edge evaluates to a product amplitude of 0.

3. **Topological Constraints (The Two Matchings):** Prove that to avoid a 0-weight
   edge, a perfect matching mathematically *must* resolve to either the pure
   `EvenMatching` or the pure `OddMatching`.

4. **Evaluating the Perfect Matching Amplitude (`W`):**
   * **Monochrome 0:** Prove that under the all-0 state, only `EvenMatching`
     survives with non-zero weights, yielding an amplitude of 1.
   * **Monochrome 1 (The Symmetry Trick):** Prove that evaluating Color 1 on the
     graph is algebraically identical to rotating the graph by +1 position and
     evaluating Color 0. By deferring to the Monochrome 0 proof with this shifted
     equivalence, we trivially yield an amplitude of 1 without re-evaluating `OddMatching`.
   * **Multicolor States:** Prove that any state with mixed colors forces *both* available perfect matchings to traverse at least one 0-weight edge, unconditionally
     collapsing the total amplitude to 0.

5. **Encapsulation:** Map the `ZMod (2*m)` graph back to an arbitrary vertex set `V`
   and an arbitrary 2-element color set `C` via bijections to finalize the existence theorem.
-/

open Sym2 Finset
open scoped BigOperators
open PerfectMatchingSum

variable {V R : Type*} [CommRing R] [DecidableEq V] [Fintype V]

/-!
================================================================================
1. THE TOPOLOGICAL WEIGHT FUNCTION
================================================================================
-/

/-- The core weight function mapping vertices to a ZMod ring via the bijection.
Edges are strictly 1-step apart.
Color 0 links Even to Odd. Color 1 links Odd to Even. All else is 0. -/
def zmodCycleWeight {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m))
    (u v : V) (c d : ZMod 2) : R :=
  if c = 0 ∧ d = 0 ∧
     (((equiv v = equiv u + 1) ∧ (equiv u).val % 2 = 0) ∨
      ((equiv u = equiv v + 1) ∧ (equiv v).val % 2 = 0)) then (1 : R)
  else if c = 1 ∧ d = 1 ∧
     (((equiv v = equiv u + 1) ∧ (equiv u).val % 2 = 1) ∨
      ((equiv u = equiv v + 1) ∧ (equiv v).val % 2 = 1)) then (1 : R)
  else (0 : R)

/-
The weight function trivially respects undirected symmetry.
-/
omit [DecidableEq V] [Fintype V] in
lemma zmodCycleWeight_symm {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m))
    (u v : V) (c d : ZMod 2) :
    (zmodCycleWeight equiv u v c d : R) = zmodCycleWeight equiv v u d c := by
  grind +locals

/-- The native ZMod VCGraph. -/
def ZModCycleGraph {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) : VCGraph V (ZMod 2) R where
  w := zmodCycleWeight equiv
  symm := zmodCycleWeight_symm equiv


/-!
================================================================================
2. THE ANNIHILATION LEMMA
================================================================================
-/

/-
If a perfect matching contains a single 0-weight edge, its product amplitude is 0.
-/
omit [DecidableEq V] [Fintype V] in
lemma prod_zero_of_zero_weight_edge {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m))
    (x : V → ZMod 2) (M : Finset (Sym2 V))
    (e : Sym2 V) (he : e ∈ M)
    (h_zero : evalEdge (ZModCycleGraph (R := R) equiv) x e = 0) :
    ∏ e' ∈ M, evalEdge (ZModCycleGraph (R := R) equiv) x e' = 0 := by
  exact Finset.prod_eq_zero he h_zero

/-!
================================================================================
3. TOPOLOGICAL CONSTRAINTS (THE TWO MATCHINGS)
================================================================================
-/

/-- The specific matching coupling Even indices to (Even + 1). -/
def EvenMatching {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) : Finset (Sym2 V) :=
  (Finset.univ : Finset (Fin m)).image fun (k : Fin m) =>
    s(equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)),
      equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)))

/-- The specific matching coupling Odd indices to (Odd + 1). -/
def OddMatching {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) : Finset (Sym2 V) :=
  (Finset.univ : Finset (Fin m)).image fun (k : Fin m) =>
    s(equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)),
      equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m)))

/-! ### Helper lemmas for `isPerfectMatching_EvenMatching` -/

/-
Every vertex belongs to some pair in EvenMatching (via its ZMod index).
-/
omit [DecidableEq V] [Fintype V] in
private lemma evenMatching_covers {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) (v : V) :
    ∃ k : Fin m, v = equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)) ∨
                  v = equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)) := by
  have h_zmod : ∀ (z : ZMod (2 * m)), ∃ k : Fin m, z = 2 * k ∨ z = 2 * k + 1 := by
    intro z
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k < 2 * m ∧ z = (k : ZMod (2 * m)) := by
      exact ⟨ z.val, z.val_lt, by simp +decide ⟩;
    rcases Nat.even_or_odd' k with ⟨ k, rfl | rfl ⟩ <;> simp_all +decide;
    · exact ⟨ ⟨ k, hk.1 ⟩, Or.inl rfl ⟩;
    · exact ⟨ ⟨ k, by linarith ⟩, Or.inr rfl ⟩;
  rcases h_zmod ( equiv v ) with ⟨ k, hk | hk ⟩ <;> [ refine' ⟨ k, Or.inl _ ⟩ ; refine' ⟨ k, Or.inr _ ⟩ ] <;> simp_all +decide;
  · rw [ ← hk, Equiv.symm_apply_apply ];
  · rw [ ← hk, Equiv.symm_apply_apply ]

/-
If v belongs to the a-th edge of EvenMatching and also to the k-th edge, then a = k.
-/
omit [DecidableEq V] [Fintype V] in
private lemma evenMatching_index_eq {m : ℕ} [NeZero (2 * m)]

    (equiv : V ≃ ZMod (2 * m)) (v : V) (k a : Fin m)
    (hk : v = equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)) ∨
          v = equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)))
    (ha : v ∈ s(equiv.symm ((2 * (a : ℕ) : ℕ) : ZMod (2 * m)),
                equiv.symm ((2 * (a : ℕ) + 1 : ℕ) : ZMod (2 * m)))) :
    a = k := by
  rcases hk with ( rfl | rfl ) <;> simp_all +decide [ Fin.ext_iff ];
  · rcases ha with ( ha | ha ) <;> norm_cast at ha;
    · rw [ ZMod.natCast_eq_natCast_iff ] at ha;
      rw [ Nat.ModEq ] at ha;
      rw [ Nat.mod_eq_of_lt, Nat.mod_eq_of_lt ] at ha <;> linarith [ Fin.is_lt k, Fin.is_lt a ];
    · rw [ ZMod.natCast_eq_natCast_iff ] at ha;
      have := congr_arg ( · % 2 ) ha; norm_num [ Nat.add_mod, Nat.mul_mod ] at this;
  · norm_cast at ha;
    rcases ha with ( ha | ha ) <;> rw [ ZMod.natCast_eq_natCast_iff ] at ha <;> norm_num [ Nat.ModEq, Nat.add_mod, Nat.mul_mod ] at ha;
    · have := congr_arg ( · % 2 ) ha; norm_num [ Nat.add_mod, Nat.mul_mod ] at this;
    · simp_all +decide;
      rw [ Nat.mod_eq_of_lt, Nat.mod_eq_of_lt ] at ha <;> linarith [ Fin.is_lt k, Fin.is_lt a ]

/-
EvenMatching injectivity: no two distinct Fin m indices produce the same edge.
-/
omit [DecidableEq V] [Fintype V] in
private lemma evenMatching_injective {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m))
    (a b : Fin m)
    (h : s(equiv.symm ((2 * (a : ℕ) : ℕ) : ZMod (2 * m)),
           equiv.symm ((2 * (a : ℕ) + 1 : ℕ) : ZMod (2 * m))) =
         s(equiv.symm ((2 * (b : ℕ) : ℕ) : ZMod (2 * m)),
           equiv.symm ((2 * (b : ℕ) + 1 : ℕ) : ZMod (2 * m)))) :
    a = b := by
  -- By definition of $s$, we know that if two pairs are equal, then their components must be equal.
  have h_comp : equiv.symm (2 * (a : ℕ)) = equiv.symm (2 * (b : ℕ)) ∨ equiv.symm (2 * (a : ℕ)) = equiv.symm (2 * (b : ℕ) + 1) := by
    grind +locals;
  cases' h_comp with h_comp h_comp <;> have := equiv.symm.injective h_comp <;> simp_all +decide [ Fin.ext_iff ];
  · norm_cast at this;
    rw [ ZMod.natCast_eq_natCast_iff ] at this;
    rw [ Nat.ModEq ] at this; rw [ Nat.mod_eq_of_lt, Nat.mod_eq_of_lt ] at this <;> nlinarith [ Fin.is_lt a, Fin.is_lt b ] ;
  · norm_cast at this;
    erw [ ZMod.natCast_eq_natCast_iff ] at this ; norm_num [ Nat.ModEq, Nat.add_mod, Nat.mul_mod ] at this;
    replace this := congr_arg ( · % 2 ) this ; norm_num [ Nat.add_mod, Nat.mul_mod ] at this;

lemma isPerfectMatching_EvenMatching {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) :
    IsPerfectMatching (EvenMatching equiv) := by
  constructor;
  · intro v hv;
    obtain ⟨ k, hk ⟩ := evenMatching_covers equiv v;
    refine' ⟨ s(equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)), equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))), _, _ ⟩ <;> simp_all +decide [ EvenMatching ];
    · exact ⟨ k, Or.inl rfl ⟩;
    · intro a ha; have := evenMatching_index_eq equiv v k a; aesop;
  · simp +decide [ EvenMatching ];
    rcases m with ( _ | _ | m ) <;> simp_all +decide [ ZMod ];
    rintro ⟨ ⟩

/-! ### Helper lemmas for `isPerfectMatching_OddMatching` -/

/-
Every vertex belongs to some pair in OddMatching.
-/
omit [DecidableEq V] [Fintype V] in
private lemma oddMatching_covers {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) (v : V) :
    ∃ k : Fin m, equiv v = (2 * (k : ℕ) + 1 : ZMod (2 * m)) ∨
                  equiv v = (2 * (k : ℕ) + 2 : ZMod (2 * m)) := by
  -- Since equiv v is an element of ZMod (2 * m), it can be represented as an integer between 0 and 2m-1.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k < 2 * m ∧ equiv v = k := by
    exact ⟨ equiv v |> ZMod.val, ZMod.val_lt _, by simp +decide ⟩;
  rcases Nat.even_or_odd' k with ⟨ k, rfl | rfl ⟩ <;> simp_all +decide;
  · rcases k with ( _ | k ) <;> simp_all +decide [ Fin.exists_iff ];
    · use m - 1;
      norm_cast;
      exact ⟨ Nat.pred_lt hk.1.ne', Or.inr <| by rw [ eq_comm, ZMod.natCast_eq_zero_iff ] ; exact ⟨ 1, by linarith [ Nat.sub_add_cancel hk.1 ] ⟩ ⟩;
    · exact ⟨ k, by linarith, Or.inr <| by ring ⟩;
  · exact ⟨ ⟨ k, by linarith ⟩, Or.inl rfl ⟩

/-
If v belongs to the a-th and k-th edges of OddMatching, then a = k.
-/
omit [DecidableEq V] [Fintype V] in
private lemma oddMatching_index_eq {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (v : V) (k a : Fin m)
    (hk : equiv v = (2 * (k : ℕ) + 1 : ZMod (2 * m)) ∨ equiv v = (2 * (k : ℕ) + 2 : ZMod (2 * m)))
    (ha : v ∈ s(equiv.symm ((2 * (a : ℕ) + 1 : ℕ) : ZMod (2 * m)),
                equiv.symm ((2 * (a : ℕ) + 2 : ℕ) : ZMod (2 * m)))) :
    a = k := by
  simp_all +decide [ Sym2.mem_iff ];
  rcases ha with ( rfl | rfl ) <;> rcases hk with ( hk | hk ) <;> simp_all +decide [ Fin.ext_iff ];
  · norm_cast at hk;
    rw [ ZMod.natCast_eq_natCast_iff ] at hk;
    rw [ Nat.ModEq, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt ] at hk <;> linarith [ Fin.is_lt a, Fin.is_lt k ];
  · norm_cast at hk;
    erw [ ZMod.natCast_eq_natCast_iff ] at hk ; simp_all +decide [ Nat.ModEq ];
    have := congr_arg ( · % 2 ) hk; norm_num [ Nat.add_mod, Nat.mul_mod ] at this;
  · norm_cast at hk;
    erw [ ZMod.natCast_eq_natCast_iff ] at hk ; norm_num [ Nat.ModEq, Nat.add_mod, Nat.mul_mod ] at hk;
    have := congr_arg ( · % 2 ) hk; norm_num [ Nat.add_mod, Nat.mul_mod ] at this;
  · norm_cast at hk;
    rw [ ZMod.natCast_eq_natCast_iff ] at hk;
    rw [ Nat.ModEq, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt ] at hk <;> linarith [ Fin.is_lt a, Fin.is_lt k ]

/-
OddMatching injectivity.
-/
omit [DecidableEq V] [Fintype V] in
private lemma oddMatching_injective {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m))
    (a b : Fin m)
    (h : s(equiv.symm ((2 * (a : ℕ) + 1 : ℕ) : ZMod (2 * m)),
           equiv.symm ((2 * (a : ℕ) + 2 : ℕ) : ZMod (2 * m))) =
         s(equiv.symm ((2 * (b : ℕ) + 1 : ℕ) : ZMod (2 * m)),
           equiv.symm ((2 * (b : ℕ) + 2 : ℕ) : ZMod (2 * m)))) :
    a = b := by
  simp_all +decide [ Fin.ext_iff ];
  rcases h with h | ⟨ h₁, h₂ ⟩;
  · norm_cast at h;
    rw [ ZMod.natCast_eq_natCast_iff ] at h;
    rw [ Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left ] at h;
    rw [ Nat.mod_eq_of_lt, Nat.mod_eq_of_lt ] at h <;> linarith [ Fin.is_lt a, Fin.is_lt b ];
  · norm_cast at h₁ h₂;
    erw [ ZMod.natCast_eq_natCast_iff ] at * ; norm_num [ Nat.ModEq, Nat.add_mod, Nat.mul_mod ] at *;
    have := congr_arg ( · % 2 ) h₁; norm_num [ Nat.add_mod, Nat.mul_mod ] at this;

lemma isPerfectMatching_OddMatching {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) :
    IsPerfectMatching (OddMatching equiv) := by
  constructor;
  · intro v
    obtain ⟨k, hk⟩ := oddMatching_covers equiv v;
    refine' fun _ => ⟨ _, ⟨ _, _ ⟩, _ ⟩;
    exact s(equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)), equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m)));
    · exact Finset.mem_image.mpr ⟨ k, Finset.mem_univ _, rfl ⟩;
    · grind +revert;
    · intro e he
      obtain ⟨a, ha⟩ := Finset.mem_image.mp he.left
      have ha_eq : a = k := by
        apply oddMatching_index_eq equiv v k a hk (by
        grind)
      aesop;
  · simp +decide [ OddMatching ];
    rcases m with ( _ | _ | m ) <;> norm_cast;
    · exact False.elim ( NeZero.ne 0 rfl );
    · simp +decide [ ZMod ];
      rintro ⟨ ⟩

/-!
================================================================================
3b. THE CORE TOPOLOGICAL CONSTRAINT
================================================================================
-/

/-! ### Helper lemmas for `matching_eq_even_or_odd_of_nonzero` -/

/-
If evalEdge ≠ 0 for an edge, the edge connects adjacent vertices.
-/
omit [DecidableEq V] [Fintype V] in
private lemma nonzero_edge_is_adjacent {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (x : V → ZMod 2) (e : Sym2 V)
    (h_nonzero : evalEdge (ZModCycleGraph (R := R) equiv) x e ≠ 0) :
    ∃ k : ZMod (2 * m), e = s(equiv.symm k, equiv.symm (k + 1)) := by
  rcases e with ⟨ u, v ⟩;
  by_cases h_cases : equiv v = equiv u + 1 ∨ equiv u = equiv v + 1;
  · cases' h_cases with h h;
    · exact ⟨ equiv u, by simp +decide [ ← h ] ⟩;
    · use equiv v;
      simp +decide [ ← h, Sym2.eq_swap ];
  · contrapose! h_nonzero;
    convert zmodCycleWeight_symm equiv u v ( x u ) ( x v ) using 1 ;
    unfold zmodCycleWeight; aesop;

/-
Propagation: if {k, k+1} ∈ M and M is a perfect matching with all
adjacent edges, then {k+2, k+3} ∈ M.
-/
omit [DecidableEq V] in
private lemma matching_propagate {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m))
    (M : Finset (Sym2 V)) (hM : IsPerfectMatching M)
    (h_adj : ∀ e ∈ M, ∃ k : ZMod (2 * m), e = s(equiv.symm k, equiv.symm (k + 1)))
    (k : ZMod (2 * m))
    (hk : s(equiv.symm k, equiv.symm (k + 1)) ∈ M) :
    s(equiv.symm (k + 2), equiv.symm (k + 3)) ∈ M := by
  -- By hM, there exists a unique edge e in M containing equiv.symm (k + 2).
  obtain ⟨e, heM, hek⟩ : ∃ e ∈ M, equiv.symm (k + 2) ∈ e := by
    exact hM.1 _ ( Finset.mem_univ _ ) |> Exists.imp fun e => by tauto;
  obtain ⟨ j, rfl ⟩ := h_adj e heM;
  by_cases h_cases : j = k + 2 ∨ j + 1 = k + 2;
  · cases' h_cases with h_case1 h_case2;
    · grind;
    · have h_unique : s(equiv.symm k, equiv.symm (k + 1)) = s(equiv.symm j, equiv.symm (j + 1)) := by
        have h_unique : ∀ e1 e2 : Sym2 V, e1 ∈ M → e2 ∈ M → equiv.symm (k + 1) ∈ e1 → equiv.symm (k + 1) ∈ e2 → e1 = e2 := by
          exact fun e1 e2 he1 he2 he1' he2' => ExistsUnique.unique ( hM.1 _ ( Finset.mem_univ _ ) ) ⟨ he1, he1' ⟩ ⟨ he2, he2' ⟩;
        grind;
      simp_all +decide;
      grind;
  · simp_all +decide [ Sym2.mem_iff ];
    grind

/-
If edge {0, 1} ∈ M, then all even edges {2k, 2k+1} ∈ M.
-/
omit [DecidableEq V] [Fintype V] in
private lemma all_even_edges_of_zero_edge {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m))
    (M : Finset (Sym2 V))
    (h_prop : ∀ k : ZMod (2*m), s(equiv.symm k, equiv.symm (k+1)) ∈ M →
        s(equiv.symm (k+2), equiv.symm (k+3)) ∈ M)
    (h0 : s(equiv.symm (0 : ZMod (2 * m)), equiv.symm (1 : ZMod (2 * m))) ∈ M) :
    ∀ k : Fin m, s(equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)),
        equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) ∈ M := by
  intro ⟨ k, hk ⟩ ; induction' k with k ih <;> simp_all +decide [ Nat.mul_succ ] ;
  convert h_prop _ ( ih ( Nat.lt_of_succ_lt hk ) ) using 1 ; ring_nf

/-
If edge {-1, 0} ∈ M, then all odd edges {2k+1, 2k+2} ∈ M.
-/
omit [DecidableEq V] [Fintype V] in
private lemma all_odd_edges_of_neg_one_edge {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m))
    (M : Finset (Sym2 V))
    (h_prop : ∀ k : ZMod (2*m), s(equiv.symm k, equiv.symm (k+1)) ∈ M →
        s(equiv.symm (k+2), equiv.symm (k+3)) ∈ M)
    (h_neg1 : s(equiv.symm (-1 : ZMod (2 * m)), equiv.symm (0 : ZMod (2 * m))) ∈ M) :
    ∀ k : Fin m, s(equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)),
        equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m))) ∈ M := by
  intro k
  induction' k with k ih;
  induction' k with k ih <;> simp_all +decide [ mul_add ];
  · convert h_prop ( -1 ) _ using 1 ; norm_num [ h_neg1 ];
    convert h_neg1 using 1 ; norm_num [ neg_add_cancel ];
  · convert h_prop ( 2 * k + 1 ) ( by convert ih ( Nat.lt_of_succ_lt ‹_› ) using 1 ; ring_nf ) using 1 ; ring_nf

/-
The core topological constraint: If a perfect matching contains NO zero-weight edges,
it mathematically MUST be either the pure EvenMatching or the pure OddMatching.
-/
lemma matching_eq_even_or_odd_of_nonzero {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (x : V → ZMod 2) (M : Finset (Sym2 V)) (hM : IsPerfectMatching M)
    (h_nonzero : ∀ e ∈ M, evalEdge (ZModCycleGraph (R := R) equiv) x e ≠ 0) :
    M = EvenMatching equiv ∨ M = OddMatching equiv := by
  -- By nonzero_edge_is_adjacent, every edge in M is adjacent.
  have h_adj : ∀ e ∈ M, ∃ k : ZMod (2 * m), e = s(equiv.symm k, equiv.symm (k + 1)) := by
    exact fun e a => nonzero_edge_is_adjacent equiv x e (h_nonzero e a);
  -- By matching_propagate, if M contains the edge s(equiv.symm 0, equiv.symm 1), then it must contain all even edges.
  by_cases h_even : s(equiv.symm 0, equiv.symm 1) ∈ M;
  · have h_even_subset : EvenMatching equiv ⊆ M := by
      have h_even_subset : ∀ k : Fin m, s(equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)), equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) ∈ M := by
        apply all_even_edges_of_zero_edge;
        · convert matching_propagate equiv M hM h_adj using 1;
        · exact h_even;
      exact Finset.image_subset_iff.mpr fun k _ => h_even_subset k;
    have h_even_card : M.card = m := by
      obtain ⟨ hM₁, hM₂ ⟩ := hM;
      have h_card_eq : ∑ e ∈ M, e.toFinset.card = Fintype.card V := by
        rw [ ← Finset.card_biUnion ];
        · convert Finset.card_univ using 2 ; ext v ; simp +decide;
          exact ExistsUnique.exists ( hM₁ v ( Finset.mem_univ v ) );
        · intro e he f hf hne; simp_all +decide [ Finset.disjoint_left ] ;
          exact fun v hv₁ hv₂ => hne <| ExistsUnique.unique ( hM₁ v ) ⟨ he, hv₁ ⟩ ⟨ hf, hv₂ ⟩;
      have h_card_eq : ∀ e ∈ M, e.toFinset.card = 2 := by
        intro e he; specialize hM₂; have := hM₂.2 e he; rcases e with ⟨ u, v ⟩ ; simp_all +decide [ Sym2.IsDiag ] ;
        specialize hM₂ _ he ; simp_all +decide [ Sym2.lift ];
        simp +decide [ toFinset ];
        simp +decide [ toMultiset, hM₂ ];
      have := Fintype.card_congr equiv; simp_all +decide [ mul_comm ] ;
      linarith
    have h_even_card_eq : (EvenMatching equiv).card = m := by
      convert Finset.card_image_of_injective _ ( evenMatching_injective equiv ) using 1 ; simp +decide [ Finset.card_univ ]
    have h_even_eq : M = EvenMatching equiv := by
      rw [ Finset.eq_of_subset_of_card_le h_even_subset ( by rw [ h_even_card, h_even_card_eq ] ) ]
    left
    exact h_even_eq.symm ▸ rfl;
  · -- By matching_propagate, if M contains the edge s(equiv.symm (-1), equiv.symm 0), then it must contain all odd edges.
    have h_odd : s(equiv.symm (-1), equiv.symm 0) ∈ M := by
      have := hM.1;
      obtain ⟨ e, he₁, he₂ ⟩ := this ( equiv.symm 0 ) ( Finset.mem_univ _ );
      obtain ⟨ k, rfl ⟩ := h_adj e he₁.1;
      simp +zetaDelta at *;
      grind;
    have h_odd_edges : ∀ k : Fin m, s(equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)), equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m))) ∈ M := by
      apply all_odd_edges_of_neg_one_edge equiv M (fun k hk => by
        convert matching_propagate equiv M hM (fun e he => h_adj e he) k hk using 1) h_odd;
    have h_odd_edges_subset : OddMatching equiv ⊆ M := by
      exact Finset.image_subset_iff.mpr fun k _ => h_odd_edges k;
    have h_card_eq : M.card = m := by
      have := hM.2; simp_all +decide [] ;
      have := card_eq_two_mul_card_matching ( M := M ) ( hM := hM ) ; simp_all +decide [ mul_comm ] ;
      have := Fintype.card_congr equiv; simp_all +decide [ mul_comm ] ;
      linarith
    have h_card_eq_odd : (OddMatching equiv).card = m := by
      exact Finset.card_image_of_injective _ ( oddMatching_injective equiv ) |> Eq.trans <| by simp +decide ;
    have h_card_eq_odd : M = OddMatching equiv := by
      rw [ Finset.eq_of_subset_of_card_le h_odd_edges_subset ( by linarith ) ]
    exact Or.inr h_card_eq_odd

/-!
================================================================================
4. THE COLLAPSE (EVALUATING W)
================================================================================
-/

/-! ### Helper lemmas for `W_mono_zero` -/

/-
Under the uniform color-0 state, the only matching with all-nonzero edges
is EvenMatching.
-/
private lemma only_even_matching_nonzero_color0 {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (M : Finset (Sym2 V)) (hM : IsPerfectMatching M)
    (h_nz : ∀ e ∈ M, evalEdge (ZModCycleGraph (R := R) equiv) (fun _ => (0 : ZMod 2)) e ≠ 0) :
    M = EvenMatching equiv := by
  have h_eq_even_or_odd : M = EvenMatching equiv ∨ M = OddMatching equiv := by
    apply matching_eq_even_or_odd_of_nonzero equiv (fun _ => 0) M hM h_nz;
  rcases h_eq_even_or_odd with rfl | rfl;
  · rfl;
  · rcases m with ( _ | _ | m ) <;> simp_all +decide [ Finset.ext_iff ];
    · exact False.elim ( NeZero.ne 0 rfl );
    · simp +decide [ OddMatching, EvenMatching ];
    · contrapose! h_nz;
      refine' ⟨ _, Finset.mem_image_of_mem _ ( Finset.mem_univ ⟨ 0, by linarith ⟩ ), _ ⟩ ; simp +decide [ evalEdge, ZModCycleGraph ];
      unfold zmodCycleWeight; simp +decide [ ZMod.val ] ;
      rcases m with ( _ | m ) <;> simp +decide [ Nat.mul_succ ] at *;
      erw [ ZMod.natCast_eq_zero_iff ] ; simp +decide [ Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt ]

/-
Every edge in EvenMatching evaluates to 1 under the uniform color-0 state.
-/
omit [Fintype V] in
private lemma evenMatching_prod_one_color0 {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) :
    ∏ e ∈ EvenMatching equiv,
      evalEdge (ZModCycleGraph (R := R) equiv) (fun _ => (0 : ZMod 2)) e = 1 := by
  rw [ Finset.prod_eq_one ];
  intro e he
  obtain ⟨k, hk⟩ : ∃ k : Fin m, e = s(equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)), equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) := by
    unfold EvenMatching at he; aesop;
  simp +decide [ hk, evalEdge ];
  simp +decide [ ZModCycleGraph, zmodCycleWeight ];
  norm_num [ ZMod.val_add, ZMod.val_mul ];
  erw [ ZMod.val_natCast ] ; norm_num [ Nat.add_mod, Nat.mul_mod ]

/-
For the uniform Color 0 state, the EvenMatching evaluates to 1, and the OddMatching
evaluates to 0. Thus, W(x) = 1.
-/
lemma W_mono_zero {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) :
    W (ZModCycleGraph (R := R) equiv) Finset.univ (fun _ => 0) = 1 := by
  have h_even_prod : ∏ e ∈ EvenMatching equiv, evalEdge (ZModCycleGraph (R := R) equiv) (fun _ => (0 : ZMod 2)) e = 1 :=
    evenMatching_prod_one_color0 equiv;
  convert Finset.sum_eq_single (EvenMatching equiv) _ _ <;> simp +decide [ h_even_prod ];
  · intro M hM hneq
    obtain ⟨e, heM, he_zero⟩ : ∃ e ∈ M, evalEdge (ZModCycleGraph (R := R) equiv) (fun _ => (0 : ZMod 2)) e = 0 := by
      contrapose! hneq;
      exact only_even_matching_nonzero_color0 equiv M ( by simpa using hM ) hneq;
    exact Finset.prod_eq_zero heM he_zero;
  · exact fun h => False.elim ( h ( isPerfectMatching_EvenMatching equiv ) )

/-! ### Helper lemma for `W_mono_one` -/

/-
The weight function under color 1 equals the weight under color 0 with shifted equiv.
-/
omit [DecidableEq V] [Fintype V] in
private lemma evalEdge_color1_eq_color0_shifted {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (e : Sym2 V) :
    evalEdge (ZModCycleGraph (R := R) equiv) (fun _ => (1 : ZMod 2)) e =
    evalEdge (ZModCycleGraph (R := R) (equiv.trans (Equiv.addRight 1))) (fun _ => (0 : ZMod 2)) e := by
  unfold ZModCycleGraph;
  induction e using Sym2.inductionOn;
  unfold zmodCycleWeight; simp +decide [ ZMod.val_add ] ;
  unfold evalEdge; simp +decide [ ZMod.val ] ;
  rcases m with ( _ | m ) <;> simp +decide [ Nat.add_mod, Nat.mul_succ ] at *;
  lia

/-
For the uniform Color 1 state, W(x) = 1.
-/
lemma W_mono_one {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m)) :
    W (ZModCycleGraph (R := R) equiv) Finset.univ (fun _ => 1) = 1 := by
  convert W_mono_zero ( equiv.trans ( Equiv.addRight 1 ) ) using 1;
  convert Finset.sum_congr rfl fun M hM => ?_ using 1;
  exact Finset.prod_congr rfl fun e he => evalEdge_color1_eq_color0_shifted equiv e

/-! ### Helper lemmas for `W_multicolor_eq_zero` -/

/-
For an even-matching edge with nonzero weight, both endpoints have the same color,
and for m ≥ 2 they must both be 0.
-/
omit [DecidableEq V] [Fintype V] in
private lemma evenMatching_edge_colors {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (x : V → ZMod 2) (k : Fin m)
    (h : evalEdge (ZModCycleGraph (R := R) equiv) x
      s(equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m)),
        equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) ≠ 0) :
    x (equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m))) =
    x (equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) ∧
    (2 ≤ m → x (equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * m))) = 0) := by
  contrapose! h;
  unfold evalEdge ZModCycleGraph; simp +decide [ zmodCycleWeight ] ;
  cases Fin.exists_fin_two.mp ⟨ x ( equiv.symm ( 2 * k ) ), rfl ⟩ <;> cases Fin.exists_fin_two.mp ⟨ x ( equiv.symm ( 2 * k + 1 ) ), rfl ⟩ <;> simp_all +decide [ ZMod.val_add, ZMod.val_mul ];
  norm_num [ Fin.ext_iff, ZMod.val ];
  rcases m with ( _ | _ | m ) <;> simp_all +decide [ Nat.mul_succ ];
  norm_cast ; simp +arith +decide [ Nat.mod_eq_of_lt ];
  rintro ⟨ ⟩

/-
Auxiliary: for edge {2k+1, 2k+2} in ZMod(2m), if the color-0 branch matches
(c=d=0 with the correct parity), then m must be 1.
-/
private lemma oddMatching_color0_only_m1 {m : ℕ} [NeZero (2 * m)]
    (k : Fin m)
    (h_adj : ((2 * (k : ℕ) + 2 : ZMod (2 * m)) = (2 * (k : ℕ) + 1 : ZMod (2 * m)) + 1 ∧
              ((2 * (k : ℕ) + 1 : ZMod (2 * m))).val % 2 = 0) ∨
             ((2 * (k : ℕ) + 1 : ZMod (2 * m)) = (2 * (k : ℕ) + 2 : ZMod (2 * m)) + 1 ∧
              ((2 * (k : ℕ) + 2 : ZMod (2 * m))).val % 2 = 0)) :
    m = 1 := by
  rcases m with ( _ | _ | m ) <;> norm_cast at * ; simp_all +decide ;
  erw [ ZMod.val_natCast ] at h_adj ; norm_num [ Nat.add_mod, Nat.mul_mod ] at h_adj;
  erw [ ZMod.natCast_eq_zero_iff ] at h_adj ; linarith [ Nat.le_of_dvd ( by linarith ) h_adj.1 ]

/-
For an odd-matching edge with nonzero weight, both endpoints have the same color,
and for m ≥ 2 they must both be 1.
-/
omit [DecidableEq V] [Fintype V] in
private lemma oddMatching_edge_colors {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (x : V → ZMod 2) (k : Fin m)
    (h : evalEdge (ZModCycleGraph (R := R) equiv) x
      s(equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)),
        equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m))) ≠ 0) :
    x (equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) =
    x (equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m))) ∧
    (2 ≤ m → x (equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) = 1) := by
  have h_eq : x (equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) = x (equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m))) := by
    contrapose! h; simp_all +decide [ ZModCycleGraph ] ;
    unfold evalEdge zmodCycleWeight; simp +decide ;
    grind +qlia;
  by_cases h_even : x (equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) = 0;
  · have := oddMatching_color0_only_m1 k ?_;
    · aesop;
    · unfold evalEdge at h; simp_all +decide [ ZModCycleGraph ] ;
      unfold zmodCycleWeight at h; simp_all +decide [ ZMod.val_add, ZMod.val_mul ] ;
  · exact ⟨ h_eq, fun _ => Or.resolve_left ( Fin.exists_fin_two.mp ( by aesop ) ) h_even ⟩

/-
If all edges of EvenMatching have nonzero weight under coloring x,
    then x is monochromatic.
-/
omit [Fintype V] in
private lemma evenMatching_nonzero_implies_mono {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (x : V → ZMod 2)
    (h_nonzero : ∀ e ∈ EvenMatching equiv,
      evalEdge (ZModCycleGraph (R := R) equiv) x e ≠ 0) :
    Monochrome x := by
  rcases m with ( _ | _ | m ) <;> simp_all +decide [ Monochrome ];
  · exact False.elim ( NeZero.ne 0 rfl );
  · unfold EvenMatching at h_nonzero; simp_all +decide ;
    use x (equiv.symm 0);
    intro v; have := equiv.symm.surjective v; obtain ⟨ k, rfl ⟩ := this; fin_cases k <;> simp +decide ;
    unfold evalEdge at h_nonzero; simp_all +decide [ ZModCycleGraph ] ;
    unfold zmodCycleWeight at h_nonzero; simp_all +decide ;
    grind;
  · use 0;
    intro v
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 2), v = equiv.symm ((2 * (k : ℕ) : ℕ) : ZMod (2 * (m + 2))) ∨ v = equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * (m + 2))) := by
      convert evenMatching_covers equiv v using 1;
    have := evenMatching_edge_colors equiv x k ( h_nonzero _ ( Finset.mem_image_of_mem _ ( Finset.mem_univ k ) ) ) ; aesop;

/-
If all edges of OddMatching have nonzero weight under coloring x,
    then x is monochromatic.
-/
omit [Fintype V] in
private lemma oddMatching_nonzero_implies_mono {m : ℕ} [NeZero (2 * m)]
    (equiv : V ≃ ZMod (2 * m)) (x : V → ZMod 2)
    (h_nonzero : ∀ e ∈ OddMatching equiv,
      evalEdge (ZModCycleGraph (R := R) equiv) x e ≠ 0) :
    Monochrome x := by
  have h_odd : ∀ k : Fin m, x (equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) = x (equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m))) ∧ (2 ≤ m → x (equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m))) = 1) := by
    intro k; specialize h_nonzero ( s(equiv.symm ((2 * (k : ℕ) + 1 : ℕ) : ZMod (2 * m)), equiv.symm ((2 * (k : ℕ) + 2 : ℕ) : ZMod (2 * m))) ) ( Finset.mem_image_of_mem _ ( Finset.mem_univ k ) ) ; exact oddMatching_edge_colors equiv x k h_nonzero;
  by_cases hm : 2 ≤ m;
  · use 1;
    intro v
    obtain ⟨k, hk⟩ : ∃ k : Fin m, equiv v = (2 * (k : ℕ) + 1 : ZMod (2 * m)) ∨ equiv v = (2 * (k : ℕ) + 2 : ZMod (2 * m)) := by
      convert oddMatching_covers equiv v using 1;
    grind +splitIndPred;
  · interval_cases m <;> simp_all +decide;
    · exact False.elim ( NeZero.ne 0 rfl );
    · use x (equiv.symm 1);
      intro v; have := equiv.symm.surjective v; obtain ⟨ k, rfl ⟩ := this; fin_cases k <;> simp +decide [ h_odd ] ;
      convert h_odd using 1;
      convert h_odd.symm using 1

/-
For any multicolor state, EVERY matching hits at least one
0-weight edge, collapsing W(x) identically to 0.
-/
lemma W_multicolor_eq_zero {m : ℕ} [NeZero (2 * m)] (equiv : V ≃ ZMod (2 * m))
    (x : V → ZMod 2) (hx : Multicolor x) :
    W (ZModCycleGraph (R := R) equiv) Finset.univ x = 0 := by
  have h_contra : ∀ M ∈ PM Finset.univ,
      (∀ e ∈ M, evalEdge (ZModCycleGraph (R := R) equiv) x e ≠ 0) → False := by
    intro M hM h_nz
    have hM_pm : IsPerfectMatching M := (Finset.mem_filter.mp hM).2
    have hM_eo := matching_eq_even_or_odd_of_nonzero equiv x M hM_pm h_nz
    rcases hM_eo with rfl | rfl
    · exact hx (evenMatching_nonzero_implies_mono equiv x h_nz)
    · exact hx (oddMatching_nonzero_implies_mono equiv x h_nz)
  exact Finset.sum_eq_zero fun M hM =>
    Classical.not_not.1 fun h => h_contra M hM fun e he => by
      contrapose! h; simp_all +decide [Finset.prod_eq_zero he]

/-!
================================================================================
5. THE MAIN THEOREM (ENCAPSULATED)
================================================================================
-/

variable {C : Type*} [DecidableEq C] [Fintype C]

/-- A helper that maps an arbitrary 2-color set C into our ZMod 2 machinery. -/
def ArbitraryColorCycleGraph {m : ℕ} [NeZero (2 * m)]
    (equivV : V ≃ ZMod (2 * m)) (equivC : C ≃ ZMod 2) : VCGraph V C R where
  w := fun u v c d => zmodCycleWeight equivV u v (equivC c) (equivC d)
  symm := fun u v c d => zmodCycleWeight_symm equivV u v (equivC c) (equivC d)

omit [DecidableEq C] [Fintype C] in
/-- The mapped graph preserves the monochromatic property. -/
lemma ArbitraryColorCycleGraph_isMonochromatic {m : ℕ} [NeZero (2 * m)]
    (equivV : V ≃ ZMod (2 * m)) (equivC : C ≃ ZMod 2) :
    IsMonochromaticGraph (ArbitraryColorCycleGraph (R := R) equivV equivC) := by
  unfold IsMonochromaticGraph
  refine ⟨?_, ?_⟩
  · intro x hx_mono
    rcases hx_mono with ⟨c, hc⟩
    have h_W_eq : W (ArbitraryColorCycleGraph (R := R) equivV equivC) Finset.univ x =
                  W (ZModCycleGraph (R := R) equivV) Finset.univ (equivC ∘ x) := rfl
    rw [h_W_eq]
    have h_color_cases : equivC c = 0 ∨ equivC c = 1 := by
      have h : (equivC c).val < 2 := ZMod.val_lt (equivC c)
      have h0 : (equivC c).val = 0 ∨ (equivC c).val = 1 := by omega
      rcases h0 with h0 | h1
      · left; exact ZMod.val_injective 2 (show (equivC c).val = (0 : ZMod 2).val by simpa using h0)
      · right; exact ZMod.val_injective 2 (show (equivC c).val = (1 : ZMod 2).val by simpa [ZMod.val] using h1)
    rcases h_color_cases with hc0 | hc1
    · have h_x_zero : equivC ∘ x = fun _ => 0 := by ext v; simp [hc v, hc0]
      rw [h_x_zero]; exact W_mono_zero equivV
    · have h_x_one : equivC ∘ x = fun _ => 1 := by ext v; simp [hc v, hc1]
      rw [h_x_one]; exact W_mono_one equivV
  · intro x hx_multi
    have h_W_eq : W (ArbitraryColorCycleGraph (R := R) equivV equivC) Finset.univ x =
                  W (ZModCycleGraph (R := R) equivV) Finset.univ (equivC ∘ x) := rfl
    rw [h_W_eq]
    have h_zmod_multi : Multicolor (equivC ∘ x) := by
      intro ⟨c_zmod, hc_zmod⟩
      apply hx_multi
      exact ⟨equivC.symm c_zmod, fun v => by
        have := hc_zmod v; simp [Function.comp] at this; rw [← this]; simp⟩
    exact W_multicolor_eq_zero equivV (equivC ∘ x) h_zmod_multi

omit [DecidableEq C] in
/-- The final existence claim: For any even-sized vertex set V and any 2-color set C,
a monochromatic graph exists. -/
theorem exists_monochromatic_graph_with_two_colors {m : ℕ} [NeZero (2 * m)]
    (hV_size : Fintype.card V = 2 * m) (hC_size : Fintype.card C = 2) :
    ∃ G : VCGraph V C R, IsMonochromaticGraph G := by
  have h_equivV : Nonempty (V ≃ ZMod (2 * m)) :=
    ⟨Fintype.equivOfCardEq (by rw [hV_size, ZMod.card])⟩
  let equivV := Classical.choice h_equivV
  have h_equivC : Nonempty (C ≃ ZMod 2) :=
    ⟨Fintype.equivOfCardEq (by rw [hC_size, ZMod.card])⟩
  let equivC := Classical.choice h_equivC
  use ArbitraryColorCycleGraph equivV equivC
  exact ArbitraryColorCycleGraph_isMonochromatic equivV equivC

