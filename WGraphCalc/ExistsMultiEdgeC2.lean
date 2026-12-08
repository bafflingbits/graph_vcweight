import Mathlib.Tactic.LinearCombination
import WGraphCalc.Basic
import WGraphCalc.ExistsC2

/-!
# Existence of Non-Trivial `|C| = 2` Monochromatic Graphs: Multicolored Ladders

Formalizes the subsections "Multicolored Ladders: Cancellation on 4-Cycles" and
"Constructing the Infinite Families" of `docs/nsyz_ksep.tex`.

Colors are `Fin 2`, with `a = 0` and `b = 1`.

## Multicolored ladders (`Definition [Multicolored Ladder]`)

`IsMulticoloredLadder K rung bar σ ε` says that
* the vertices are grouped into rungs `R_m = rung⁻¹ {m}`, `m : ZMod K`, `K ≥ 2`, each rung being
  `{v, bar v}` for the fixed-point-free involution `bar` (the *mirror*);
* the arrows `v → σ v` (tail colored `a`, head colored `b`) are given by a bijection `σ` taking
  each rung to the next one (`rung (σ v) = rung v + 1`), commuting with the mirror, with
  `σ (σ v) ≠ v`;
* the arrow `v → σ v` has weight `ε v`, with `ε v * ε (bar v) = -1`.

The graph itself is `ladderGraph bar σ ε`: rungs have monochrome weight `1`, arrows have weight
`ε v` on the transition `a → b`, and all other weights are `0`.

## Results, in the order of the `.tex`

* `ladder_w_ne_zero_iff` : **Lemma (Active Edges).**
* `rungAligned_W_eq_one`, `rungAligned_W_eq_zero` : **Lemma (Rung-Aligned Colorings).**
  (The `.tex` proof factors `W` over the components of the active graph; here the case with an
  active arrow is proved by a sign-reversing involution that toggles one active 4-cycle between
  its two rungs and its two mirror-image arrows.)
* `exists_active_arrow` : **Lemma (Color Boundary).**
* `rungAligned_of_rung_mem` : **Lemma (Rung Propagation).**
* `ladder_cancellation` : **Theorem (Ladder Cancellation).**
* `rung_mem_of_odd_cycles`, `rungLocking_of_hamiltonian` : the family-specific steps
  ("two odd cycles" for `4k + 2`, "mirror at even distance on a Hamiltonian cycle" for `4k`).
* `exists_monochromatic_4k2`, `exists_monochromatic_4k` : **Lemmas (Existence for `|V| = 4k+2`
  and `|V| = 4k`)**, on `Fin n` with the `.tex` vertex labels (`ℓ_m = 2m`, `r_m = 2m + 1`).
* `exists_nontrivial_monochromatic_C2` : every even `n ≥ 4`.
-/

open Finset Sym2 C2Matching
open scoped BigOperators

namespace ExistsMultiEdgeC2

variable {V C R : Type*} [CommRing R] [DecidableEq V] [Fintype V]

-- ============================================================
-- Swapping two edges of a perfect matching
-- ============================================================

section Swap

/-- Replace the edges `{a, b}, {c, d}` of `M` by `{a, c}, {b, d}`. -/
def swapMatch (M : Finset (Sym2 V)) (a b c d : V) : Finset (Sym2 V) :=
  insert s(a, c) (insert s(b, d) ((M.erase s(a, b)).erase s(c, d)))

/-- Hypotheses for swapping: `{a, b}` and `{c, d}` are edges of the perfect matching `M`, and the
four endpoints are distinct. -/
structure SwapData (M : Finset (Sym2 V)) (a b c d : V) : Prop where
  pm : IsPerfectMatchingOn Finset.univ M
  hab : s(a, b) ∈ M
  hcd : s(c, d) ∈ M
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

omit [Fintype V] in
lemma mem_rest {M : Finset (Sym2 V)} {a b c d : V} {e : Sym2 V} :
    e ∈ (M.erase s(a, b)).erase s(c, d) ↔ e ∈ M ∧ e ≠ s(a, b) ∧ e ≠ s(c, d) := by
  simp only [Finset.mem_erase]
  tauto

omit [Fintype V] in
lemma mem_swap_ac {M : Finset (Sym2 V)} {a b c d : V} : s(a, c) ∈ swapMatch M a b c d :=
  Finset.mem_insert_self _ _

omit [Fintype V] in
lemma mem_swap_bd {M : Finset (Sym2 V)} {a b c d : V} : s(b, d) ∈ swapMatch M a b c d :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

namespace SwapData

variable {M : Finset (Sym2 V)} {a b c d : V} (h : SwapData M a b c d)
include h

omit [DecidableEq V] in
lemma ab : a ≠ b := ne_of_mem h.pm h.hab

omit [DecidableEq V] in
lemma cd : c ≠ d := ne_of_mem h.pm h.hcd

omit [DecidableEq V] in
/-- An edge of `M` containing `z` is the edge `{z, y}` of `M`. -/
lemma edge_eq {e : Sym2 V} (he : e ∈ M) {z y : V} (hz : z ∈ e) (hzy : s(z, y) ∈ M) :
    e = s(z, y) := by
  obtain ⟨_, _, hu⟩ := h.pm.1 z (Finset.mem_univ z)
  exact (hu e ⟨he, hz⟩).trans (hu _ ⟨hzy, Sym2.mem_mk_left _ _⟩).symm

omit [DecidableEq V] in
/-- Edges of `M` other than `{a, b}, {c, d}` avoid `a, b, c, d`. -/
lemma avoid {e : Sym2 V} (he : e ∈ M) (h1 : e ≠ s(a, b)) (h2 : e ≠ s(c, d)) :
    a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ d ∉ e := by
  refine ⟨fun hz => h1 (h.edge_eq he hz h.hab), fun hz => h1 ?_,
    fun hz => h2 (h.edge_eq he hz h.hcd), fun hz => h2 ?_⟩
  · rw [Sym2.eq_swap]; exact h.edge_eq he hz (by rw [Sym2.eq_swap]; exact h.hab)
  · rw [Sym2.eq_swap]; exact h.edge_eq he hz (by rw [Sym2.eq_swap]; exact h.hcd)

omit [DecidableEq V] in
lemma ac_ne_bd : s(a, c) ≠ s(b, d) := by
  intro he
  have : a ∈ s(b, d) := he ▸ Sym2.mem_mk_left a c
  rcases Sym2.mem_iff.mp this with h' | h'
  · exact h.ab h'
  · exact h.ad h'

omit [DecidableEq V] in
lemma ab_ne_cd : s(a, b) ≠ s(c, d) := by
  intro he
  have : a ∈ s(c, d) := he ▸ Sym2.mem_mk_left a b
  rcases Sym2.mem_iff.mp this with h' | h'
  · exact h.ac h'
  · exact h.ad h'

lemma ac_not_mem_rest : s(a, c) ∉ (M.erase s(a, b)).erase s(c, d) := by
  intro hm
  obtain ⟨hm, h1, h2⟩ := mem_rest.mp hm
  exact (h.avoid hm h1 h2).1 (Sym2.mem_mk_left _ _)

lemma bd_not_mem_rest : s(b, d) ∉ (M.erase s(a, b)).erase s(c, d) := by
  intro hm
  obtain ⟨hm, h1, h2⟩ := mem_rest.mp hm
  exact (h.avoid hm h1 h2).2.1 (Sym2.mem_mk_left _ _)

lemma ab_not_mem_swap : s(a, b) ∉ swapMatch M a b c d := by
  intro hm
  simp only [swapMatch, Finset.mem_insert, mem_rest] at hm
  rcases hm with h1 | h1 | ⟨-, h1, -⟩
  · exact h.bc (Sym2.congr_right.mp h1)
  · have : a ∈ s(b, d) := h1 ▸ Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.mp this with h' | h'
    · exact h.ab h'
    · exact h.ad h'
  · exact h1 rfl

lemma M_eq : M = insert s(a, b) (insert s(c, d) ((M.erase s(a, b)).erase s(c, d))) := by
  ext e
  simp only [Finset.mem_insert, mem_rest]
  constructor
  · intro he; tauto
  · rintro (rfl | rfl | ⟨he, -, -⟩)
    · exact h.hab
    · exact h.hcd
    · exact he

lemma isPM_swap : IsPerfectMatchingOn Finset.univ (swapMatch M a b c d) := by
  have mem_swap : ∀ e, e ∈ swapMatch M a b c d ↔
      e = s(a, c) ∨ e = s(b, d) ∨ (e ∈ M ∧ e ≠ s(a, b) ∧ e ≠ s(c, d)) := by
    intro e; simp only [swapMatch, Finset.mem_insert, mem_rest]
  have hab := h.ab; have hcd := h.cd; have hac := h.ac; have had := h.ad
  have hbc := h.bc; have hbd := h.bd
  refine ⟨?_, fun _ _ _ _ => Finset.mem_univ _, ?_⟩
  · intro z _
    by_cases hz : z = a ∨ z = b ∨ z = c ∨ z = d
    · -- `z` is covered by one of the two new edges, and by no other edge
      have hcov : ∀ e ∈ swapMatch M a b c d, z ∈ e → e = s(a, c) ∨ e = s(b, d) := by
        intro e he hze
        rcases (mem_swap e).mp he with h' | h' | ⟨he', h1, h2⟩
        · exact Or.inl h'
        · exact Or.inr h'
        · obtain ⟨na, nb, nc, nd⟩ := h.avoid he' h1 h2
          rcases hz with rfl | rfl | rfl | rfl <;> contradiction
      have hz' : (z = a ∨ z = c) ∨ (z = b ∨ z = d) := by tauto
      rcases hz' with hz' | hz'
      · refine ⟨s(a, c), ⟨(mem_swap _).mpr (Or.inl rfl), ?_⟩, ?_⟩
        · rcases hz' with rfl | rfl <;> simp
        · rintro e ⟨he, hze⟩
          rcases hcov e he hze with h' | h'
          · exact h'
          · subst h'
            exfalso
            rcases hz' with rfl | rfl <;> rcases Sym2.mem_iff.mp hze with h'' | h'' <;>
              first | exact absurd h'' ‹_› | exact absurd h''.symm ‹_›
      · refine ⟨s(b, d), ⟨(mem_swap _).mpr (Or.inr (Or.inl rfl)), ?_⟩, ?_⟩
        · rcases hz' with rfl | rfl <;> simp
        · rintro e ⟨he, hze⟩
          rcases hcov e he hze with h' | h'
          · subst h'
            exfalso
            rcases hz' with rfl | rfl <;> rcases Sym2.mem_iff.mp hze with h'' | h'' <;>
              first | exact absurd h'' ‹_› | exact absurd h''.symm ‹_›
          · exact h'
    · -- `z` keeps its old edge
      push_neg at hz
      obtain ⟨hza, hzb, hzc, hzd⟩ := hz
      obtain ⟨e, ⟨he, hze⟩, hu⟩ := h.pm.1 z (Finset.mem_univ z)
      have not_new : ∀ e', z ∈ e' →
          e' ≠ s(a, c) ∧ e' ≠ s(b, d) ∧ e' ≠ s(a, b) ∧ e' ≠ s(c, d) := by
        intro e' hze'
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> rcases Sym2.mem_iff.mp hze' with h'' | h'' <;>
          contradiction
      obtain ⟨n1, n2, n3, n4⟩ := not_new e hze
      refine ⟨e, ⟨(mem_swap e).mpr (Or.inr (Or.inr ⟨he, n3, n4⟩)), hze⟩, ?_⟩
      rintro e' ⟨he', hze'⟩
      obtain ⟨m1, m2, -, -⟩ := not_new e' hze'
      rcases (mem_swap e').mp he' with h' | h' | ⟨he'', -, -⟩
      · exact absurd h' m1
      · exact absurd h' m2
      · exact hu e' ⟨he'', hze'⟩
  · intro e he
    rcases (mem_swap e).mp he with rfl | rfl | ⟨he', -, -⟩
    · rw [Sym2.mk_isDiag_iff]; exact h.ac
    · rw [Sym2.mk_isDiag_iff]; exact h.bd
    · exact h.pm.2.2 e he'

/-- Swapping twice gives back the original matching. -/
lemma swap_swap : swapMatch (swapMatch M a b c d) a c b d = M := by
  have hrest : ((swapMatch M a b c d).erase s(a, c)).erase s(b, d) =
      (M.erase s(a, b)).erase s(c, d) := by
    rw [swapMatch, Finset.erase_insert, Finset.erase_insert h.bd_not_mem_rest]
    rw [Finset.mem_insert, not_or]
    exact ⟨h.ac_ne_bd, h.ac_not_mem_rest⟩
  rw [swapMatch, hrest]
  exact h.M_eq.symm

/-- Products of edge weights before and after the swap. -/
lemma matchProd_swap (G : VCGraph V C R) (x : V → C) :
    matchProd G x M = G.w a b (x a) (x b) * G.w c d (x c) (x d) *
        matchProd G x ((M.erase s(a, b)).erase s(c, d)) ∧
    matchProd G x (swapMatch M a b c d) = G.w a c (x a) (x c) * G.w b d (x b) (x d) *
        matchProd G x ((M.erase s(a, b)).erase s(c, d)) := by
  constructor
  · conv_lhs => rw [h.M_eq]
    rw [matchProd, Finset.prod_insert, Finset.prod_insert, mul_assoc]
    · rfl
    · intro hm; obtain ⟨-, -, h2⟩ := mem_rest.mp hm; exact h2 rfl
    · rw [Finset.mem_insert, not_or]
      refine ⟨h.ab_ne_cd, fun hm => ?_⟩
      obtain ⟨-, h1, -⟩ := mem_rest.mp hm; exact h1 rfl
  · rw [matchProd, swapMatch, Finset.prod_insert, Finset.prod_insert h.bd_not_mem_rest, mul_assoc]
    · rfl
    · rw [Finset.mem_insert, not_or]
      exact ⟨h.ac_ne_bd, h.ac_not_mem_rest⟩

end SwapData

end Swap

-- ============================================================
-- Small facts about `Fin 2` and `ZMod`
-- ============================================================

lemma fin2_eq_one {a : Fin 2} (h : a ≠ 0) : a = 1 := by revert a; decide

lemma fin2_eq_zero {a : Fin 2} (h : a ≠ 1) : a = 0 := by revert a; decide

lemma fin2_eq_of_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by revert a b; decide

lemma zmod_one_ne_zero {K : ℕ} (hK : 2 ≤ K) : (1 : ZMod K) ≠ 0 := by
  intro h
  have : ((1 : ℕ) : ZMod K) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma zmod_two_ne_zero {K : ℕ} (hK : 3 ≤ K) : (2 : ZMod K) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod K) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

-- ============================================================
-- Multicolored ladders
-- ============================================================

/-- The ladder graph: rungs `{v, bar v}` with monochrome weight `1`, and arrows `v → σ v` with
weight `ε v` on the transition `a → b` (tail `a = 0`, head `b = 1`). All other weights vanish. -/
def ladderGraph (bar σ : V → V) (ε : V → R) (hbar : Function.Involutive bar) :
    VCGraph V (Fin 2) R where
  w u v c d :=
    (if v = bar u ∧ c = d then 1 else 0) +
    (if v = σ u ∧ c = 0 ∧ d = 1 then ε u else 0) +
    (if u = σ v ∧ c = 1 ∧ d = 0 then ε v else 0)
  symm u v c d := by
    have h1 : (v = bar u ∧ c = d) ↔ (u = bar v ∧ d = c) :=
      ⟨fun ⟨h, h'⟩ => ⟨by rw [h, hbar u], h'.symm⟩, fun ⟨h, h'⟩ => ⟨by rw [h, hbar v], h'.symm⟩⟩
    have h2 : (v = σ u ∧ c = 0 ∧ d = 1) ↔ (v = σ u ∧ d = 1 ∧ c = 0) := by tauto
    have h3 : (u = σ v ∧ c = 1 ∧ d = 0) ↔ (u = σ v ∧ d = 0 ∧ c = 1) := by tauto
    simp only [h1, h2, h3]
    ring

/-- **Definition (Multicolored Ladder).** Rungs indexed by `ZMod K` (`K ≥ 2`), each rung being a
vertex and its mirror; arrows `σ` from each rung to the next, consistently oriented and commuting
with the mirror; mirror-image arrows have weights of opposite sign. -/
structure IsMulticoloredLadder (K : ℕ) (rung : V → ZMod K) (bar σ : V → V) (ε : V → R) :
    Prop where
  two_le : 2 ≤ K
  /-- The mirror is a fixed-point-free involution ... -/
  bar_invol : Function.Involutive bar
  bar_ne : ∀ v, bar v ≠ v
  /-- ... whose orbits are exactly the rungs. -/
  rung_bar : ∀ v, rung (bar v) = rung v
  rung_eq : ∀ u v, rung u = rung v → u = v ∨ u = bar v
  /-- The arrows: a bijection taking each rung to the next one, commuting with the mirror. -/
  sigma_bij : Function.Bijective σ
  rung_sigma : ∀ v, rung (σ v) = rung v + 1
  sigma_bar : ∀ v, σ (bar v) = bar (σ v)
  sigma_sigma_ne : ∀ v, σ (σ v) ≠ v
  /-- Mirror-image arrows have weights of opposite sign. -/
  sign : ∀ v, ε v * ε (bar v) = -1

/-- A coloring is *rung-aligned* if both vertices of every rung have the same color. -/
def RungAligned (bar : V → V) (x : V → Fin 2) : Prop := ∀ v, x (bar v) = x v

/-- Every perfect matching with non-zero product forces rung alignment. -/
def RungLocking (G : VCGraph V (Fin 2) R) (bar : V → V) : Prop :=
  ∀ (x : V → Fin 2) (M : Finset (Sym2 V)), IsPerfectMatchingOn Finset.univ M →
    matchProd G x M ≠ 0 → RungAligned bar x

section Ladder

variable {K : ℕ} {rung : V → ZMod K} {bar σ : V → V} {ε : V → R}
  (hL : IsMulticoloredLadder K rung bar σ ε)
include hL

omit [DecidableEq V] [Fintype V] in
lemma IsMulticoloredLadder.succ_ne (m : ZMod K) : m + 1 ≠ m := by
  intro h
  exact zmod_one_ne_zero hL.two_le (by simpa using h)

omit [DecidableEq V] [Fintype V] in
lemma IsMulticoloredLadder.sigma_ne_self (v : V) : σ v ≠ v := by
  intro h
  apply hL.succ_ne (rung v)
  rw [← hL.rung_sigma, h]

omit [DecidableEq V] [Fintype V] in
lemma IsMulticoloredLadder.sigma_ne_bar (v : V) : σ v ≠ bar v := by
  intro h
  apply hL.succ_ne (rung v)
  rw [← hL.rung_sigma, h, hL.rung_bar]

omit [DecidableEq V] [Fintype V] in
lemma IsMulticoloredLadder.eps_ne_zero [Nontrivial R] (v : V) : ε v ≠ 0 := by
  intro h
  have := hL.sign v
  rw [h, zero_mul] at this
  exact one_ne_zero (neg_eq_zero.mp this.symm)

omit [DecidableEq V] [Fintype V] in
lemma IsMulticoloredLadder.exists_pred {w : V} {m : ZMod K} (hw : rung w = m + 1) :
    ∃ p, σ p = w ∧ rung p = m := by
  obtain ⟨p, rfl⟩ := hL.sigma_bij.2 w
  refine ⟨p, rfl, ?_⟩
  rw [hL.rung_sigma] at hw
  exact add_right_cancel hw

omit [Fintype V] in
lemma ladder_w_rung (v : V) (c : Fin 2) :
    (ladderGraph bar σ ε hL.bar_invol).w v (bar v) c c = 1 := by
  simp only [ladderGraph]
  rw [if_pos (by simp), if_neg (fun h => absurd (h.2.1.symm.trans h.2.2) (by decide)),
    if_neg (fun h => absurd (h.2.1.symm.trans h.2.2) (by decide))]
  ring

omit [Fintype V] in
lemma ladder_w_arrow (u : V) :
    (ladderGraph bar σ ε hL.bar_invol).w u (σ u) 0 1 = ε u := by
  simp [ladderGraph, hL.sigma_ne_bar u, Ne.symm (hL.sigma_sigma_ne u)]

omit [Fintype V] in
lemma ladder_w_arrow' (u : V) :
    (ladderGraph bar σ ε hL.bar_invol).w (σ u) u 1 0 = ε u := by
  rw [(ladderGraph bar σ ε hL.bar_invol).symm]
  exact ladder_w_arrow hL u

omit [Fintype V] in
/-- The non-zero weights of a ladder (one direction of **Lemma (Active Edges)**). -/
lemma ladder_w_ne_zero {u p : V} {c d : Fin 2}
    (h : (ladderGraph bar σ ε hL.bar_invol).w u p c d ≠ 0) :
    (p = bar u ∧ c = d) ∨ (p = σ u ∧ c = 0 ∧ d = 1) ∨ (u = σ p ∧ c = 1 ∧ d = 0) := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2, h3⟩ := hc
  apply h
  simp only [ladderGraph]
  rw [if_neg (fun h' => h1 h'.1 h'.2), if_neg (fun h' => h2 h'.1 h'.2.1 h'.2.2),
    if_neg (fun h' => h3 h'.1 h'.2.1 h'.2.2)]
  ring

omit [Fintype V] in
/-- **Lemma (Active Edges).** Under a coloring `x`, the edge `{u, p}` is active exactly when it
is a rung with both ends of the same color, or an arrow (in either direction) whose tail is
colored `a` and whose head is colored `b`. In particular a vertex colored `a` can only use the
arrow it is the tail of, and a vertex colored `b` only the arrow it is the head of. -/
lemma ladder_w_ne_zero_iff [Nontrivial R] (x : V → Fin 2) (u p : V) :
    (ladderGraph bar σ ε hL.bar_invol).w u p (x u) (x p) ≠ 0 ↔
      (p = bar u ∧ x u = x p) ∨ (p = σ u ∧ x u = 0 ∧ x p = 1) ∨
        (u = σ p ∧ x u = 1 ∧ x p = 0) := by
  refine ⟨ladder_w_ne_zero hL, ?_⟩
  rintro (⟨rfl, h⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
  · rw [← h, ladder_w_rung hL]; exact one_ne_zero
  · rw [h1, h2, ladder_w_arrow hL]; exact hL.eps_ne_zero u
  · rw [h1, h2, ladder_w_arrow' hL]; exact hL.eps_ne_zero p

omit [Fintype V] in
/-- Partners in a matching with non-zero product. -/
lemma partner_cases {x : V → Fin 2} {M : Finset (Sym2 V)}
    (hprod : matchProd (ladderGraph bar σ ε hL.bar_invol) x M ≠ 0) {z p : V}
    (hp : s(z, p) ∈ M) :
    (p = bar z ∧ x z = x p) ∨ (p = σ z ∧ x z = 0 ∧ x p = 1) ∨
      (z = σ p ∧ x z = 1 ∧ x p = 0) :=
  ladder_w_ne_zero hL (edge_ne_zero_of_prod_ne_zero hprod hp)

/-- **Lemma (Rung-Aligned Colorings), first half.** A rung-aligned coloring with no active arrow
has `W(x) = 1`: the only non-zero perfect matching is the set of all rungs. -/
theorem rungAligned_W_eq_one {x : V → Fin 2} (hx : RungAligned bar x)
    (hno : ∀ v, ¬ (x v = 0 ∧ x (σ v) = 1)) :
    W (ladderGraph bar σ ε hL.bar_invol) Finset.univ x = 1 := by
  set G := ladderGraph bar σ ε hL.bar_invol
  rw [W_eq_of_unique G x (involutionMatching_isPM hL.bar_invol hL.bar_ne)]
  · apply Finset.prod_eq_one
    intro e he
    simp only [involutionMatching, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨v, rfl⟩ := he
    rw [evalEdge_mk, hx]
    exact ladder_w_rung hL v (x v)
  · intro M hM hprod
    apply eq_involutionMatching hL.bar_invol hM
    intro v
    obtain ⟨p, hp⟩ := exists_partner hM v
    rcases partner_cases hL hprod hp with ⟨rfl, -⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact hp
    · exact absurd ⟨h1, h2⟩ (hno v)
    · exact absurd ⟨h2, h1⟩ (hno p)

/-- **Lemma (Rung-Aligned Colorings), second half.** A rung-aligned coloring with an active
arrow `u → σ u` has `W(x) = 0`. The arrow and its mirror image close up the 4-cycle
`u — σ u — bar (σ u) — bar u — u`; toggling this 4-cycle between its two rungs (weight `1`) and
its two arrows (weight `ε u * ε (bar u) = -1`) is a sign-reversing involution on the perfect
matchings with non-zero product. -/
theorem rungAligned_W_eq_zero {x : V → Fin 2} (hx : RungAligned bar x)
    {u : V} (hu : x u = 0) (hσu : x (σ u) = 1) :
    W (ladderGraph bar σ ε hL.bar_invol) Finset.univ x = 0 := by
  set G := ladderGraph bar σ ε hL.bar_invol
  obtain ⟨v, hv⟩ : ∃ v, σ u = v := ⟨_, rfl⟩
  rw [hv] at hσu
  -- rungs
  have hrv : rung v = rung u + 1 := by rw [← hv, hL.rung_sigma]
  have hrne : rung u ≠ rung v := by rw [hrv]; exact (hL.succ_ne _).symm
  -- distinctness of the 4-cycle `{u, v, bar v, bar u}`
  have n_uv : u ≠ v := fun h => hrne (by rw [h])
  have n_ubv : u ≠ bar v := fun h => hrne (by rw [h, hL.rung_bar])
  have n_vbu : v ≠ bar u := fun h => hrne (by rw [h, hL.rung_bar])
  have n_bubv : bar u ≠ bar v := fun h => hrne (by rw [← hL.rung_bar u, h, hL.rung_bar])
  have n_ubu : u ≠ bar u := (hL.bar_ne u).symm
  have n_vbv : v ≠ bar v := (hL.bar_ne v).symm
  -- weights on the 4-cycle
  have hrung : ∀ z, G.w z (bar z) (x z) (x (bar z)) = 1 := by
    intro z; rw [hx]; exact ladder_w_rung hL z (x z)
  have harr1 : G.w u v (x u) (x v) = ε u := by
    rw [hu, hσu, ← hv]; exact ladder_w_arrow hL u
  have hσbu : σ (bar u) = bar v := by rw [hL.sigma_bar, hv]
  have harr2 : G.w (bar u) (bar v) (x (bar u)) (x (bar v)) = ε (bar u) := by
    rw [hx, hx, hu, hσu, ← hσbu]; exact ladder_w_arrow hL (bar u)
  have hsign := hL.sign u
  -- the two configurations of the 4-cycle
  set b1 := s(u, bar u)
  set b2 := s(v, bar v)
  set m1 := s(u, v)
  set m2 := s(bar u, bar v)
  have config : ∀ M, IsPerfectMatchingOn Finset.univ M → matchProd G x M ≠ 0 →
      (b1 ∈ M ∧ b2 ∈ M) ∨ (m1 ∈ M ∧ m2 ∈ M) := by
    intro M hM hprod
    obtain ⟨p, hp⟩ := exists_partner hM u
    rcases partner_cases hL hprod hp with ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨-, h, -⟩
    · -- `u` uses its rung, so `v` must use its rung too
      left
      refine ⟨hp, ?_⟩
      obtain ⟨q, hq⟩ := exists_partner hM v
      rcases partner_cases hL hprod hq with ⟨rfl, -⟩ | ⟨-, h, -⟩ | ⟨h, -, -⟩
      · exact hq
      · rw [hσu] at h; exact absurd h (by decide)
      · exfalso
        rw [← hv] at h
        obtain rfl := hL.sigma_bij.1 h
        rw [Sym2.eq_swap, ← hv] at hq
        exact n_vbu (hv ▸ partner_unique hM hq hp)
    · -- `u` uses its arrow `u → v`, so `bar u` must use its arrow `bar u → bar v`
      right
      rw [hv] at hp
      refine ⟨hp, ?_⟩
      obtain ⟨r, hr⟩ := exists_partner hM (bar u)
      rcases partner_cases hL hprod hr with ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨-, h, -⟩
      · exfalso
        rw [hL.bar_invol, Sym2.eq_swap] at hr
        exact n_vbu (partner_unique hM hp hr)
      · rw [hσbu] at hr; exact hr
      · rw [hx, hu] at h; exact absurd h (by decide)
    · rw [hu] at h; exact absurd h (by decide)
  have sd1 : ∀ M, IsPerfectMatchingOn Finset.univ M → b1 ∈ M → b2 ∈ M →
      SwapData M u (bar u) v (bar v) := fun M hM h1 h2 =>
    ⟨hM, h1, h2, n_uv, n_ubv, n_vbu.symm, n_bubv⟩
  have sd2 : ∀ M, IsPerfectMatchingOn Finset.univ M → m1 ∈ M → m2 ∈ M →
      SwapData M u v (bar u) (bar v) := fun M hM h1 h2 =>
    ⟨hM, h1, h2, n_ubu, n_ubv, n_vbu, n_vbv⟩
  let g : Finset (Sym2 V) → Finset (Sym2 V) := fun M =>
    if b1 ∈ M ∧ b2 ∈ M then swapMatch M u (bar u) v (bar v)
    else if m1 ∈ M ∧ m2 ∈ M then swapMatch M u v (bar u) (bar v)
    else M
  rw [W_univ_eq]
  refine Finset.sum_involution (fun M _ => g M) ?_ ?_ ?_ ?_
  · -- the weights cancel
    intro M hM
    show matchProd G x M + matchProd G x (g M) = 0
    have hM := mem_PM_univ.mp hM
    by_cases h1 : b1 ∈ M ∧ b2 ∈ M
    · have hg : g M = swapMatch M u (bar u) v (bar v) := if_pos h1
      obtain ⟨e1, e2⟩ := (sd1 M hM h1.1 h1.2).matchProd_swap G x
      rw [hg, e1, e2, hrung, hrung, harr1, harr2]
      linear_combination (matchProd G x ((M.erase b1).erase b2)) * hsign
    by_cases h2 : m1 ∈ M ∧ m2 ∈ M
    · have hg : g M = swapMatch M u v (bar u) (bar v) := by simp only [g, if_neg h1, if_pos h2]
      obtain ⟨e1, e2⟩ := (sd2 M hM h2.1 h2.2).matchProd_swap G x
      rw [hg, e1, e2, hrung, hrung, harr1, harr2]
      linear_combination (matchProd G x ((M.erase m1).erase m2)) * hsign
    · have hg : g M = M := by simp only [g, if_neg h1, if_neg h2]
      have h0 : matchProd G x M = 0 := by
        by_contra h0
        rcases config M hM h0 with h' | h'
        · exact h1 h'
        · exact h2 h'
      rw [hg, h0, add_zero]
  · -- `g` moves every matching with non-zero weight
    intro M hM hprod hfix
    change g M = M at hfix
    have hM := mem_PM_univ.mp hM
    rcases config M hM hprod with h1 | h2
    · have hg : g M = swapMatch M u (bar u) v (bar v) := if_pos h1
      apply (sd1 M hM h1.1 h1.2).ab_not_mem_swap
      rw [← hg, hfix]; exact h1.1
    · have h1 : ¬ (b1 ∈ M ∧ b2 ∈ M) := by
        rintro ⟨h1, -⟩
        exact n_vbu (partner_unique hM h2.1 h1)
      have hg : g M = swapMatch M u v (bar u) (bar v) := by simp only [g, if_neg h1, if_pos h2]
      apply (sd2 M hM h2.1 h2.2).ab_not_mem_swap
      rw [← hg, hfix]; exact h2.1
  · -- `g` preserves perfect matchings
    intro M hM
    show g M ∈ _
    have hM := mem_PM_univ.mp hM
    apply mem_PM_univ.mpr
    by_cases h1 : b1 ∈ M ∧ b2 ∈ M
    · have hg : g M = swapMatch M u (bar u) v (bar v) := if_pos h1
      rw [hg]; exact (sd1 M hM h1.1 h1.2).isPM_swap
    by_cases h2 : m1 ∈ M ∧ m2 ∈ M
    · have hg : g M = swapMatch M u v (bar u) (bar v) := by simp only [g, if_neg h1, if_pos h2]
      rw [hg]; exact (sd2 M hM h2.1 h2.2).isPM_swap
    · have hg : g M = M := by simp only [g, if_neg h1, if_neg h2]
      rw [hg]; exact hM
  · -- `g` is an involution
    intro M hM
    have hM := mem_PM_univ.mp hM
    by_cases h1 : b1 ∈ M ∧ b2 ∈ M
    · have sd := sd1 M hM h1.1 h1.2
      have hg : g M = swapMatch M u (bar u) v (bar v) := if_pos h1
      have hn : ¬ (b1 ∈ g M ∧ b2 ∈ g M) := fun h' => sd.ab_not_mem_swap (hg ▸ h'.1)
      have hm : m1 ∈ g M ∧ m2 ∈ g M := hg ▸ ⟨mem_swap_ac, mem_swap_bd⟩
      change g (g M) = M
      rw [show g (g M) = swapMatch (g M) u v (bar u) (bar v) by
        simp only [g] at hn hm ⊢; rw [if_neg hn, if_pos hm]]
      rw [hg]; exact sd.swap_swap
    by_cases h2 : m1 ∈ M ∧ m2 ∈ M
    · have sd := sd2 M hM h2.1 h2.2
      have hg : g M = swapMatch M u v (bar u) (bar v) := by simp only [g, if_neg h1, if_pos h2]
      have hb : b1 ∈ g M ∧ b2 ∈ g M := hg ▸ ⟨mem_swap_ac, mem_swap_bd⟩
      change g (g M) = M
      rw [show g (g M) = swapMatch (g M) u (bar u) v (bar v) by
        simp only [g] at hb ⊢; rw [if_pos hb]]
      rw [hg]; exact sd.swap_swap
    · have hg : g M = M := by simp only [g, if_neg h1, if_neg h2]
      change g (g M) = M
      rw [hg, hg]

omit [DecidableEq V] [Fintype V] in
/-- **Lemma (Color Boundary).** A rung-aligned coloring that is not monochrome has an active
arrow: going around the ring, some rung colored `a` is followed by a rung colored `b`. -/
theorem exists_active_arrow {x : V → Fin 2} (hx : RungAligned bar x) (hm : Multicolor x) :
    ∃ v, x v = 0 ∧ x (σ v) = 1 := by
  haveI : NeZero K := ⟨by have := hL.two_le; omega⟩
  by_contra hno
  push_neg at hno
  have hstep : ∀ v, x v = 0 → x (σ v) = 0 := fun v hv => fin2_eq_zero (hno v hv)
  obtain ⟨u', v', hne⟩ := multicolor_iff_exists_ne.mp hm
  obtain ⟨u, hu⟩ : ∃ u, x u = 0 := by
    by_cases h : x u' = 0
    · exact ⟨u', h⟩
    · exact ⟨v', fin2_eq_zero (by rw [← fin2_eq_one h]; exact Ne.symm hne)⟩
  -- every rung from `rung u` onwards is colored `a`
  have hall : ∀ j : ℕ, ∀ w, rung w = rung u + j → x w = 0 := by
    intro j
    induction j with
    | zero =>
      intro w hw
      simp only [Nat.cast_zero, add_zero] at hw
      rcases hL.rung_eq w u hw with rfl | rfl
      · exact hu
      · rw [hx]; exact hu
    | succ j ih =>
      intro w hw
      obtain ⟨p, rfl, hp⟩ := hL.exists_pred (m := rung u + j) (by rw [hw]; push_cast; ring)
      exact hstep p (ih p hp)
  have h1 := hall (rung u' - rung u).val u' (by simp)
  have h2 := hall (rung v' - rung u).val v' (by simp)
  exact hne (h1.trans h2.symm)

/-- **Lemma (Rung Propagation).** If a perfect matching with non-zero product contains a rung,
the coloring is rung-aligned.

Proof: say `M` is *blocked* at `m` if it contains neither arrow leaving `R_m`. If `M` is blocked
at `m`, or contains both arrows leaving `R_m`, then `R_{m+1}` is aligned and the same holds at
`m + 1`; a rung of `M` gives a starting point, and we go around the ring. -/
theorem rungAligned_of_rung_mem {x : V → Fin 2} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatchingOn Finset.univ M)
    (hprod : matchProd (ladderGraph bar σ ε hL.bar_invol) x M ≠ 0)
    {v₀ : V} (hv₀ : s(v₀, bar v₀) ∈ M) : RungAligned bar x := by
  haveI : NeZero K := ⟨by have := hL.two_le; omega⟩
  -- an arrow in `M` is active: tail `a`, head `b`
  have arrow_col : ∀ p, s(p, σ p) ∈ M → x p = 0 ∧ x (σ p) = 1 := by
    intro p hp
    rcases partner_cases hL hprod hp with ⟨h, -⟩ | ⟨-, h1, h2⟩ | ⟨h, -, -⟩
    · exact absurd h (hL.sigma_ne_bar p)
    · exact ⟨h1, h2⟩
    · exact absurd h.symm (hL.sigma_sigma_ne p)
  -- a vertex matched along its rung is not matched along its arrow
  have rung_not_arrow : ∀ w, s(w, bar w) ∈ M → s(w, σ w) ∉ M :=
    fun w h1 h2 => hL.sigma_ne_bar w (partner_unique hM h2 h1)
  let Inv : ZMod K → Prop := fun m =>
    (∀ w, rung w = m → s(w, σ w) ∉ M) ∨ (∀ w, rung w = m → s(w, σ w) ∈ M)
  have step : ∀ m, Inv m → (∀ w, rung w = m + 1 → x (bar w) = x w) ∧ Inv (m + 1) := by
    intro m hInv
    rcases hInv with hblk | hout
    · -- blocked at `m`: each vertex of `R_{m+1}` uses its rung or its outgoing arrow
      have cases : ∀ w, rung w = m + 1 →
          (s(w, bar w) ∈ M ∧ x w = x (bar w)) ∨ (s(w, σ w) ∈ M ∧ x w = 0) := by
        intro w hw
        obtain ⟨p, hp⟩ := exists_partner hM w
        rcases partner_cases hL hprod hp with ⟨rfl, h⟩ | ⟨rfl, h, -⟩ | ⟨rfl, -, -⟩
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
        · exfalso
          rw [hL.rung_sigma] at hw
          exact hblk p (add_right_cancel hw) (by rw [Sym2.eq_swap]; exact hp)
      have hw_bar : ∀ w, rung w = m + 1 → rung (bar w) = m + 1 :=
        fun w hw => by rw [hL.rung_bar, hw]
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases cases w hw with ⟨-, h⟩ | ⟨hwa, h0⟩
        · exact h.symm
        · rcases cases (bar w) (hw_bar w hw) with ⟨hb, -⟩ | ⟨-, h0'⟩
          · rw [hL.bar_invol, Sym2.eq_swap] at hb
            exact absurd (partner_unique hM hwa hb) (hL.sigma_ne_bar w)
          · rw [h0, h0']
      · by_cases hex : ∃ w, rung w = m + 1 ∧ s(w, σ w) ∈ M
        · right
          obtain ⟨w, hw, hwa⟩ := hex
          intro w' hw'
          rcases hL.rung_eq w' w (hw'.trans hw.symm) with rfl | rfl
          · exact hwa
          · rcases cases (bar w) (hw_bar w hw) with ⟨hb, -⟩ | ⟨hb, -⟩
            · rw [hL.bar_invol, Sym2.eq_swap] at hb
              exact absurd (partner_unique hM hwa hb) (hL.sigma_ne_bar w)
            · exact hb
        · left
          push_neg at hex
          exact hex
    · -- both arrows leaving `R_m` are in `M`: `R_{m+1}` consists of heads, colored `b`
      have heads : ∀ w, rung w = m + 1 → ∃ p, σ p = w ∧ s(p, w) ∈ M ∧ x w = 1 := by
        intro w hw
        obtain ⟨p, rfl, hp⟩ := hL.exists_pred hw
        exact ⟨p, rfl, hout p hp, (arrow_col p (hout p hp)).2⟩
      refine ⟨?_, Or.inl ?_⟩
      · intro w hw
        obtain ⟨-, -, -, h1⟩ := heads w hw
        obtain ⟨-, -, -, h2⟩ := heads (bar w) (by rw [hL.rung_bar, hw])
        rw [h1, h2]
      · intro w hw hwa
        obtain ⟨p, rfl, hp, -⟩ := heads w hw
        rw [Sym2.eq_swap] at hp
        exact hL.sigma_sigma_ne p (partner_unique hM hwa hp)
  have init : Inv (rung v₀) := by
    left
    intro w hw
    apply rung_not_arrow
    rcases hL.rung_eq w v₀ hw with rfl | rfl
    · exact hv₀
    · rw [hL.bar_invol, Sym2.eq_swap]; exact hv₀
  have hall : ∀ j : ℕ, Inv (rung v₀ + j) := by
    intro j
    induction j with
    | zero => simpa using init
    | succ j ih =>
      have := (step _ ih).2
      rwa [show rung v₀ + (j : ZMod K) + 1 = rung v₀ + ((j + 1 : ℕ) : ZMod K) by
        push_cast; ring] at this
  intro w
  have hInv : Inv (rung w - 1) := by
    have := hall (rung w - 1 - rung v₀).val
    simpa using this
  exact (step _ hInv).1 w (by ring)

/-- **Theorem (Ladder Cancellation).** A multicolored ladder in which every perfect matching
with non-zero product forces rung alignment is monochromatic. Moreover, some multicolor coloring
has a perfect matching with non-zero product (all rungs), so the vanishing of `W(x)` there is a
genuine cancellation. -/
theorem ladder_cancellation [Nontrivial R] [Nonempty V]
    (hlock : RungLocking (ladderGraph bar σ ε hL.bar_invol) bar) :
    IsMonochromaticGraph (ladderGraph bar σ ε hL.bar_invol) ∧
      ∃ x : V → Fin 2, Multicolor x ∧ ∃ M, IsPerfectMatchingOn Finset.univ M ∧
        matchProd (ladderGraph bar σ ε hL.bar_invol) x M ≠ 0 := by
  set G := ladderGraph bar σ ε hL.bar_invol
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- monochrome: rung-aligned, and no arrow is active
    rintro x ⟨c, hc⟩
    apply rungAligned_W_eq_one hL (fun v => by rw [hc, hc])
    rintro v ⟨h1, h2⟩
    rw [hc] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  · -- multicolor: no non-zero matching, or rung-aligned with an active arrow
    intro x hx
    by_cases hex : ∃ M, IsPerfectMatchingOn Finset.univ M ∧ matchProd G x M ≠ 0
    · obtain ⟨M, hM, hprod⟩ := hex
      have hal := hlock x M hM hprod
      obtain ⟨u, hu, hσu⟩ := exists_active_arrow hL hal hx
      exact rungAligned_W_eq_zero hL hal hu hσu
    · push_neg at hex
      exact W_eq_zero_of_forall G x hex
  · -- non-triviality: color one rung `a` and everything else `b`
    obtain ⟨u⟩ := ‹Nonempty V›
    let x : V → Fin 2 := fun v => if v = u ∨ v = bar u then 0 else 1
    have hal : RungAligned bar x := by
      intro v
      have : (bar v = u ∨ bar v = bar u) ↔ (v = u ∨ v = bar u) := by
        constructor
        · rintro (h | h)
          · right; rw [← h, hL.bar_invol]
          · left; exact hL.bar_invol.injective h
        · rintro (rfl | rfl)
          · right; rfl
          · left; exact hL.bar_invol u
      simp only [x, this]
    refine ⟨x, ?_, involutionMatching bar, involutionMatching_isPM hL.bar_invol hL.bar_ne, ?_⟩
    · apply multicolor_iff_exists_ne.mpr
      refine ⟨u, σ u, ?_⟩
      simp only [x, true_or, if_true]
      rw [if_neg]
      · decide
      · rintro (h | h)
        · exact hL.sigma_ne_self u h
        · exact hL.sigma_ne_bar u h
    · rw [matchProd, Finset.prod_eq_one]
      · exact one_ne_zero
      · intro e he
        simp only [involutionMatching, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨v, rfl⟩ := he
        rw [evalEdge_mk, hal]
        exact ladder_w_rung hL v (x v)

/-- Corollary: it suffices that every perfect matching with non-zero product contains a rung. -/
theorem rungLocking_of_rung_mem
    (h : ∀ (x : V → Fin 2) (M : Finset (Sym2 V)), IsPerfectMatchingOn Finset.univ M →
      matchProd (ladderGraph bar σ ε hL.bar_invol) x M ≠ 0 → ∃ v, s(v, bar v) ∈ M) :
    RungLocking (ladderGraph bar σ ε hL.bar_invol) bar := by
  intro x M hM hprod
  obtain ⟨v, hv⟩ := h x M hM hprod
  exact rungAligned_of_rung_mem hL hM hprod hv

-- ------------------------------------------------------------
-- Perfect matchings without rungs
-- ------------------------------------------------------------

/-- In a non-zero perfect matching without rungs, every vertex uses exactly one of its two
arrows, so along the arrows they alternate; a vertex is colored `a` exactly when it uses its
outgoing arrow. -/
lemma noRung_arrow {x : V → Fin 2} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatchingOn Finset.univ M)
    (hprod : matchProd (ladderGraph bar σ ε hL.bar_invol) x M ≠ 0)
    (hno : ∀ v, s(v, bar v) ∉ M) (v : V) :
    (x v = 0 ↔ s(v, σ v) ∈ M) ∧ (s(σ v, σ (σ v)) ∈ M ↔ s(v, σ v) ∉ M) := by
  constructor
  · obtain ⟨p, hp⟩ := exists_partner hM v
    rcases partner_cases hL hprod hp with ⟨rfl, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩
    · exact absurd hp (hno v)
    · exact ⟨fun _ => hp, fun _ => h⟩
    · rw [h]
      refine ⟨fun h' => absurd h' (by decide), fun hv => ?_⟩
      exact absurd (partner_unique hM hp hv).symm (hL.sigma_sigma_ne p)
  · obtain ⟨q, hq⟩ := exists_partner hM (σ v)
    rcases partner_cases hL hprod hq with ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨h, -, -⟩
    · exact absurd hq (hno (σ v))
    · refine ⟨fun _ hv => ?_, fun _ => hq⟩
      rw [Sym2.eq_swap] at hv
      exact hL.sigma_sigma_ne v (partner_unique hM hq hv)
    · have hqv : q = v := (hL.sigma_bij.1 h).symm
      rw [hqv] at hq
      exact ⟨fun h' _ => hL.sigma_sigma_ne v (partner_unique hM h' hq),
        fun h' => absurd (by rw [Sym2.eq_swap]; exact hq) h'⟩

lemma noRung_iterate {x : V → Fin 2} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatchingOn Finset.univ M)
    (hprod : matchProd (ladderGraph bar σ ε hL.bar_invol) x M ≠ 0)
    (hno : ∀ v, s(v, bar v) ∉ M) (v : V) (j : ℕ) :
    (s(σ^[2 * j] v, σ (σ^[2 * j] v)) ∈ M ↔ s(v, σ v) ∈ M) ∧
      (s(σ^[2 * j + 1] v, σ (σ^[2 * j + 1] v)) ∈ M ↔ s(v, σ v) ∉ M) := by
  have alt := fun w => (noRung_arrow hL hM hprod hno w).2
  induction j with
  | zero => simpa using alt v
  | succ j ih =>
    have e1 : σ^[2 * (j + 1)] v = σ (σ^[2 * j + 1] v) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply']
    have e2 : σ^[2 * (j + 1) + 1] v = σ (σ (σ^[2 * j + 1] v)) := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
    rw [e1, e2, alt, ih.2, alt, alt, ih.2]
    tauto

/-- **`|V| = 4k + 2` step.** If the arrows form cycles of odd length `K` (`σ^K = id`), every
non-zero perfect matching contains a rung: without rungs the arrows of a matching would have to
alternate around an odd cycle. -/
theorem rung_mem_of_odd_cycles [Nonempty V] {k : ℕ} (hK : K = 2 * k + 1)
    (hcyc : ∀ v, σ^[K] v = v) (x : V → Fin 2) (M : Finset (Sym2 V))
    (hM : IsPerfectMatchingOn Finset.univ M)
    (hprod : matchProd (ladderGraph bar σ ε hL.bar_invol) x M ≠ 0) :
    ∃ v, s(v, bar v) ∈ M := by
  by_contra hno
  push_neg at hno
  obtain ⟨v⟩ := ‹Nonempty V›
  have := (noRung_iterate hL hM hprod hno v k).2
  rw [← hK, hcyc] at this
  tauto

/-- **`|V| = 4k` step.** If the arrows form one cycle on which every vertex's mirror is
`K = 2k` steps ahead (`σ^K = bar`), every non-zero perfect matching forces rung alignment:
with a rung use Rung Propagation, and without one the colors alternate along the cycle. -/
theorem rungLocking_of_hamiltonian {k : ℕ} (hK : K = 2 * k)
    (hcyc : ∀ v, σ^[K] v = bar v) :
    RungLocking (ladderGraph bar σ ε hL.bar_invol) bar := by
  intro x M hM hprod
  by_cases hrung : ∃ v, s(v, bar v) ∈ M
  · obtain ⟨v, hv⟩ := hrung
    exact rungAligned_of_rung_mem hL hM hprod hv
  · push_neg at hrung
    intro v
    have h1 := (noRung_iterate hL hM hprod hrung v k).1
    rw [← hK, hcyc] at h1
    apply fin2_eq_of_iff
    rw [(noRung_arrow hL hM hprod hrung (bar v)).1, (noRung_arrow hL hM hprod hrung v).1]
    exact h1

end Ladder

omit [DecidableEq V] [Fintype V] in
/-- Ladder axioms transport along a relabeling of the vertices. -/
lemma IsMulticoloredLadder.conj {V' : Type*} {K : ℕ} {rung : V' → ZMod K} {bar σ : V' → V'}
    {ε : V' → R} (hL : IsMulticoloredLadder K rung bar σ ε) (e : V ≃ V') :
    IsMulticoloredLadder K (fun v => rung (e v)) (fun v => e.symm (bar (e v)))
      (fun v => e.symm (σ (e v))) (fun v => ε (e v)) where
  two_le := hL.two_le
  bar_invol := conj_involutive e hL.bar_invol
  bar_ne := conj_ne e hL.bar_ne
  rung_bar := by intro v; simp [hL.rung_bar]
  rung_eq := by
    intro u v h
    rcases hL.rung_eq (e u) (e v) h with h' | h'
    · left; exact e.injective h'
    · right; rw [← h', Equiv.symm_apply_apply]
  sigma_bij := e.symm.bijective.comp (hL.sigma_bij.comp e.bijective)
  rung_sigma := by intro v; simp [hL.rung_sigma]
  sigma_bar := by intro v; simp [hL.sigma_bar]
  sigma_sigma_ne := by
    intro v h
    apply hL.sigma_sigma_ne (e v)
    have := congrArg e h
    simpa using this
  sign := by intro v; simpa using hL.sign (e v)

omit [DecidableEq V] [Fintype V] in
lemma iterate_conj {V' : Type*} (e : V ≃ V') (f : V' → V') (j : ℕ) (v : V) :
    (fun v => e.symm (f (e v)))^[j] v = e.symm (f^[j] (e v)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp

-- ============================================================
-- The two families on `ZMod K × ZMod 2` (vertex `(m, s)` is `2m + s`)
-- ============================================================

section Families

variable (K : ℕ)

/-- The mirror `ℓ_m = 2m ↔ r_m = 2m + 1`. -/
def pairBar (v : ZMod K × ZMod 2) : ZMod K × ZMod 2 := (v.1, v.2 + 1)

/-- The straight ladder (`|V| = 4k + 2`): arrows `2m → 2m + 2` and `2m + 1 → 2m + 3`. -/
def straightSigma (v : ZMod K × ZMod 2) : ZMod K × ZMod 2 := (v.1 + 1, v.2)

/-- The twisted ladder (`|V| = 4k`): as `straightSigma`, but the arrows leaving rung `0` cross
over: `0 → 3` and `1 → 2`. -/
def twistSigma (v : ZMod K × ZMod 2) : ZMod K × ZMod 2 :=
  (v.1 + 1, if v.1 = 0 then v.2 + 1 else v.2)

/-- Left tails get weight `1`, right tails get weight `-1`. -/
def pairEps (R : Type*) [CommRing R] (v : ZMod K × ZMod 2) : R := if v.2 = 0 then 1 else -1

lemma zmod2_add_one_add_one (s : ZMod 2) : s + 1 + 1 = s := by revert s; decide

lemma zmod2_eq_or_eq_add_one (s t : ZMod 2) : s = t ∨ s = t + 1 := by revert s t; decide

lemma pairBar_involutive : Function.Involutive (pairBar K) := by
  rintro ⟨m, s⟩; simp [pairBar, zmod2_add_one_add_one]

lemma pairBar_ne (v : ZMod K × ZMod 2) : pairBar K v ≠ v := by
  simp [pairBar, Prod.ext_iff]

lemma pairEps_sign (v : ZMod K × ZMod 2) : pairEps K R v * pairEps K R (pairBar K v) = -1 := by
  obtain ⟨m, s⟩ := v
  rcases ExistsC2.zmod2_cases s with rfl | rfl <;>
    simp [pairEps, pairBar, show (1 + 1 : ZMod 2) = 0 from rfl]

lemma pair_rung_eq (u v : ZMod K × ZMod 2) (h : u.1 = v.1) : u = v ∨ u = pairBar K v := by
  obtain ⟨m, s⟩ := u
  obtain ⟨m', s'⟩ := v
  simp only at h
  subst h
  rcases zmod2_eq_or_eq_add_one s s' with rfl | rfl
  · left; rfl
  · right; rfl

/-- Iterating a "shift" `ρ (m, s) = (m + 1, s + t m)`. -/
lemma iterate_shift {t : ZMod K → ZMod 2} {ρ : ZMod K × ZMod 2 → ZMod K × ZMod 2}
    (hρ : ∀ m s, ρ (m, s) = (m + 1, s + t m)) (j : ℕ) (m : ZMod K) (s : ZMod 2) :
    ρ^[j] (m, s) = (m + j, s + ∑ i ∈ Finset.range j, t (m + i)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hρ, Finset.sum_range_succ]
    simp only [Nat.cast_succ, Prod.mk.injEq]
    constructor <;> ring

/-- A full revolution sums `t` over all of `ZMod K`. -/
lemma sum_range_shift [NeZero K] (t : ZMod K → ZMod 2) (m : ZMod K) :
    ∑ i ∈ Finset.range K, t (m + i) = ∑ z, t z := by
  apply Finset.sum_nbij' (fun i : ℕ => m + (i : ZMod K)) (fun z => (z - m).val)
  · intros; exact Finset.mem_univ _
  · intro z _; exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro i hi
    simp only [add_sub_cancel_left, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (Finset.mem_range.mp hi)
  · intro z _; simp
  · intros; rfl

/-- The straight ladder: two arrow cycles (left and right) of length `K`. -/
lemma straight_iterate_K (v : ZMod K × ZMod 2) : (straightSigma K)^[K] v = v := by
  obtain ⟨m, s⟩ := v
  rw [iterate_shift K (t := fun _ => 0) (fun m s => by simp [straightSigma])]
  simp

/-- The twisted ladder: one arrow cycle, the mirror being `K` steps ahead. -/
lemma twist_iterate_K [NeZero K] (v : ZMod K × ZMod 2) :
    (twistSigma K)^[K] v = pairBar K v := by
  obtain ⟨m, s⟩ := v
  rw [iterate_shift K (t := fun m => if m = 0 then 1 else 0)
    (fun m s => by simp only [twistSigma]; split_ifs <;> simp)]
  have hsum := sum_range_shift K (fun z : ZMod K => if z = 0 then (1 : ZMod 2) else 0) m
  simp only at hsum
  rw [hsum]
  simp [pairBar]

/-- The straight ladder is a multicolored ladder (`K ≥ 3`). -/
theorem straight_isLadder (hK : 3 ≤ K) :
    IsMulticoloredLadder K Prod.fst (pairBar K) (straightSigma K) (pairEps K R) where
  two_le := by omega
  bar_invol := pairBar_involutive K
  bar_ne := pairBar_ne K
  rung_bar _ := rfl
  rung_eq := pair_rung_eq K
  sigma_bij := by
    constructor
    · rintro ⟨m, s⟩ ⟨m', s'⟩ h
      simp only [straightSigma, Prod.mk.injEq, add_left_inj] at h
      rw [h.1, h.2]
    · rintro ⟨m, s⟩
      exact ⟨(m - 1, s), by simp [straightSigma]⟩
  rung_sigma _ := rfl
  sigma_bar _ := rfl
  sigma_sigma_ne := by
    rintro ⟨m, s⟩ h
    simp only [straightSigma, Prod.mk.injEq, add_assoc, add_eq_left] at h
    exact zmod_two_ne_zero hK (by rw [← h.1]; norm_num)
  sign := pairEps_sign K

/-- The twisted ladder is a multicolored ladder (`K ≥ 2`). -/
theorem twist_isLadder (hK : 2 ≤ K) :
    IsMulticoloredLadder K Prod.fst (pairBar K) (twistSigma K) (pairEps K R) where
  two_le := hK
  bar_invol := pairBar_involutive K
  bar_ne := pairBar_ne K
  rung_bar _ := rfl
  rung_eq := pair_rung_eq K
  sigma_bij := by
    constructor
    · rintro ⟨m, s⟩ ⟨m', s'⟩ h
      simp only [twistSigma, Prod.mk.injEq, add_left_inj] at h
      obtain ⟨rfl, h⟩ := h
      split_ifs at h
      · rw [add_left_inj] at h; rw [h]
      · rw [h]
    · rintro ⟨m, s⟩
      refine ⟨(m - 1, if m - 1 = 0 then s + 1 else s), ?_⟩
      simp only [twistSigma, sub_add_cancel, Prod.mk.injEq, true_and]
      split_ifs <;> simp [zmod2_add_one_add_one]
  rung_sigma _ := rfl
  sigma_bar := by
    rintro ⟨m, s⟩
    simp only [twistSigma, pairBar]
    split_ifs <;> rfl
  sigma_sigma_ne := by
    -- for `K ≥ 3` the rung moves by 2; for `K = 2`, `σ ∘ σ` is the mirror
    rintro ⟨m, s⟩ h
    by_cases hK3 : 3 ≤ K
    · simp only [twistSigma, Prod.mk.injEq, add_assoc, add_eq_left] at h
      exact zmod_two_ne_zero hK3 (by rw [← h.1]; norm_num)
    · obtain rfl : K = 2 := by omega
      have := twist_iterate_K 2 (m, s)
      rw [show (twistSigma 2)^[2] (m, s) = twistSigma 2 (twistSigma 2 (m, s)) from rfl] at this
      rw [this] at h
      exact pairBar_ne 2 _ h
  sign := pairEps_sign K

end Families

-- ============================================================
-- Existence on `Fin n`
-- ============================================================

/-- A ladder on `ZMod K × ZMod 2` transported to `Fin (2 * K)`, with vertex `2m + s`
identified with `(m, s)`. -/
def finLadderGraph (R : Type*) [CommRing R] (K : ℕ) [NeZero K]
    (σ : ZMod K × ZMod 2 → ZMod K × ZMod 2) : VCGraph (Fin (2 * K)) (Fin 2) R :=
  ladderGraph (fun v => (finPairEquiv K).symm (pairBar K (finPairEquiv K v)))
    (fun v => (finPairEquiv K).symm (σ (finPairEquiv K v)))
    (fun v => pairEps K R (finPairEquiv K v))
    (conj_involutive _ (pairBar_involutive K))

/-- **Lemma (Existence for `|V| = 4k + 2`).** -/
theorem exists_monochromatic_4k2 (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : VCGraph (Fin (4 * k + 2)) (Fin 2) R, IsMonochromaticGraph G ∧
      ∃ x : Fin (4 * k + 2) → Fin 2, Multicolor x ∧ ∃ M, IsPerfectMatchingOn Finset.univ M ∧
        matchProd G x M ≠ 0 := by
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring]
  set K := 2 * k + 1
  let e := finPairEquiv K
  haveI : Nonempty (Fin (2 * K)) := ⟨⟨0, by omega⟩⟩
  have hL := (straight_isLadder (R := R) K (by omega)).conj e
  refine ⟨finLadderGraph R K (straightSigma K), ladder_cancellation hL ?_⟩
  apply rungLocking_of_rung_mem hL
  apply rung_mem_of_odd_cycles hL rfl
  intro v
  rw [iterate_conj, straight_iterate_K, Equiv.symm_apply_apply]

/-- **Lemma (Existence for `|V| = 4k`).** -/
theorem exists_monochromatic_4k (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : VCGraph (Fin (4 * k)) (Fin 2) R, IsMonochromaticGraph G ∧
      ∃ x : Fin (4 * k) → Fin 2, Multicolor x ∧ ∃ M, IsPerfectMatchingOn Finset.univ M ∧
        matchProd G x M ≠ 0 := by
  rw [show 4 * k = 2 * (2 * k) by ring]
  set K := 2 * k
  haveI : NeZero K := ⟨by omega⟩
  let e := finPairEquiv K
  haveI : Nonempty (Fin (2 * K)) := ⟨⟨0, by omega⟩⟩
  have hL := (twist_isLadder (R := R) K (by omega)).conj e
  refine ⟨finLadderGraph R K (twistSigma K), ladder_cancellation hL ?_⟩
  apply rungLocking_of_hamiltonian hL rfl
  intro v
  rw [iterate_conj, twist_iterate_K]

/-- **Existence of non-trivial `|C| = 2` monochromatic graphs.** For every even `n ≥ 4` there is a
monochromatic graph on `n` vertices with two colors in which some multicolor coloring has a
perfect matching of non-zero weight (so the amplitude vanishes by genuine cancellation). -/
theorem exists_nontrivial_monochromatic_C2 (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : Even n) (h4 : 4 ≤ n) :
    ∃ G : VCGraph (Fin n) (Fin 2) R, IsMonochromaticGraph G ∧
      ∃ x : Fin n → Fin 2, Multicolor x ∧ ∃ M, IsPerfectMatchingOn Finset.univ M ∧
        matchProd G x M ≠ 0 := by
  obtain ⟨j, rfl⟩ := hn
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k + (k + k) = 4 * k by ring]
    exact exists_monochromatic_4k R k (by omega)
  · rw [show 2 * k + 1 + (2 * k + 1) = 4 * k + 2 by ring]
    exact exists_monochromatic_4k2 R k (by omega)

end ExistsMultiEdgeC2
