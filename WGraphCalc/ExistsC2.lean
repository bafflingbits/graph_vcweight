import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import WGraphCalc.Basic

/-!
# Existence of Trivial `|C| = 2` Monochromatic Graphs

Formalizes the first part of the section
"Existence of Non-Trivial `|C| = 2` Monochromatic Graphs" of `docs/nsyz_ksep.tex`:

* **Lemma (Existence of Trivial `|C|=2` Monochromatic Graphs).**
  For any even `|V| ≥ 4` and `|C| = 2`, a monochromatic graph exists
  (`exists_monochromatic_C2`).

The construction is the Hamiltonian cycle whose edges alternate between the two
monochrome colors: `w(2m, 2m+1, a, a) = 1` and `w(2m+1, 2m+2, b, b) = 1`.
We formalize it slightly more abstractly: given, for each color `c`, a fixed-point-free
involution `p c : V → V` (the perfect matching of color-`c` edges) such that the union of the
matchings is connected, the graph with `w(u, v, c, c) = 1` iff `v = p c u` (and all other
weights `0`) is monochromatic (`cycleGraph_isMonochromatic`). The alternating Hamiltonian
cycle is the instance with `V = ZMod K × ZMod 2` (vertex `(m, s)` playing the role of
`2m + s`), transported to `Fin n`.

The first part of the file collects general tools about perfect matchings that are also used in
`WGraphCalc.ExistsMultiEdgeC2`.
-/

open Finset Sym2
open scoped BigOperators

namespace C2Matching

variable {V C R : Type*} [CommRing R]

-- ============================================================
-- General tools on perfect matchings of the full vertex set
-- ============================================================

/-- The product of edge weights of a matching. -/
def matchProd (G : VCGraph V C R) (x : V → C) (M : Finset (Sym2 V)) : R :=
  ∏ e ∈ M, evalEdge G x e

lemma W_univ_eq [DecidableEq V] [Fintype V] (G : VCGraph V C R) (x : V → C) :
    W G Finset.univ x = ∑ M ∈ PM Finset.univ, matchProd G x M := rfl

lemma mem_PM_univ [DecidableEq V] [Fintype V] {M : Finset (Sym2 V)} :
    M ∈ PM (Finset.univ : Finset V) ↔ IsPerfectMatchingOn Finset.univ M := by
  simp [PM]

@[simp] lemma evalEdge_mk (G : VCGraph V C R) (x : V → C) (u v : V) :
    evalEdge G x s(u, v) = G.w u v (x u) (x v) := rfl

/-- Every edge of a matching with non-zero product has non-zero weight. -/
lemma edge_ne_zero_of_prod_ne_zero {G : VCGraph V C R} {x : V → C} {M : Finset (Sym2 V)}
    (hM : matchProd G x M ≠ 0) {u v : V} (huv : s(u, v) ∈ M) : G.w u v (x u) (x v) ≠ 0 := by
  intro h
  apply hM
  exact Finset.prod_eq_zero huv (by simpa using h)

/-- In a perfect matching of `univ`, every vertex has a partner. -/
lemma exists_partner [Fintype V] {M : Finset (Sym2 V)} (hM : IsPerfectMatchingOn Finset.univ M) (z : V) :
    ∃ p, s(z, p) ∈ M := by
  obtain ⟨e, ⟨he, hz⟩, _⟩ := hM.1 z (Finset.mem_univ z)
  obtain ⟨p, rfl⟩ := Sym2.mem_iff_exists.mp hz
  exact ⟨p, he⟩

/-- In a perfect matching of `univ`, the partner of a vertex is unique. -/
lemma partner_unique [Fintype V] {M : Finset (Sym2 V)} (hM : IsPerfectMatchingOn Finset.univ M) {z p q : V}
    (hp : s(z, p) ∈ M) (hq : s(z, q) ∈ M) : p = q := by
  obtain ⟨e, _, he⟩ := hM.1 z (Finset.mem_univ z)
  have h1 := he _ ⟨hp, Sym2.mem_mk_left z p⟩
  have h2 := he _ ⟨hq, Sym2.mem_mk_left z q⟩
  exact Sym2.congr_right.mp (h1.trans h2.symm)

/-- In a perfect matching, an edge is not a loop. -/
lemma ne_of_mem [Fintype V] {M : Finset (Sym2 V)} (hM : IsPerfectMatchingOn Finset.univ M) {u v : V}
    (h : s(u, v) ∈ M) : u ≠ v := by
  intro huv
  subst huv
  exact hM.2.2 _ h (Sym2.mk_isDiag_iff.mpr rfl)

/-- The perfect matching `{ {v, f v} }` associated with a fixed-point-free involution `f`. -/
def involutionMatching [DecidableEq V] [Fintype V] (f : V → V) : Finset (Sym2 V) :=
  Finset.univ.image fun v => s(v, f v)

lemma mem_involutionMatching [DecidableEq V] [Fintype V] {f : V → V} (hf : Function.Involutive f) {u v : V} :
    s(u, v) ∈ involutionMatching f ↔ v = f u := by
  simp only [involutionMatching, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw⟩
    rcases Sym2.eq_iff.mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hf w).symm
  · rintro rfl
    exact ⟨u, rfl⟩

lemma involutionMatching_isPM [DecidableEq V] [Fintype V] {f : V → V} (hf : Function.Involutive f) (hne : ∀ v, f v ≠ v) :
    IsPerfectMatchingOn Finset.univ (involutionMatching f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    refine ⟨s(z, f z), ⟨(mem_involutionMatching hf).mpr rfl, Sym2.mem_mk_left _ _⟩, ?_⟩
    rintro e ⟨he, hz⟩
    obtain ⟨p, rfl⟩ := Sym2.mem_iff_exists.mp hz
    rw [(mem_involutionMatching hf).mp he]
  · intro _ _ _ _
    exact Finset.mem_univ _
  · intro e he
    simp only [involutionMatching, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨v, rfl⟩ := he
    rw [Sym2.mk_isDiag_iff]
    exact (hne v).symm

/-- A perfect matching containing every edge `{v, f v}` is the involution matching of `f`. -/
lemma eq_involutionMatching [DecidableEq V] [Fintype V] {f : V → V} (hf : Function.Involutive f)
    {M : Finset (Sym2 V)} (hM : IsPerfectMatchingOn Finset.univ M)
    (h : ∀ v, s(v, f v) ∈ M) : M = involutionMatching f := by
  ext e
  induction e using Sym2.inductionOn with
  | hf u v =>
    rw [mem_involutionMatching hf]
    constructor
    · intro he
      exact partner_unique hM he (h u)
    · rintro rfl
      exact h u

/-- If at most one perfect matching `M₀` has non-zero product, then `W = matchProd M₀`. -/
lemma W_eq_of_unique [DecidableEq V] [Fintype V] (G : VCGraph V C R) (x : V → C) {M₀ : Finset (Sym2 V)}
    (hM₀ : IsPerfectMatchingOn Finset.univ M₀)
    (h : ∀ M, IsPerfectMatchingOn Finset.univ M → matchProd G x M ≠ 0 → M = M₀) :
    W G Finset.univ x = matchProd G x M₀ := by
  rw [W_univ_eq]
  apply Finset.sum_eq_single_of_mem _ (mem_PM_univ.mpr hM₀)
  intro M hM hne
  by_contra hz
  exact hne (h M (mem_PM_univ.mp hM) hz)

/-- If no perfect matching has non-zero product, then `W = 0`. -/
lemma W_eq_zero_of_forall [DecidableEq V] [Fintype V] (G : VCGraph V C R) (x : V → C)
    (h : ∀ M, IsPerfectMatchingOn Finset.univ M → matchProd G x M = 0) :
    W G Finset.univ x = 0 := by
  rw [W_univ_eq]
  exact Finset.sum_eq_zero fun M hM => h M (mem_PM_univ.mp hM)

/-- Monochrome colorings on a two-color set: `x` is multicolor iff two vertices differ. -/
lemma multicolor_iff_exists_ne [Nonempty C] {x : V → C} :
    Multicolor x ↔ ∃ u v, x u ≠ x v := by
  unfold Multicolor Monochrome
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    by_cases hV : Nonempty V
    · obtain ⟨u⟩ := hV
      exact h ⟨x u, fun v => hc v u⟩
    · exact h ⟨Classical.arbitrary C, fun v => (hV ⟨v⟩).elim⟩
  · rintro ⟨u, v, huv⟩ ⟨c, hc⟩
    exact huv ((hc u).trans (hc v).symm)

/-- In `Fin 2`, two colors different from a third one coincide. -/
lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (ha : a ≠ c) (hb : b ≠ a) : b = c := by
  revert a b c; decide

/-! ### Relabeling helpers -/

/-- Conjugating an involution by an equivalence gives an involution. -/
lemma conj_involutive {V' : Type*} (e : V ≃ V') {f : V' → V'} (hf : Function.Involutive f) :
    Function.Involutive (fun v => e.symm (f (e v))) := by
  intro v
  simp [hf (e v)]

lemma conj_ne {V' : Type*} (e : V ≃ V') {f : V' → V'} (hf : ∀ v, f v ≠ v) (v : V) :
    e.symm (f (e v)) ≠ v := by
  intro h
  have := congrArg e h
  rw [Equiv.apply_symm_apply] at this
  exact hf _ this

/-- `Fin (2 * K) ≃ ZMod K × ZMod 2`, sending the vertex `2m + s` to `(m, s)`. -/
def finPairEquiv (K : ℕ) [NeZero K] : Fin (2 * K) ≃ ZMod K × ZMod 2 :=
  (finCongr (Nat.mul_comm 2 K)).trans <|
    finProdFinEquiv.symm.trans <|
      Equiv.prodCongr (ZMod.finEquiv K).toEquiv (ZMod.finEquiv 2).toEquiv

end C2Matching

-- ============================================================
-- The two-matching ("alternating cycle") construction
-- ============================================================

namespace ExistsC2

open C2Matching

variable {V R : Type*} [CommRing R] [DecidableEq V]

/-- Given one perfect matching `p c` (as an involution) for each color `c`, the graph whose only
non-zero weights are `w(u, p c u, c, c) = 1`. -/
def cycleGraph (p : Fin 2 → V → V) (hp : ∀ c, Function.Involutive (p c)) :
    VCGraph V (Fin 2) R where
  w u v c d := if c = d ∧ v = p c u then 1 else 0
  symm u v c d := by
    by_cases hcd : c = d
    · subst hcd
      have : v = p c u ↔ u = p c v :=
        ⟨fun h => by rw [h, hp c u], fun h => by rw [h, hp c v]⟩
      simp [this]
    · simp [hcd, Ne.symm hcd]

section

variable (p : Fin 2 → V → V) (hp : ∀ c, Function.Involutive (p c))

lemma cycleGraph_w_ne_zero {u v : V} {c d : Fin 2}
    (h : (cycleGraph (R := R) p hp).w u v c d ≠ 0) : c = d ∧ v = p c u := by
  by_contra hc
  exact h (if_neg hc)

lemma cycleGraph_w_self (u : V) (c : Fin 2) :
    (cycleGraph (R := R) p hp).w u (p c u) c c = 1 :=
  if_pos ⟨rfl, rfl⟩

/-- **Monochromatic Hamiltonian-cycle graphs.** If every `p c` is a fixed-point-free involution
and the union of the matchings is connected, the graph `cycleGraph p` is monochromatic. -/
theorem cycleGraph_isMonochromatic [Fintype V]
    (hne : ∀ c v, p c v ≠ v)
    (hconn : ∀ P : V → Prop, (∀ c v, P v → P (p c v)) → ∀ u v, P u → P v) :
    IsMonochromaticGraph (cycleGraph (R := R) p hp) := by
  set G := cycleGraph (R := R) p hp
  -- Matchings with non-zero product only use edges `{v, p (x v) v}` with `x` constant on them.
  have key : ∀ (x : V → Fin 2) M, IsPerfectMatchingOn Finset.univ M → matchProd G x M ≠ 0 →
      ∀ v, s(v, p (x v) v) ∈ M ∧ x (p (x v) v) = x v := by
    intro x M hM hprod v
    obtain ⟨q, hq⟩ := exists_partner hM v
    obtain ⟨hc, rfl⟩ := cycleGraph_w_ne_zero p hp (edge_ne_zero_of_prod_ne_zero hprod hq)
    exact ⟨hq, hc.symm⟩
  constructor
  · rintro x ⟨c, hc⟩
    have hx : x = fun _ => c := funext hc
    subst hx
    rw [W_eq_of_unique G _ (involutionMatching_isPM (hp c) (hne c))]
    · apply Finset.prod_eq_one
      intro e he
      simp only [involutionMatching, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨v, rfl⟩ := he
      exact cycleGraph_w_self p hp v c
    · intro M hM hprod
      exact eq_involutionMatching (hp c) hM fun v => (key _ M hM hprod v).1
  · intro x hx
    apply W_eq_zero_of_forall
    intro M hM
    by_contra hprod
    obtain ⟨u, v, huv⟩ := multicolor_iff_exists_ne.mp hx
    -- `x` is constant along every color matching, hence constant by connectivity.
    have hstep : ∀ c w, x (p c w) = x w := by
      intro c w
      by_cases hcw : x w = c
      · subst hcw; exact (key x M hM hprod w).2
      · by_contra hne'
        have h1 := (key x M hM hprod (p c w)).2
        have hxc : x (p c w) = c := fin2_eq_of_ne_of_ne hcw hne'
        rw [hxc, hp c w] at h1
        exact hcw h1
    exact huv (hconn (fun w => x w = x u) (fun c w hw => (hstep c w).trans hw) u v rfl).symm

end

-- ============================================================
-- The alternating Hamiltonian cycle on `ZMod K × ZMod 2`
-- ============================================================

/-- The color-`a` (`= 0`) matching `{2m, 2m+1}` and the color-`b` (`= 1`) matching
`{2m+1, 2m+2}`, with vertex `(m, s)` standing for `2m + s`. -/
def hamPartner (K : ℕ) : Fin 2 → ZMod K × ZMod 2 → ZMod K × ZMod 2
  | 0, v => (v.1, v.2 + 1)
  | 1, v => if v.2 = 0 then (v.1 - 1, 1) else (v.1 + 1, 0)

lemma zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  fin_cases s <;> simp

lemma hamPartner_involutive (K : ℕ) (c : Fin 2) : Function.Involutive (hamPartner K c) := by
  rintro ⟨m, s⟩
  fin_cases c
  · simp only [hamPartner]
    ext
    · rfl
    · simp only; ring_nf; rw [show (2 : ZMod 2) = 0 from rfl]; ring
  · rcases zmod2_cases s with rfl | rfl <;> simp [hamPartner]

lemma hamPartner_ne (K : ℕ) (c : Fin 2) (v : ZMod K × ZMod 2) : hamPartner K c v ≠ v := by
  obtain ⟨m, s⟩ := v
  fin_cases c
  · simp [hamPartner, Prod.ext_iff]
  · rcases zmod2_cases s with rfl | rfl <;> simp [hamPartner, Prod.ext_iff]

lemma hamPartner_conn (K : ℕ) [NeZero K] (P : ZMod K × ZMod 2 → Prop)
    (hP : ∀ c v, P v → P (hamPartner K c v)) (u v : ZMod K × ZMod 2) (hu : P u) : P v := by
  -- moving one step along the cycle: `(m, 0) → (m, 1) → (m + 1, 0)`
  have hside : ∀ m, P (m, 0) ↔ P (m, 1) := by
    intro m
    constructor
    · intro h; simpa [hamPartner] using hP 0 _ h
    · intro h; simpa [hamPartner, show (1 + 1 : ZMod 2) = 0 from rfl] using hP 0 _ h
  have hnext : ∀ m, P (m, 0) → P (m + 1, 0) := by
    intro m h
    simpa [hamPartner] using hP 1 _ ((hside m).mp h)
  have hiter : ∀ m (j : ℕ), P (m, 0) → P (m + j, 0) := by
    intro m j h
    induction j with
    | zero => simpa using h
    | succ j ih => simpa [add_assoc] using hnext _ ih
  have h0 : P (u.1, 0) := by
    obtain ⟨m, s⟩ := u
    rcases zmod2_cases s with rfl | rfl
    · exact hu
    · exact (hside m).mpr hu
  have h1 : P (v.1, 0) := by
    have := hiter u.1 (v.1 - u.1).val h0
    simpa using this
  obtain ⟨m, s⟩ := v
  rcases zmod2_cases s with rfl | rfl
  · exact h1
  · exact (hside m).mp h1

/-- Transport of the alternating cycle to `Fin (2 * K)`: vertex `2m + s` is `(m, s)`. -/
def finHamPartner (K : ℕ) [NeZero K] (c : Fin 2) (v : Fin (2 * K)) : Fin (2 * K) :=
  (finPairEquiv K).symm (hamPartner K c (finPairEquiv K v))

/-- **Lemma (Existence of Trivial `|C|=2` Monochromatic Graphs).**
For every even `n` (in particular every even `n ≥ 4`) there is a monochromatic graph on `n`
vertices with two colors, over any non-trivial commutative ring. -/
theorem exists_monochromatic_C2 (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) (hn : Even n) (hpos : 0 < n) :
    ∃ G : VCGraph (Fin n) (Fin 2) R, IsMonochromaticGraph G := by
  obtain ⟨K, rfl⟩ := hn
  rw [← two_mul] at hpos ⊢
  haveI : NeZero K := ⟨by omega⟩
  let e := finPairEquiv K
  have hp : ∀ c, Function.Involutive (finHamPartner K c) :=
    fun c => conj_involutive e (hamPartner_involutive K c)
  refine ⟨cycleGraph (finHamPartner K) hp, cycleGraph_isMonochromatic _ hp ?_ ?_⟩
  · exact fun c v => conj_ne e (hamPartner_ne K c) v
  · intro P hP u v hu
    have := hamPartner_conn K (fun y => P (e.symm y))
      (fun c y hy => by
        have := hP c (e.symm y) hy
        simpa [finHamPartner, e] using this)
      (e u) (e v) (by simpa using hu)
    simpa using this

end ExistsC2
