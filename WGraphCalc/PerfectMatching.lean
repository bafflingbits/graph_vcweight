import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Replace
import WGraphCalc.Basic

/-!
# Perfect Matching Sum Decomposition

Proves that sums over perfect matchings can be decomposed by choosing the
partner of a distinguished element.

`sum_perfectMatchings_eq`: For any element `r ∈ U` and function `f` on perfect matchings,
  `∑ M ∈ PM U, f M = ∑ v ∈ U.erase r, ∑ M' ∈ PM ((U.erase r).erase v), f (insert s(r, v) M')`
-/

namespace PerfectMatchingSum

open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

@[simp] lemma mem_PM {M : Finset (Sym2 V)} {V : Finset V} :
    M ∈ PM V ↔ IsPerfectMatchingOn V M := by simp [PM]

/-- The partner of `r` in matching `M`: the unique `v` such that `s(r, v) ∈ M`.
    Returns `r` as a default if `r` does not appear in any pair of `M`. -/
noncomputable def partnerOf (M : Finset (Sym2 V)) (r : V) : V :=
  if h : ∃ e ∈ M, r ∈ e then
    Sym2.Mem.other (show r ∈ h.choose from h.choose_spec.2)
  else r

-- ============================================================
-- Basic properties of partnerOf for perfect matchings
-- ============================================================

omit [DecidableEq V] [Fintype V] in
/-- The chosen pair containing r is in M -/
lemma chosen_pair_mem {M : Finset (Sym2 V)} {r : V}
    (h : ∃ e ∈ M, r ∈ e) : h.choose ∈ M :=
  h.choose_spec.1

omit [DecidableEq V] [Fintype V] in
/-- r is in the chosen pair -/
lemma r_mem_chosen {M : Finset (Sym2 V)} {r : V}
    (h : ∃ e ∈ M, r ∈ e) : r ∈ h.choose :=
  h.choose_spec.2

omit [DecidableEq V] [Fintype V] in
/-- The pair s(r, partnerOf M r) equals the chosen pair -/
lemma pair_eq_chosen {M : Finset (Sym2 V)} {r : V}
    (h : ∃ e ∈ M, r ∈ e) :
    s(r, Sym2.Mem.other (r_mem_chosen h)) = h.choose :=
  Sym2.other_spec (r_mem_chosen h)

omit [DecidableEq V] [Fintype V] in
/-- For IsPerfectMatchingOn, the existence of a pair containing r -/
lemma exists_pair_of_isPerfectMatchingOn {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) : ∃ e ∈ M, r ∈ e := by
  obtain ⟨e, ⟨he, hx⟩, _⟩ := hM.1 r hr
  exact ⟨e, he, hx⟩

/-
For IsPerfectMatchingOn, pairs containing r are unique
-/
omit [DecidableEq V] [Fintype V] in
lemma pair_unique_of_isPerfectMatchingOn {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) :
    ∀ e₁ ∈ M, r ∈ e₁ → ∀ e₂ ∈ M, r ∈ e₂ → e₁ = e₂ := by
  intro e₁ he₁ hx₁ e₂ he₂ hx₂
  obtain ⟨e, _, he_uniq⟩ := hM.1 r hr
  exact (he_uniq e₁ ⟨he₁, hx₁⟩).trans (he_uniq e₂ ⟨he₂, hx₂⟩).symm

/-
The pair s(r, partnerOf M r) is in M
-/
omit [Fintype V] in
lemma pair_mem_of_isPerfectMatchingOn {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) :
    s(r, partnerOf M r) ∈ M := by
  unfold partnerOf
  split_ifs with h
  · rw [Sym2.other_spec (r_mem_chosen h)]
    exact h.choose_spec.1
  · exfalso
    exact h (exists_pair_of_isPerfectMatchingOn hM hr)

/-
partnerOf is not equal to r
-/
omit [Fintype V] in
lemma partnerOf_ne {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) :
    partnerOf M r ≠ r := by
  by_contra h_contra
  have h_mem := pair_mem_of_isPerfectMatchingOn hM hr
  have h_diag : Sym2.IsDiag s(r, partnerOf M r) := by
    rw [Sym2.mk_isDiag_iff]; exact h_contra.symm
  exact hM.2.2 _ h_mem h_diag

/-
partnerOf is in U
-/
omit [Fintype V] in
lemma partnerOf_mem_U {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) :
    partnerOf M r ∈ U := by
  have h_mem := pair_mem_of_isPerfectMatchingOn hM hr
  exact hM.2.1 _ h_mem _ (Sym2.mem_iff.mpr (Or.inr rfl))

/-
partnerOf is in U.erase r
-/
omit [Fintype V] in
lemma partnerOf_mem_erase {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) :
    partnerOf M r ∈ U.erase r := by
  exact Finset.mem_erase_of_ne_of_mem (partnerOf_ne hM hr) (partnerOf_mem_U hM hr)

/-
If s(r, v) ∈ M and v ≠ r in a perfect matching, then partnerOf M r = v
-/
omit [Fintype V] in
lemma partnerOf_eq_of_mem {M : Finset (Sym2 V)} {U : Finset V} {r v : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) (_hne : v ≠ r) (hmem : s(r, v) ∈ M) :
    partnerOf M r = v := by
  have h_pair_mem := pair_mem_of_isPerfectMatchingOn hM hr
  have h_pair_eq : s(r, partnerOf M r) = s(r, v) :=
    pair_unique_of_isPerfectMatchingOn hM hr
      s(r, partnerOf M r) h_pair_mem (Sym2.mem_iff.mpr (Or.inl rfl))
      s(r, v) hmem (Sym2.mem_iff.mpr (Or.inl rfl))
  grind +extAll

/-
============================================================
Structural lemmas for the bijection
============================================================

If r ∉ U', then no pair s(r, v) can be in a perfect matching of U'
-/
omit [DecidableEq V] [Fintype V] in
lemma pair_not_mem_of_not_in_U {M : Finset (Sym2 V)} {U : Finset V} {r v : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∉ U) : s(r, v) ∉ M := by
  exact fun h => hr (hM.2.1 _ h _ (Sym2.mem_iff.2 (Or.inl rfl)))

/-
Erasing the pair of r gives a perfect matching on U \ {r, partner}
-/
omit [Fintype V] in
lemma erase_pair_isPerfectMatchingOn {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) :
    IsPerfectMatchingOn ((U.erase r).erase (partnerOf M r))
         (M.erase (s(r, partnerOf M r))) := by
  refine' ⟨ _, _, _ ⟩;
  · grind +locals [IsPerfectMatchingOn];
  · simp +zetaDelta at *;
    intro e he₁ he₂ v hv
    have hv₁ : v ∈ U := by
      exact hM.2.1 e he₂ v hv
    have hv₂ : v ≠ r := by
      have := hM.1 r hr;
      exact fun h => he₁ <| this.unique ⟨ he₂, by aesop ⟩ ⟨ pair_mem_of_isPerfectMatchingOn hM hr, by aesop ⟩
    have hv₃ : v ≠ partnerOf M r := by
      intro h;
      have := hM.1 v hv₁;
      exact he₁ ( this.unique ⟨ he₂, hv ⟩ ⟨ pair_mem_of_isPerfectMatchingOn hM hr, by aesop ⟩ )
    exact ⟨hv₃, hv₂, hv₁⟩;
  · exact fun e he => hM.2.2 e ( Finset.mem_of_mem_erase he )

/-
Inserting a new pair gives a perfect matching
-/
omit [Fintype V] in
lemma insert_isPerfectMatchingOn {M' : Finset (Sym2 V)} {U : Finset V} {r v : V}
    (hr : r ∈ U) (hv : v ∈ U.erase r)
    (hM' : IsPerfectMatchingOn ((U.erase r).erase v) M') :
    IsPerfectMatchingOn U (insert (s(r, v)) M') := by
  refine' ⟨ _, _, _ ⟩;
  · intro a ha;
    by_cases ha' : a = r ∨ a = v;
    · cases ha' <;> simp_all +decide [ ExistsUnique ];
      · grind +suggestions;
      · intro e he hev; have := hM'.2.1 e he; simp_all +decide ;
        exact False.elim ( this _ hev |>.1 rfl );
    · have := hM'.1 a ( by aesop );
      grind;
  · simp +zetaDelta at *;
    exact ⟨ ⟨ hr, hv.2 ⟩, fun a ha b hb => hM'.2.1 a ha b hb |> fun h => Finset.mem_of_mem_erase ( Finset.mem_of_mem_erase h ) ⟩;
  · intro e he; have := hM'.2.2; aesop;

/-
Inserting back the erased pair recovers M
-/
omit [Fintype V] in
lemma insert_erase_eq {M : Finset (Sym2 V)} {U : Finset V} {r : V}
    (hM : IsPerfectMatchingOn U M) (hr : r ∈ U) :
    insert (s(r, partnerOf M r)) (M.erase (s(r, partnerOf M r))) = M := by
  rw [Finset.insert_erase (pair_mem_of_isPerfectMatchingOn hM hr)]

/-
The pair s(r, v) is not in M' when M' is a matching on U \ {r, v}
-/
omit [Fintype V] in
lemma pair_not_mem_erase {M' : Finset (Sym2 V)} {U : Finset V} {r v : V}
    (_hv : v ∈ U.erase r)
    (hM' : IsPerfectMatchingOn ((U.erase r).erase v) M') :
    s(r, v) ∉ M' := by
  exact fun h => by have := hM'.2.1 _ h _ (Sym2.mem_iff.mpr (Or.inl rfl)); aesop

/-
Erasing the inserted pair recovers M'
-/
omit [Fintype V] in
lemma erase_insert_eq {M' : Finset (Sym2 V)} {U : Finset V} {r v : V}
    (hv : v ∈ U.erase r)
    (hM' : IsPerfectMatchingOn ((U.erase r).erase v) M') :
    (insert (s(r, v)) M').erase (s(r, v)) = M' := by
  rw [Finset.erase_insert (pair_not_mem_erase hv hM')]

/-
============================================================
Main Theorem
============================================================

Sum over perfect matchings can be decomposed by choosing the partner of r:
    `∑ M in PM(U), f(M) = ∑ v in U\{r}, ∑ M' in PM(U\{r,v}), f({r,v} ∪ M')`
-/
theorem sum_perfectMatchings_eq (U : Finset V) (r : V) (hr : r ∈ U)
    {β : Type*} [AddCommMonoid β] (f : Finset (Sym2 V) → β) :
    ∑ M ∈ PM U, f M =
    ∑ v ∈ U.erase r, ∑ M' ∈ PM ((U.erase r).erase v),
      f (insert (s(r, v)) M') := by
  have h_sigma : ∑ v ∈ (U.erase r), ∑ M' ∈ (PM ((U.erase r).erase v)), (f (insert (s(r, v)) M')) = ∑ p ∈ ((U.erase r).sigma (fun v => PM ((U.erase r).erase v))), (f (insert (s(r, p.1)) p.2)) := by
    exact Finset.sum_sigma' ..
  rw [h_sigma, eq_comm]
  refine' Finset.sum_bij (fun p hp => insert (s(r, p.fst)) p.snd) _ _ _ _ <;> simp +decide
  · exact fun a ha₁ ha₂ ha₃ => insert_isPerfectMatchingOn hr (Finset.mem_erase_of_ne_of_mem ha₁ ha₂) ha₃
  · rintro ⟨a₁, M₁⟩ ha₁ ha₂ ha₃ ⟨a₂, M₂⟩ ha₄ ha₅ ha₆ h
    have h_eq : s(r, a₁) = s(r, a₂) := by
      replace h := Finset.ext_iff.mp h (s(r, a₁)); simp_all +decide
      exact h.resolve_right fun h' => by have := ha₆.2.1 _ h' _ (Sym2.mem_iff.mpr (Or.inl rfl)); aesop
    simp_all +decide [Sym2.eq]
    rw [Finset.ext_iff] at h
    ext e; specialize h e; by_cases he : e = s(r, a₂) <;> simp_all +decide
    exact iff_of_false (fun h => by have := ha₃.2.1 _ h; aesop) (fun h => by have := ha₆.2.1 _ h; aesop)
  · intro M hM
    use partnerOf M r, M.erase (s(r, partnerOf M r))
    exact ⟨⟨⟨partnerOf_ne hM hr, partnerOf_mem_U hM hr⟩, erase_pair_isPerfectMatchingOn hM hr⟩, insert_erase_eq hM hr⟩

/-
If `V` has a perfect matching, then `V.card` is even.
-/
omit [Fintype V] in
lemma isPerfectMatchingOn_card_even
    {M : Finset (Sym2 V)} {U : Finset V} (hM : IsPerfectMatchingOn U M) :
    U.card % 2 = 0 := by
  have h_pair_count : U.card = Finset.card (Finset.biUnion M (fun e => Finset.filter (fun v => v ∈ e) U)) := by
    congr with v;
    exact ⟨ fun hv => by rcases hM.1 v hv with ⟨ e, he, he' ⟩ ; aesop, fun hv => by aesop ⟩;
  have h_pair_size : ∀ e ∈ M, Finset.card (Finset.filter (fun v => v ∈ e) U) = 2 := by
    intro e he
    have h_pair_size : Finset.card (Finset.filter (fun v => v ∈ e) U) = 2 := by
      have h_edge : e ∈ M := he
      have h_card : Finset.card (Finset.filter (fun v => v ∈ e) U) = Finset.card (e.toFinset) := by
        congr with v ; simp +decide;
        exact fun hv => hM.2.1 e h_edge v hv
      rcases e with ⟨ v, w ⟩ ; simp +decide at h_edge ⊢;
      have := hM.2.2 _ h_edge; simp_all +decide [ Sym2.IsDiag ] ;
      simp +decide [ Sym2.toFinset ];
      simp +decide [ this, Sym2.toMultiset ];
    exact h_pair_size;
  rw [ h_pair_count, Finset.card_biUnion ];
  · rw [ Finset.sum_congr rfl h_pair_size, Finset.sum_const, smul_eq_mul, mul_comm ] ; norm_num;
  · intro e he f hf hne; simp_all +decide [ Finset.disjoint_left ] ;
    intro v hv hev hfv; have := hM.1 v hv; cases this; aesop;

lemma pm_odd_eq_zero (U : Finset V) (h_odd : U.card % 2 ≠ 0)
    {R : Type*} [CommRing R] (f : Finset (Sym2 V) → R) :
    ∑ M ∈ PM U, f M = 0 := by
  have h_empty : PM U = ∅ :=
    Finset.eq_empty_of_forall_notMem fun M hM => h_odd <| isPerfectMatchingOn_card_even <| Finset.mem_filter.mp hM |>.2
  rw [h_empty]; simp

lemma PM_empty : PM (∅ : Finset V) = {∅} := by
  ext M; simp only [mem_PM, IsPerfectMatchingOn, Finset.mem_singleton]
  constructor
  · intro ⟨_, h2, _⟩
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    induction e using Sym2.inductionOn with
    | hf a b => exact absurd (h2 _ he a (Sym2.mem_iff.mpr (Or.inl rfl))) (by simp)
  · intro h; subst h; simp

lemma W_empty_eq_one {C R : Type*} [CommRing R] (G : VCGraph V C R) (x : V → C) :
    W G ∅ x = 1 := by
  simp [W, PM_empty]

end PerfectMatchingSum
