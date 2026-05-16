import Mathlib

/-!
# Perfect Matching Definitions and Sum Decomposition

We define perfect matchings on finite sets and prove that sums over perfect matchings
can be decomposed by choosing the partner of a distinguished element.

## Main Definitions

* `IsPerfectMatchingOn U M` — a perfect matching `M` on a vertex subset `U`
* `IsPerfectMatching M` — a perfect matching `M` on the full vertex set

## Main Result

`sum_perfectMatchings_eq`: For any element `x₀ ∈ V` and function `f` on perfect matchings,
  `∑ M ∈ PM V, f M = ∑ v ∈ V.erase x₀, ∑ M' ∈ PM ((V.erase x₀).erase v), f (insert s(x₀, v) M')`
-/

open Finset Sym2

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A perfect matching on a subset `U` of vertices. Each vertex in `U` belongs to
    exactly one edge in `M`, all edge endpoints lie in `U`, and no edge is a self-loop. -/
def IsPerfectMatchingOn (U : Finset α) (M : Finset (Sym2 α)) : Prop :=
  (∀ v ∈ U, ∃! e, e ∈ M ∧ v ∈ e) ∧
  (∀ e ∈ M, ∀ v, v ∈ e → v ∈ U) ∧
  (∀ e ∈ M, ¬ e.IsDiag)

/-- A perfect matching on the full vertex set. -/
def IsPerfectMatching (M : Finset (Sym2 α)) : Prop :=
  IsPerfectMatchingOn Finset.univ M

instance decidableIsPerfectMatchingOn (U : Finset α) (M : Finset (Sym2 α)) :
    Decidable (IsPerfectMatchingOn U M) := by
  unfold IsPerfectMatchingOn
  haveI : ∀ (v : α), Decidable (∃! e, e ∈ M ∧ v ∈ e) := fun v => Fintype.decidableExistsFintype
  infer_instance

namespace PerfectMatchingSum

/-- The set of all perfect matchings of `V`. -/
def PM (V : Finset α) : Finset (Finset (Sym2 α)) :=
  Finset.univ.filter (IsPerfectMatchingOn V ·)

@[simp] lemma mem_PM {M : Finset (Sym2 α)} {V : Finset α} :
    M ∈ PM V ↔ IsPerfectMatchingOn V M := by simp [PM]

/-- The partner of `x₀` in matching `M`: the unique `v` such that `s(x₀, v) ∈ M`.
    Returns `x₀` as a default if `x₀` does not appear in any pair of `M`. -/
noncomputable def partnerOf (M : Finset (Sym2 α)) (x₀ : α) : α :=
  if h : ∃ e ∈ M, x₀ ∈ e then
    Sym2.Mem.other (show x₀ ∈ h.choose from h.choose_spec.2)
  else x₀

-- ============================================================
-- Basic properties of partnerOf for perfect matchings
-- ============================================================

omit [DecidableEq α] [Fintype α] in
/-- The chosen pair containing x₀ is in M -/
lemma chosen_pair_mem {M : Finset (Sym2 α)} {x₀ : α}
    (h : ∃ e ∈ M, x₀ ∈ e) : h.choose ∈ M :=
  h.choose_spec.1

omit [DecidableEq α] [Fintype α] in
/-- x₀ is in the chosen pair -/
lemma x₀_mem_chosen {M : Finset (Sym2 α)} {x₀ : α}
    (h : ∃ e ∈ M, x₀ ∈ e) : x₀ ∈ h.choose :=
  h.choose_spec.2

omit [DecidableEq α] [Fintype α] in
/-- The pair s(x₀, partnerOf M x₀) equals the chosen pair -/
lemma pair_eq_chosen {M : Finset (Sym2 α)} {x₀ : α}
    (h : ∃ e ∈ M, x₀ ∈ e) :
    s(x₀, Sym2.Mem.other (x₀_mem_chosen h)) = h.choose :=
  Sym2.other_spec (x₀_mem_chosen h)

omit [DecidableEq α] [Fintype α] in
/-- For IsPerfectMatchingOn, the existence of a pair containing x₀ -/
lemma exists_pair_of_isPerfectMatchingOn {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) : ∃ e ∈ M, x₀ ∈ e := by
  obtain ⟨e, ⟨he, hx⟩, _⟩ := hM.1 x₀ hx₀
  exact ⟨e, he, hx⟩

/-
For IsPerfectMatchingOn, pairs containing x₀ are unique
-/
omit [DecidableEq α] [Fintype α] in
lemma pair_unique_of_isPerfectMatchingOn {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) :
    ∀ e₁ ∈ M, x₀ ∈ e₁ → ∀ e₂ ∈ M, x₀ ∈ e₂ → e₁ = e₂ := by
  intro e₁ he₁ hx₁ e₂ he₂ hx₂
  obtain ⟨e, _, he_uniq⟩ := hM.1 x₀ hx₀
  exact (he_uniq e₁ ⟨he₁, hx₁⟩).trans (he_uniq e₂ ⟨he₂, hx₂⟩).symm

/-
The pair s(x₀, partnerOf M x₀) is in M
-/
omit [Fintype α] in
lemma pair_mem_of_isPerfectMatchingOn {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) :
    s(x₀, partnerOf M x₀) ∈ M := by
  unfold partnerOf
  split_ifs with h
  · rw [Sym2.other_spec (x₀_mem_chosen h)]
    exact h.choose_spec.1
  · exfalso
    exact h (exists_pair_of_isPerfectMatchingOn hM hx₀)

/-
partnerOf is not equal to x₀
-/
omit [Fintype α] in
lemma partnerOf_ne {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) :
    partnerOf M x₀ ≠ x₀ := by
  by_contra h_contra
  have h_mem := pair_mem_of_isPerfectMatchingOn hM hx₀
  have h_diag : Sym2.IsDiag s(x₀, partnerOf M x₀) := by
    rw [Sym2.mk_isDiag_iff]; exact h_contra.symm
  exact hM.2.2 _ h_mem h_diag

/-
partnerOf is in V
-/
omit [Fintype α] in
lemma partnerOf_mem_V {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) :
    partnerOf M x₀ ∈ V := by
  have h_mem := pair_mem_of_isPerfectMatchingOn hM hx₀
  exact hM.2.1 _ h_mem _ (Sym2.mem_iff.mpr (Or.inr rfl))

/-
partnerOf is in V.erase x₀
-/
omit [Fintype α] in
lemma partnerOf_mem_erase {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) :
    partnerOf M x₀ ∈ V.erase x₀ := by
  exact Finset.mem_erase_of_ne_of_mem (partnerOf_ne hM hx₀) (partnerOf_mem_V hM hx₀)

/-
If s(x₀, v) ∈ M and v ≠ x₀ in a perfect matching, then partnerOf M x₀ = v
-/
omit [Fintype α] in
lemma partnerOf_eq_of_mem {M : Finset (Sym2 α)} {V : Finset α} {x₀ v : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) (_hne : v ≠ x₀) (hmem : s(x₀, v) ∈ M) :
    partnerOf M x₀ = v := by
  have h_pair_mem := pair_mem_of_isPerfectMatchingOn hM hx₀
  have h_pair_eq : s(x₀, partnerOf M x₀) = s(x₀, v) :=
    pair_unique_of_isPerfectMatchingOn hM hx₀
      s(x₀, partnerOf M x₀) h_pair_mem (Sym2.mem_iff.mpr (Or.inl rfl))
      s(x₀, v) hmem (Sym2.mem_iff.mpr (Or.inl rfl))
  grind +extAll

/-
============================================================
Structural lemmas for the bijection
============================================================

If x₀ ∉ V', then no pair s(x₀, v) can be in a perfect matching of V'
-/
omit [DecidableEq α] [Fintype α] in
lemma pair_not_mem_of_not_in_V {M : Finset (Sym2 α)} {V : Finset α} {x₀ v : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∉ V) : s(x₀, v) ∉ M := by
  exact fun h => hx₀ (hM.2.1 _ h _ (Sym2.mem_iff.2 (Or.inl rfl)))

/-
Erasing the pair of x₀ gives a perfect matching on V \ {x₀, partner}
-/
omit [Fintype α] in
lemma erase_pair_isPerfectMatchingOn {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) :
    IsPerfectMatchingOn ((V.erase x₀).erase (partnerOf M x₀))
         (M.erase (s(x₀, partnerOf M x₀))) := by
  refine' ⟨ _, _, _ ⟩;
  · grind +locals;
  · simp +zetaDelta at *;
    intro e he₁ he₂ v hv
    have hv₁ : v ∈ V := by
      exact hM.2.1 e he₂ v hv
    have hv₂ : v ≠ x₀ := by
      have := hM.1 x₀ hx₀;
      exact fun h => he₁ <| this.unique ⟨ he₂, by aesop ⟩ ⟨ pair_mem_of_isPerfectMatchingOn hM hx₀, by aesop ⟩
    have hv₃ : v ≠ partnerOf M x₀ := by
      intro h;
      have := hM.1 v hv₁;
      exact he₁ ( this.unique ⟨ he₂, hv ⟩ ⟨ pair_mem_of_isPerfectMatchingOn hM hx₀, by aesop ⟩ )
    exact ⟨hv₃, hv₂, hv₁⟩;
  · exact fun e he => hM.2.2 e ( Finset.mem_of_mem_erase he )

/-
Inserting a new pair gives a perfect matching
-/
omit [Fintype α] in
lemma insert_isPerfectMatchingOn {M' : Finset (Sym2 α)} {V : Finset α} {x₀ v : α}
    (hx₀ : x₀ ∈ V) (hv : v ∈ V.erase x₀)
    (hM' : IsPerfectMatchingOn ((V.erase x₀).erase v) M') :
    IsPerfectMatchingOn V (insert (s(x₀, v)) M') := by
  refine' ⟨ _, _, _ ⟩;
  · intro a ha;
    by_cases ha' : a = x₀ ∨ a = v;
    · cases ha' <;> simp_all +decide [ ExistsUnique ];
      · grind +suggestions;
      · intro e he hev; have := hM'.2.1 e he; simp_all +decide ;
        exact False.elim ( this _ hev |>.1 rfl );
    · have := hM'.1 a ( by aesop );
      grind;
  · simp +zetaDelta at *;
    exact ⟨ ⟨ hx₀, hv.2 ⟩, fun a ha b hb => hM'.2.1 a ha b hb |> fun h => Finset.mem_of_mem_erase ( Finset.mem_of_mem_erase h ) ⟩;
  · intro e he; have := hM'.2.2; aesop;

/-
Inserting back the erased pair recovers M
-/
omit [Fintype α] in
lemma insert_erase_eq {M : Finset (Sym2 α)} {V : Finset α} {x₀ : α}
    (hM : IsPerfectMatchingOn V M) (hx₀ : x₀ ∈ V) :
    insert (s(x₀, partnerOf M x₀)) (M.erase (s(x₀, partnerOf M x₀))) = M := by
  rw [Finset.insert_erase (pair_mem_of_isPerfectMatchingOn hM hx₀)]

/-
The pair s(x₀, v) is not in M' when M' is a matching on V \ {x₀, v}
-/
omit [Fintype α] in
lemma pair_not_mem_erase {M' : Finset (Sym2 α)} {V : Finset α} {x₀ v : α}
    (_hv : v ∈ V.erase x₀)
    (hM' : IsPerfectMatchingOn ((V.erase x₀).erase v) M') :
    s(x₀, v) ∉ M' := by
  exact fun h => by have := hM'.2.1 _ h _ (Sym2.mem_iff.mpr (Or.inl rfl)); aesop

/-
Erasing the inserted pair recovers M'
-/
omit [Fintype α] in
lemma erase_insert_eq {M' : Finset (Sym2 α)} {V : Finset α} {x₀ v : α}
    (hv : v ∈ V.erase x₀)
    (hM' : IsPerfectMatchingOn ((V.erase x₀).erase v) M') :
    (insert (s(x₀, v)) M').erase (s(x₀, v)) = M' := by
  rw [Finset.erase_insert (pair_not_mem_erase hv hM')]

/-
============================================================
Main Theorem
============================================================

Sum over perfect matchings can be decomposed by choosing the partner of x₀:
    `∑ M in PM(V), f(M) = ∑ v in V\{x₀}, ∑ M' in PM(V\{x₀,v}), f({x₀,v} ∪ M')`
-/
theorem sum_perfectMatchings_eq (V : Finset α) (x₀ : α) (hx₀ : x₀ ∈ V)
    {β : Type*} [AddCommMonoid β] (f : Finset (Sym2 α) → β) :
    ∑ M ∈ PM V, f M =
    ∑ v ∈ V.erase x₀, ∑ M' ∈ PM ((V.erase x₀).erase v),
      f (insert (s(x₀, v)) M') := by
  have h_sigma : ∑ v ∈ (V.erase x₀), ∑ M' ∈ (PM ((V.erase x₀).erase v)), (f (insert (s(x₀, v)) M')) = ∑ p ∈ ((V.erase x₀).sigma (fun v => PM ((V.erase x₀).erase v))), (f (insert (s(x₀, p.1)) p.2)) := by
    exact Finset.sum_sigma' ..
  rw [h_sigma, eq_comm]
  refine' Finset.sum_bij (fun p hp => insert (s(x₀, p.fst)) p.snd) _ _ _ _ <;> simp +decide
  · exact fun a ha₁ ha₂ ha₃ => insert_isPerfectMatchingOn hx₀ (Finset.mem_erase_of_ne_of_mem ha₁ ha₂) ha₃
  · rintro ⟨a₁, M₁⟩ ha₁ ha₂ ha₃ ⟨a₂, M₂⟩ ha₄ ha₅ ha₆ h
    have h_eq : s(x₀, a₁) = s(x₀, a₂) := by
      replace h := Finset.ext_iff.mp h (s(x₀, a₁)); simp_all +decide
      exact h.resolve_right fun h' => by have := ha₆.2.1 _ h' _ (Sym2.mem_iff.mpr (Or.inl rfl)); aesop
    simp_all +decide [Sym2.eq]
    rw [Finset.ext_iff] at h
    ext e; specialize h e; by_cases he : e = s(x₀, a₂) <;> simp_all +decide
    exact iff_of_false (fun h => by have := ha₃.2.1 _ h; aesop) (fun h => by have := ha₆.2.1 _ h; aesop)
  · intro M hM
    use partnerOf M x₀, M.erase (s(x₀, partnerOf M x₀))
    exact ⟨⟨⟨partnerOf_ne hM hx₀, partnerOf_mem_V hM hx₀⟩, erase_pair_isPerfectMatchingOn hM hx₀⟩, insert_erase_eq hM hx₀⟩

/-
If `V` has a perfect matching, then `V.card` is even.
-/
lemma isPerfectMatchingOn_card_even {V : Type*} [DecidableEq V] [Fintype V]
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

lemma pm_odd_eq_zero {V : Type*} [DecidableEq V] [Fintype V] (U : Finset V) (h_odd : U.card % 2 ≠ 0)
    {R : Type*} [CommRing R] (f : Finset (Sym2 V) → R) :
    ∑ M ∈ PM U, f M = 0 := by
  have h_empty : PM U = ∅ :=
    Finset.eq_empty_of_forall_notMem fun M hM => h_odd <| isPerfectMatchingOn_card_even <| Finset.mem_filter.mp hM |>.2
  rw [h_empty]; simp

lemma PM_empty {V : Type*} [DecidableEq V] [Fintype V] : PM (∅ : Finset V) = {∅} := by
  ext M; simp only [mem_PM, IsPerfectMatchingOn, Finset.mem_singleton]
  constructor
  · intro ⟨_, h2, _⟩
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    induction e using Sym2.inductionOn with
    | hf a b => exact absurd (h2 _ he a (Sym2.mem_iff.mpr (Or.inl rfl))) (by simp)
  · intro h; subst h; simp

end PerfectMatchingSum
