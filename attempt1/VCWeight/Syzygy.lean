/-
  VCWeight/Syzygy.lean
  The two-color star syzygy (Result 4.1) and its corollary from
  "Generalized Syzygies and z-Color Rotations in Vertex Coloring
  Weight Polynomials" (vc_weight_syzygies.tex, Section 4).
-/
import VCWeight.Monochromatic
import VCWeight.EdgeSubgraph

open scoped BigOperators
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable section

/-! ### Syzygy node weight and test function -/

/-- The syzygy node weight for the two-color star construction. -/
def syzygyNodeWeight (w : EdgeWeight V C) (s u : V) (a b c : C) : ℂ :=
  if c = a then w s u a b else if c = b then -(w s u a a) else 0

/-- The two-color syzygy test function for anchor `s` and colors `a, b`. -/
def f_syzygy (w : EdgeWeight V C) (s : V) (a b : C) (x : Coloring V C) : ℂ :=
  if x s = a then
    ∏ u ∈ Finset.univ.erase s, syzygyNodeWeight w s u a b (x u)
  else 0

/-! ### Color-flipping involution -/

/-- Flip the color at vertex `u` between `a` and `b`. -/
def flipColor (u : V) (a b : C) (x : Coloring V C) : Coloring V C :=
  Function.update x u (Equiv.swap a b (x u))

set_option linter.unusedSectionVars false in
lemma flipColor_involution (u : V) (a b : C) (x : Coloring V C) :
    flipColor u a b (flipColor u a b x) = x := by
  ext v
  by_cases h : v = u <;> simp [flipColor, h]

/-- The flip as an equivalence (permutation) on the coloring space. -/
def flipEquiv (u : V) (a b : C) : Coloring V C ≃ Coloring V C where
  toFun := flipColor u a b
  invFun := flipColor u a b
  left_inv := flipColor_involution u a b
  right_inv := flipColor_involution u a b

/-! ### Invariance lemmas -/

lemma W_on_invariant_under_flip (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s u : V) (a b : C) (x : Coloring V C) :
    W_on ((Finset.univ.erase s).erase u) w hw x =
    W_on ((Finset.univ.erase s).erase u) w hw (flipColor u a b x) := by
  unfold W_on
  apply Finset.sum_congr rfl
  intro P hP
  apply Finset.prod_congr rfl
  intro e he
  have h_subset := (Finset.mem_filter.mp hP).right.right.left e he
  revert he h_subset
  refine Sym2.inductionOn e (fun v1 v2 he h_subset => ?_)
  dsimp [edgeWeight, edgeWeightPair]
  have hv1 : v1 ∈ ((Finset.univ.erase s).erase u) := h_subset v1 (Sym2.mem_mk_left v1 v2)
  have hv2 : v2 ∈ ((Finset.univ.erase s).erase u) := h_subset v2 (Sym2.mem_mk_right v1 v2)
  rw [Finset.mem_erase, Finset.mem_erase] at hv1 hv2
  have h_flip1 : flipColor u a b x v1 = x v1 := by simp [flipColor, hv1.1]
  have h_flip2 : flipColor u a b x v2 = x v2 := by simp [flipColor, hv2.1]
  rw [h_flip1, h_flip2]

omit [Fintype C] in
lemma f_syzygy_product_invariant (w : EdgeWeight V C) (s u : V) (a b : C)
    (x : Coloring V C) :
    ∏ v ∈ (Finset.univ.erase s).erase u, syzygyNodeWeight w s v a b (x v) =
    ∏ v ∈ (Finset.univ.erase s).erase u,
      syzygyNodeWeight w s v a b (flipColor u a b x v) := by
  apply Finset.prod_congr rfl
  intro v hv
  rw [Finset.mem_erase, Finset.mem_erase] at hv
  have h_flip_v : flipColor u a b x v = x v := by simp [flipColor, hv.1]
  rw [h_flip_v]

omit [Fintype C] in
lemma f_syzygy_extract (w : EdgeWeight V C) (s u : V) (hus : u ≠ s) (a b : C)
    (x : Coloring V C) :
    f_syzygy w s a b x =
      if x s = a then
        syzygyNodeWeight w s u a b (x u) *
          ∏ v ∈ (Finset.univ.erase s).erase u, syzygyNodeWeight w s v a b (x v)
      else 0 := by
  unfold f_syzygy
  split_ifs
  · have hu_in : u ∈ Finset.univ.erase s := by
      rw [Finset.mem_erase]; exact ⟨hus, Finset.mem_univ u⟩
    exact (Finset.mul_prod_erase (Finset.univ.erase s)
      (fun v => syzygyNodeWeight w s v a b (x v)) hu_in).symm
  · rfl

/-! ### Parity cancellation -/

lemma syzygy_term_cancellation (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (s u : V) (hus : u ≠ s) (a b : C) (hab : a ≠ b) (x : Coloring V C) :
    (f_syzygy w s a b x * w s u (x s) (x u) *
      W_on ((Finset.univ.erase s).erase u) w hw x) +
    (f_syzygy w s a b (flipColor u a b x) *
      w s u ((flipColor u a b x) s) ((flipColor u a b x) u) *
      W_on ((Finset.univ.erase s).erase u) w hw (flipColor u a b x)) = 0 := by
  rw [f_syzygy_extract w s u hus a b x]
  rw [f_syzygy_extract w s u hus a b (flipColor u a b x)]
  rw [← W_on_invariant_under_flip w hw s u a b x]
  rw [← f_syzygy_product_invariant w s u a b x]
  by_cases h_xs : x s = a
  · have h_flip_s : flipColor u a b x s = a := by
      simp [flipColor, hus.symm, h_xs]
    rw [if_pos h_xs, if_pos h_flip_s]
    by_cases h_xua : x u = a
    · have h_flip_u : flipColor u a b x u = b := by simp [flipColor, h_xua]
      have hba : b ≠ a := hab.symm
      dsimp [syzygyNodeWeight]; simp_all; ring
    · by_cases h_xub : x u = b
      · have h_flip_u : flipColor u a b x u = a := by simp [flipColor, h_xub]
        have hba : b ≠ a := hab.symm
        dsimp [syzygyNodeWeight]; simp_all; ring
      · have h_flip_u : flipColor u a b x u = x u := by
          simp [flipColor]; exact Equiv.swap_apply_of_ne_of_ne h_xua h_xub
        dsimp [syzygyNodeWeight]; simp_all
  · have h_flip_s : flipColor u a b x s ≠ a := by
      simp [flipColor]
      dsimp [Function.update]
      rw [dif_neg hus.symm]
      exact h_xs
    rw [if_neg h_xs, if_neg h_flip_s]; ring

/-! ### The main two-color star syzygy -/

lemma fixed_anchor_full_star_syzygy
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w) (s : V) (a b : C) (hab : a ≠ b) :
    ∑ x ∈ Finset.univ, f_syzygy w s a b x * W w hw x = 0 := by
  have h_expand :
      ∑ x ∈ Finset.univ, f_syzygy w s a b x * W w hw x =
      ∑ x ∈ Finset.univ, f_syzygy w s a b x *
        (∑ u ∈ Finset.univ.erase s,
          w s u (x s) (x u) * W_on ((Finset.univ.erase s).erase u) w hw x) := by
    apply Finset.sum_congr rfl
    intro x _
    dsimp [W]
    rw [edge_subgraph_expansion w hw x s]
  rw [h_expand]
  have h_swap_and_distrib :
      ∑ x ∈ Finset.univ, f_syzygy w s a b x *
        (∑ u ∈ Finset.univ.erase s,
          w s u (x s) (x u) * W_on ((Finset.univ.erase s).erase u) w hw x) =
      ∑ u ∈ Finset.univ.erase s,
        ∑ x ∈ Finset.univ,
          (f_syzygy w s a b x * w s u (x s) (x u) *
            W_on ((Finset.univ.erase s).erase u) w hw x) := by
    simp_rw [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h_swap_and_distrib]
  have h_inner_zero :
      ∀ u ∈ Finset.univ.erase s,
        ∑ x ∈ Finset.univ,
          (f_syzygy w s a b x * w s u (x s) (x u) *
            W_on ((Finset.univ.erase s).erase u) w hw x) = 0 := by
    intro u hu_in
    rw [Finset.mem_erase] at hu_in
    have hus : u ≠ s := hu_in.1
    let g := fun x =>
      f_syzygy w s a b x * w s u (x s) (x u) *
        W_on ((Finset.univ.erase s).erase u) w hw x
    have h_sum_add :
        (∑ x ∈ Finset.univ, g x) + (∑ x ∈ Finset.univ, g (flipColor u a b x)) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro x _
      exact syzygy_term_cancellation w hw s u hus a b hab x
    have h_sums_eq :
        ∑ x ∈ Finset.univ, g (flipColor u a b x) = ∑ x ∈ Finset.univ, g x :=
      Equiv.sum_comp (flipEquiv u a b) g
    rw [h_sums_eq] at h_sum_add
    have h_two_S : (2 : ℂ) * ∑ x ∈ Finset.univ, g x = 0 := by
      calc (2 : ℂ) * ∑ x ∈ Finset.univ, g x
        _ = (∑ x ∈ Finset.univ, g x) + (∑ x ∈ Finset.univ, g x) := by ring
        _ = 0 := h_sum_add
    cases mul_eq_zero.mp h_two_S with
    | inl h_two => norm_num at h_two
    | inr h_S => exact h_S
  rw [Finset.sum_eq_zero h_inner_zero]

/-! ### Result 4.1: Multicolor star forbidden subgraph -/

theorem multicolor_star_forbidden_subgraph
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (s : V) (a b : C) (hab : a ≠ b) :
    ∏ u ∈ Finset.univ.erase s, w s u a b = 0 := by
  have h_sum_zero := fixed_anchor_full_star_syzygy w hw s a b hab
  have h_single :
      ∑ x ∈ Finset.univ, f_syzygy w s a b x * W w hw x =
      f_syzygy w s a b (monoColoring a) * W w hw (monoColoring a) := by
    apply Finset.sum_eq_single_of_mem (monoColoring a) (Finset.mem_univ _)
    intro x _ h_neq
    by_cases h_is_mono : IsMonochrome x
    · have h_xs_neq_a : x s ≠ a := by
        intro h_eq
        apply h_neq
        ext v
        dsimp [monoColoring]
        rw [h_is_mono v s, h_eq]
      unfold f_syzygy
      rw [if_neg h_xs_neq_a, zero_mul]
    · rw [h_mono.right x h_is_mono, mul_zero]
  rw [h_single] at h_sum_zero
  have h_W_one : W w hw (monoColoring a) = 1 :=
    h_mono.left (monoColoring a) (isMono_monoColoring a)
  rw [h_W_one, mul_one] at h_sum_zero
  have h_f_eval :
      f_syzygy w s a b (monoColoring a) = ∏ u ∈ Finset.univ.erase s, w s u a b := by
    unfold f_syzygy
    dsimp [monoColoring]
    rw [if_pos rfl]
    apply Finset.prod_congr rfl
    intro u _
    dsimp [syzygyNodeWeight]
    rw [if_pos rfl]
  rw [h_f_eval] at h_sum_zero
  exact h_sum_zero

/-! ### Corollary 4.1: Existence of a zero-weight edge -/

theorem exists_zero_weight_edge
    (w : EdgeWeight V C) (hw : IsSymmetricWeight w)
    (h_mono : IsMonochromaticGraph w hw)
    (s : V) (a b : C) (hab : a ≠ b) :
    ∃ t ∈ Finset.univ.erase s, w s t a b = 0 := by
  have h_prod_zero := multicolor_star_forbidden_subgraph w hw h_mono s a b hab
  rw [Finset.prod_eq_zero_iff] at h_prod_zero
  exact h_prod_zero

end
