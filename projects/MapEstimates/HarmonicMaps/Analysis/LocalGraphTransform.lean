/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.GraphTransform

/-!
# Quantitative graph transport on open patches

A small Lipschitz error in the horizontal component gives an open partial
homeomorphism with the exact source and target. Its inverse parametrizes the
image graph only on that target. No extension of a local graph is assumed.
-/
open Set
open scoped NNReal
noncomputable section

namespace LipschitzOnWith
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → E} {s : Set E} {c : ℝ≥0}

/-- A small perturbation of the identity on an open set gives a partial
homeomorphism with exact source and image, and a quantitative inverse bound. -/
theorem exists_openPartialHomeomorph_of_sub_id (hs : IsOpen s)
    (hf : LipschitzOnWith c (fun x => f x - x) s) (hc : c < 1) :
    ∃ e : OpenPartialHomeomorph E E, (∀ x, e x = f x) ∧ e.source = s ∧
      e.target = f '' s ∧ LipschitzOnWith (1 - c)⁻¹ e.symm e.target := by
  have ha : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) s c := by
    intro x hx y hy
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply,
      sub_sub_sub_comm] using hf.norm_sub_le hx hy
  have hsmall : Subsingleton E ∨
      c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · exact Or.inr (by simpa using hc)
  let e := ApproximatesLinearOn.toOpenPartialHomeomorph f s ha hsmall hs
  have he (x : E) : e x = f x := rfl
  refine ⟨e, he, rfl, rfl, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h := hf.norm_sub_le (e.map_target hx) (e.map_target hy)
  have hx' : f (e.symm x) = x := (he _).symm.trans (e.right_inv hx)
  have hy' : f (e.symm y) = y := (he _).symm.trans (e.right_inv hy)
  rw [hx', hy'] at h
  have hb : ‖e.symm x - e.symm y‖ ≤
      ‖x - y‖ + ‖(x - e.symm x) - (y - e.symm y)‖ := by
    have hid : (x - y) - ((x - e.symm x) - (y - e.symm y)) =
        e.symm x - e.symm y := by abel
    rw [← hid]
    exact _root_.norm_sub_le _ _
  have hpos : 0 < 1 - (c : ℝ) := sub_pos.mpr hc
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one]
  apply (le_inv_mul_iff₀ hpos).mpr
  nlinarith

/-- Quantitative coverage of a closed ball by a perturbation of the identity.
The target radius is positive when `c < 1` and the source radius is positive. -/
theorem closedBall_subset_image_of_sub_id
    (hf : LipschitzOnWith c (fun x => f x - x) s)
    {a : E} {r : ℝ} (hr : 0 ≤ r) (hball : Metric.closedBall a r ⊆ s) :
    Metric.closedBall (f a) ((1 - (c : ℝ)) * r) ⊆ f '' s := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro y _
    exact ⟨a, hball (Metric.mem_closedBall_self hr), Subsingleton.elim _ _⟩
  · have ha : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) s c := by
      intro x hx y hy
      simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply,
        sub_sub_sub_comm] using hf.norm_sub_le hx hy
    have hsurj := ha.surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearEquiv.refl ℝ E).toNonlinearRightInverse hr hball
    have hsurj' : SurjOn f (Metric.closedBall a r)
        (Metric.closedBall (f a) ((1 - (c : ℝ)) * r)) := by
      simpa [ContinuousLinearEquiv.toNonlinearRightInverse] using hsurj
    exact fun y hy => let ⟨x, hx, hxy⟩ := hsurj' hy; ⟨x, hball hx, hxy⟩

/-- Coverage centered at the original center, with the horizontal displacement
charged explicitly against the available radius. -/
theorem closedBall_subset_image_of_sub_id_centered
    (hf : LipschitzOnWith c (fun x => f x - x) s)
    {a : E} {r : ℝ} (hr : 0 ≤ r) (hball : Metric.closedBall a r ⊆ s) :
    Metric.closedBall a ((1 - (c : ℝ)) * r - dist (f a) a) ⊆ f '' s := by
  intro y hy
  apply hf.closedBall_subset_image_of_sub_id hr hball
  have ht := dist_triangle y a (f a)
  rw [dist_comm a (f a)] at ht
  simp only [Metric.mem_closedBall] at hy ⊢
  linarith

end LipschitzOnWith

namespace OpenPartialHomeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {c : ℝ≥0} {n : WithTop ℕ∞}

/-- Smoothness of a local inverse follows from the horizontal Lipschitz error
on the source; derivative invertibility is derived at the required point. -/
theorem contDiffAt_symm_of_lipschitz_sub_id (e : OpenPartialHomeomorph E E)
    (he : ContDiffOn ℝ n e e.source) (hn : 1 ≤ n)
    (hlip : LipschitzOnWith c (fun x => e x - x) e.source) (hc : c < 1)
    {x : E} (hx : x ∈ e.target) : ContDiffAt ℝ n e.symm x := by
  have hn0 : n ≠ 0 := by intro h; subst n; norm_num at hn
  have hat := he.contDiffAt (e.open_source.mem_nhds (e.map_target hx))
  have hd := hat.differentiableAt hn0
  have hbound := (hd.hasFDerivAt.sub (hasFDerivAt_id (e.symm x))).le_of_lipschitzOn
    (e.open_source.mem_nhds (e.map_target hx)) hlip
  have hnorm : ‖1 - fderiv ℝ e (e.symm x)‖ < 1 := by
    rw [norm_sub_rev]
    exact lt_of_le_of_lt hbound hc
  have hi : IsUnit (fderiv ℝ e (e.symm x)) := by
    simpa only [sub_sub_cancel] using IsUnit.one_sub_of_norm_lt_one hnorm
  let D : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E hi.unit
  have hD : (D : E →L[ℝ] E) = fderiv ℝ e (e.symm x) := hi.unit_spec
  exact e.contDiffAt_symm hx (hD ▸ hd.hasFDerivAt) hat

end OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! The first-order and C² public theorems use one horizontal inverse.
The supplied-inverse calculation below upgrades that same graph when its input
has second derivatives; it makes no new inverse choice. -/
private theorem graph_second_derivative_bounds_of_horizontal_inverse
    {f : E → E × F} {s : Set E} {c : ℝ≥0}
    (e : OpenPartialHomeomorph E E)
    (he : ∀ x, e x = (f x).1) (hes : e.source = s)
    (het : e.target = (fun x => (f x).1) '' s)
    (hi : LipschitzOnWith (1 - c)⁻¹ e.symm e.target)
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s)
    (hh : LipschitzOnWith c (fun x => (f x).1 - x) s) (hc : c < 1) :
    let g : E → F := fun y => (f (e.symm y)).2
    ContDiffOn ℝ 2 g ((fun x => (f x).1) '' s) ∧
      ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ *
          ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ *
            (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 +
        ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ *
          (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 2 := by
  let g : E → F := fun y => (f (e.symm y)).2
  have heq : (e : E → E) = fun x => (f x).1 := funext he
  have hce : ContDiffOn ℝ 2 e e.source := by rw [heq, hes]; exact hf.fst
  have hlip : LipschitzOnWith c (fun x => e x - x) e.source := by
    rw [heq, hes]
    exact hh
  have hci (y : E) (hy : y ∈ e.target) : ContDiffAt ℝ 2 e.symm y :=
    e.contDiffAt_symm_of_lipschitz_sub_id hce (by norm_num) hlip hc hy
  have hsrc (x : E) (hx : x ∈ s) : x ∈ e.source := hes ▸ hx
  have htgt (x : E) (hx : x ∈ s) : e x ∈ e.target := e.map_source (hsrc x hx)
  have hdi (y : E) (hy : y ∈ e.target) : ‖fderiv ℝ e.symm y‖ ≤ ((1 - c)⁻¹ : ℝ≥0) :=
    norm_fderiv_le_of_lipschitzOn ℝ (e.open_target.mem_nhds hy) hi
  have hd2i (x : E) (hx : x ∈ s) : ‖fderiv ℝ (fderiv ℝ e.symm) (e x)‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ *
        (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 := by
    have hca := hce.contDiffAt (e.open_source.mem_nhds (hsrc x hx))
    have hca' : ContDiffAt ℝ 2 e (e.symm (e x)) := by
      rwa [e.left_inv (hsrc x hx)]
    apply (e.norm_fderiv_fderiv_symm_le (htgt x hx) hca' (hci _ (htgt x hx))).trans
    rw [e.left_inv (hsrc x hx)]
    have heD : fderiv ℝ (fderiv ℝ e) x =
        fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x := by rw [heq]
    rw [heD]
    gcongr
    exact hdi _ (htgt x hx)
  refine ⟨?_, ?_⟩
  · change ContDiffOn ℝ 2 g ((fun x => (f x).1) '' s)
    rw [← het]
    apply hf.snd.comp (fun y hy => (hci y hy).contDiffWithinAt)
    intro y hy
    have h := e.map_target hy
    rwa [hes] at h
  · intro x hx
    change ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤ _
    rw [← he]
    have hvx : ContDiffAt ℝ 2 (fun y => (f y).2) (e.symm (e x)) := by
      rw [e.left_inv (hsrc x hx)]
      exact hf.snd.contDiffAt (hs.mem_nhds hx)
    have hb := (hci _ (htgt x hx)).norm_fderiv_fderiv_comp_le hvx
    simp only [e.left_inv (hsrc x hx)] at hb
    apply hb.trans
    rw [mul_assoc ‖fderiv ℝ (fun y => (f y).2) x‖]
    gcongr
    · exact hd2i x hx
    · exact hdi _ (htgt x hx)

/-- One horizontal inverse gives the exact image graph, its first derivative,
and a conditional second-derivative estimate for that same graph. The first-order
construction requires no second jet. -/
theorem exists_contDiffOn_graph_with_horizontal_inverse
    {f : E → E × F} {s : Set E} {c : ℝ≥0} {n : WithTop ℕ∞}
    (hs : IsOpen s) (hf : ContDiffOn ℝ n f s) (hn : 1 ≤ n)
    (hh : LipschitzOnWith c (fun x => (f x).1 - x) s) (hc : c < 1) :
    ∃ e : OpenPartialHomeomorph E E,
      (∀ x, e x = (f x).1) ∧ e.source = s ∧
      e.target = (fun x => (f x).1) '' s ∧
      LipschitzOnWith (1 - c)⁻¹ e.symm e.target ∧
      (∀ y ∈ e.target, ContDiffAt ℝ n e.symm y) ∧
      let g : E → F := fun y => (f (e.symm y)).2
      ContDiffOn ℝ n g ((fun x => (f x).1) '' s) ∧
      f '' s = ((fun x => (f x).1) '' s).graphOn g ∧
      (∀ x ∈ s, g (f x).1 = (f x).2) ∧
      (∀ x ∈ s, fderiv ℝ g (f x).1 =
        (fderiv ℝ (fun y => (f y).2) x).comp (fderiv ℝ e.symm (f x).1)) ∧
      (∀ x ∈ s, ‖fderiv ℝ g (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ * ((1 - c)⁻¹ : ℝ≥0)) ∧
      InjOn f s ∧
      (ContDiffOn ℝ 2 f s →
        ContDiffOn ℝ 2 g ((fun x => (f x).1) '' s) ∧
          ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤
            ‖fderiv ℝ (fun y => (f y).2) x‖ *
              ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ *
                (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 +
            ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ *
              (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 2) := by
  obtain ⟨e, he, hes, het, hi⟩ := hh.exists_openPartialHomeomorph_of_sub_id hs hc
  have hn0 : n ≠ 0 := by intro h; subst n; norm_num at hn
  have heq : (e : E → E) = fun x => (f x).1 := funext he
  have hce : ContDiffOn ℝ n e e.source := by rw [heq, hes]; exact hf.fst
  have hlip : LipschitzOnWith c (fun x => e x - x) e.source := by rw [heq, hes]; exact hh
  have hci (y : E) (hy : y ∈ e.target) : ContDiffAt ℝ n e.symm y :=
    e.contDiffAt_symm_of_lipschitz_sub_id hce hn hlip hc hy
  have hsrc (x : E) (hx : x ∈ s) : x ∈ e.source := hes ▸ hx
  have htgt (x : E) (hx : x ∈ s) : e x ∈ e.target := e.map_source (hsrc x hx)
  let g : E → F := fun x => (f (e.symm x)).2
  have hgv (x : E) (hx : x ∈ s) : g (f x).1 = (f x).2 := by
    rw [← he]
    simp only [g, e.left_inv (hsrc x hx)]
  have hdi (y : E) (hy : y ∈ e.target) : ‖fderiv ℝ e.symm y‖ ≤ ((1 - c)⁻¹ : ℝ≥0) :=
    norm_fderiv_le_of_lipschitzOn ℝ (e.open_target.mem_nhds hy) hi
  have hgd (x : E) (hx : x ∈ s) : fderiv ℝ g (f x).1 =
      (fderiv ℝ (fun y => (f y).2) x).comp (fderiv ℝ e.symm (f x).1) := by
    rw [← he]
    have hvx := hf.snd.contDiffAt (hs.mem_nhds hx)
    have hvx' : ContDiffAt ℝ n (fun y => (f y).2) (e.symm (e x)) := by
      rwa [e.left_inv (hsrc x hx)]
    simpa only [e.left_inv (hsrc x hx)] using
      fderiv_fun_comp (e x) (hvx'.differentiableAt hn0)
        ((hci _ (htgt x hx)).differentiableAt hn0)
  refine ⟨e, he, hes, het, hi, hci, ?_⟩
  change ContDiffOn ℝ n g ((fun x => (f x).1) '' s) ∧
    f '' s = ((fun x => (f x).1) '' s).graphOn g ∧
    (∀ x ∈ s, g (f x).1 = (f x).2) ∧
    (∀ x ∈ s, fderiv ℝ g (f x).1 =
      (fderiv ℝ (fun y => (f y).2) x).comp (fderiv ℝ e.symm (f x).1)) ∧
    (∀ x ∈ s, ‖fderiv ℝ g (f x).1‖ ≤
      ‖fderiv ℝ (fun y => (f y).2) x‖ * ((1 - c)⁻¹ : ℝ≥0)) ∧ InjOn f s ∧
      (ContDiffOn ℝ 2 f s →
        ContDiffOn ℝ 2 g ((fun x => (f x).1) '' s) ∧
          ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤
            ‖fderiv ℝ (fun y => (f y).2) x‖ *
              ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ *
                (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 +
            ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ *
              (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 2)
  refine ⟨?_, ?_, hgv, hgd, ?_, ?_, ?_⟩
  · rw [← het]
    apply hf.snd.comp (fun y hy => (hci y hy).contDiffWithinAt)
    intro y hy
    have h := e.map_target hy
    rwa [hes] at h
  · ext z
    simp only [mem_graphOn]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hgv x hx⟩
    · rintro ⟨⟨x, hx, hxz⟩, hz⟩
      change (f x).1 = z.1 at hxz
      refine ⟨x, hx, Prod.ext hxz ?_⟩
      rw [← hgv x hx, hxz]
      exact hz
  · intro x hx
    rw [hgd x hx]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [he] using hdi _ (htgt x hx)) (norm_nonneg _))
  · intro x hx y hy h
    apply e.injOn (hsrc x hx) (hsrc y hy)
    rw [he, he]
    exact congrArg Prod.fst h
  · intro hf₂
    exact graph_second_derivative_bounds_of_horizontal_inverse e he hes het hi hs hf₂ hh hc

/-- A local image with almost-identity horizontal component is a graph on its
exact horizontal image. Quantitative control uses only the first derivative;
qualitative regularity may be any order at least one. No second jet or smooth
extension of the original local graph is assumed. -/
theorem exists_contDiffOn_graph_with_fderiv_bound
    {f : E → E × F} {s : Set E} {c : ℝ≥0} {n : WithTop ℕ∞}
    (hs : IsOpen s) (hf : ContDiffOn ℝ n f s) (hn : 1 ≤ n)
    (hh : LipschitzOnWith c (fun x => (f x).1 - x) s) (hc : c < 1) :
    ∃ g : E → F, ContDiffOn ℝ n g ((fun x => (f x).1) '' s) ∧
      f '' s = ((fun x => (f x).1) '' s).graphOn g ∧
      (∀ x ∈ s, g (f x).1 = (f x).2) ∧
      (∀ x ∈ s, ‖fderiv ℝ g (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ * ((1 - c)⁻¹ : ℝ≥0)) ∧
      InjOn f s := by
  obtain ⟨e, _he, _hes, _het, _hi, _hci, hg, himage, hgv, _hgd, hg1, hinj, _hupgrade⟩ :=
    exists_contDiffOn_graph_with_horizontal_inverse hs hf hn hh hc
  exact ⟨fun y => (f (e.symm y)).2, hg, himage, hgv, hg1, hinj⟩

/-- A `C²` image patch is a graph on the exact horizontal image, with pointwise
first and second derivative estimates. No globally defined smooth extension is needed. -/
theorem exists_contDiffOn_graph_with_derivative_bounds
    {f : E → E × F} {s : Set E} {c : ℝ≥0} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s)
    (hh : LipschitzOnWith c (fun x => (f x).1 - x) s) (hc : c < 1) :
    ∃ g : E → F, ContDiffOn ℝ 2 g ((fun x => (f x).1) '' s) ∧
      f '' s = ((fun x => (f x).1) '' s).graphOn g ∧
      (∀ x ∈ s, g (f x).1 = (f x).2) ∧
      (∀ x ∈ s, ‖fderiv ℝ g (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ * ((1 - c)⁻¹ : ℝ≥0)) ∧
      (∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ *
          ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ * (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 +
        ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ * (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 2) ∧
      InjOn f s := by
  obtain ⟨e, _he, _hes, _het, _hi, _hci, hg, himage, hgv, _hgd, hg1,
      hinj, hupgrade⟩ :=
    exists_contDiffOn_graph_with_horizontal_inverse hs hf (by norm_num) hh hc
  exact ⟨fun y => (f (e.symm y)).2, hg, himage, hgv, hg1, (hupgrade hf).2, hinj⟩
