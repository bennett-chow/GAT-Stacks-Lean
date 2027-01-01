/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.LocalGraphTransform
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import HarmonicMaps.Analysis.WeightedMapPerturbation
import HarmonicMaps.Analysis.FirstOrderGraphPerturbation

/-! # A weighted graph image with coverage reset and partial recurrence

The same graph retains the old height and slope outside full coverage. The
literal comparison has vertical component (1-sum weights)*u; its derivative
retains the cutoff budget times the old height. The old public statements are
projection and zero-error wrappers of this primary.

Source: Chow--Jiang--Naber, Chapter6, l:reifenberg:first_order_weighted_graph
and c:reifenberg:intrinsic_graph_partial_coverage, working revision V195.
-/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped NNReal Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The same actual weighted image has both a coverage reset on `A` and a
partial-coverage recurrence everywhere in `U`. The recurrence retains old height
and slope, with the cutoff contribution `M * h`. Its height/slope parameters are
quantified after the graph witness, so all such bounds hold for the same graph.
All norms on the product are its ordinary maximum norm. -/
theorem exists_contDiffOn_graph_perturbed_weighted_image_with_recurrence
    (I : Finset ι) (φ : ι → E × F → ℝ) (p : ι → E × F → E × F)
    (S : E × F → E × F)
    {u : E → F} {U A : Set E} {δ₀ δ₁ M e₀ e₁ : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hc : δ₁ + M * δ₀ + e₁ < 1)
    (hφ : ∀ x ∈ U, ∀ i ∈ I, ContDiffAt ℝ 1 (φ i) (x, u x))
    (hp : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ContDiffAt ℝ 1 (p i) (x, u x))
    (hweight : ∀ x ∈ U, ∀ i ∈ I, 0 ≤ φ i (x, u x))
    (hsum : ∀ x ∈ U, ∑ i ∈ I, φ i (x, u x) ≤ 1)
    (hcut : ∀ x ∈ U, ∑ i ∈ I, ‖fderiv ℝ (φ i) (x, u x)‖ ≤ (M : ℝ) / r)
    (hvalue : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ‖p i (x, u x) - (x, 0)‖ ≤ (δ₀ : ℝ) * r)
    (hderiv : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ‖fderiv ℝ (p i) (x, u x) - (ContinuousLinearMap.fst ℝ E F).prod 0‖ ≤ δ₁)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (x, u x), ∑ i ∈ I, φ i z = 1)
    (hS : ∀ x ∈ U, ContDiffAt ℝ 1 S (x, u x))
    (hSvalue : ∀ x ∈ U,
      ‖S (x, u x) - ((x, u x) + ∑ i ∈ I, φ i (x, u x) • (p i (x, u x) - (x, u x)))‖ ≤
        (e₀ : ℝ) * r)
    (hSderiv : ∀ x ∈ U,
      ‖fderiv ℝ S (x, u x) -
        fderiv ℝ (fun z => z + ∑ i ∈ I, φ i z • (p i z - z)) (x, u x)‖ ≤ e₁) :
    let H : E → E := fun x => (S (x, u x)).1
    let c : ℝ≥0 := δ₁ + M * δ₀ + e₁
    ∃ g : E → F, ContDiffOn ℝ 1 g (H '' U) ∧
      (fun x => S (x, u x)) '' U = (H '' U).graphOn g ∧
      (∀ x ∈ U, g (H x) = (S (x, u x)).2) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      InjOn (fun x => S (x, u x)) U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      (∀ x ∈ U, ∀ (h ε : ℝ), ‖u x‖ ≤ h * r → ‖fderiv ℝ u x‖ ≤ ε →
        ‖g (H x)‖ ≤ (h + (δ₀ : ℝ) + (e₀ : ℝ)) * r ∧
        ‖fderiv ℝ g (H x)‖ ≤ (ε + (M : ℝ) * h + (c : ℝ)) / (1 - (c : ℝ))) ∧
      ∀ (a : E) (t : ℝ), 0 ≤ t → closedBall a t ⊆ U →
        closedBall a ((1 - (c : ℝ)) * t - ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ⊆ H '' U := by
  let P : (E × F) →L[ℝ] E × F := (ContinuousLinearMap.fst ℝ E F).prod 0
  let R : E → E × F := fun x => (x, u x)
  let σ : E × F → E × F := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
  let σ₀ : E × F → E × F := fun z => z + ∑ i ∈ I, φ i z • (P z - z)
  let c : ℝ≥0 := δ₁ + M * δ₀ + e₁
  have hR : ContDiffOn ℝ 1 R U := contDiffOn_id.prodMk hu
  have hRa (x : E) (hx : x ∈ U) : ContDiffAt ℝ 1 R x :=
    hR.contDiffAt (hU.mem_nhds hx)
  have hR1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ R x‖ ≤ 1 := by
    have hd := differentiableAt_id.fderiv_prodMk
      ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
    simp only [id_eq, fderiv_id] at hd
    rw [hd, opNorm_prod, Prod.norm_def]
    exact max_le ContinuousLinearMap.norm_id_le (hu1 x hx)
  have hb (x : E) (hx : x ∈ U) :
      ContDiffAt ℝ 1 σ (R x) ∧ ContDiffAt ℝ 1 σ₀ (R x) ∧
      ‖σ (R x) - σ₀ (R x)‖ ≤ (δ₀ : ℝ) * r ∧
      ‖fderiv ℝ σ (R x) - fderiv ℝ σ₀ (R x)‖ ≤ (δ₁ + M * δ₀ : ℝ≥0) := by
    apply weighted_map_perturbation_bounds I φ p (fun _ => P) (R x) hr
      δ₀.coe_nonneg δ₁.coe_nonneg (hφ x hx) (hweight x hx) (hsum x hx) (hcut x hx)
      (hp x hx) (fun _ _ _ => P.contDiff.contDiffAt)
    · exact hvalue x hx
    · simpa only [P.fderiv] using hderiv x hx
  have hvalueS (x : E) (hx : x ∈ U) :
      ‖S (R x) - σ₀ (R x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * r := by
    calc
      ‖S (R x) - σ₀ (R x)‖ ≤ ‖S (R x) - σ (R x)‖ + ‖σ (R x) - σ₀ (R x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (e₀ : ℝ) * r + (δ₀ : ℝ) * r :=
        add_le_add (hSvalue x hx) (hb x hx).2.2.1
      _ = ((δ₀ + e₀ : ℝ≥0) : ℝ) * r := by
        change (e₀ : ℝ) * r + (δ₀ : ℝ) * r = ((δ₀ : ℝ) + (e₀ : ℝ)) * r
        ring
  have hderivS (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ S (R x) - fderiv ℝ σ₀ (R x)‖ ≤ c := by
    calc
      ‖fderiv ℝ S (R x) - fderiv ℝ σ₀ (R x)‖ ≤
          ‖fderiv ℝ S (R x) - fderiv ℝ σ (R x)‖ +
            ‖fderiv ℝ σ (R x) - fderiv ℝ σ₀ (R x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (e₁ : ℝ) + ((δ₁ + M * δ₀ : ℝ≥0) : ℝ) :=
        add_le_add (hSderiv x hx) (hb x hx).2.2.2
      _ = c := by
        change (e₁ : ℝ) + ((δ₁ + M * δ₀ : ℝ≥0) : ℝ) =
          ((δ₁ + M * δ₀ : ℝ≥0) : ℝ) + (e₁ : ℝ)
        exact add_comm _ _
  have hf : ContDiffOn ℝ 1 (S ∘ R) U := fun x hx =>
    ((hS x hx).comp x (hRa x hx)).contDiffWithinAt
  have hf₀ : ContDiffOn ℝ 1 (σ₀ ∘ R) U := fun x hx =>
    ((hb x hx).2.1.comp x (hRa x hx)).contDiffWithinAt
  have hD (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (S ∘ R) x - fderiv ℝ (σ₀ ∘ R) x‖ ≤ c := by
    rw [fderiv_comp x ((hS x hx).differentiableAt (by norm_num))
      ((hRa x hx).differentiableAt (by norm_num)),
      fderiv_comp x ((hb x hx).2.1.differentiableAt (by norm_num))
        ((hRa x hx).differentiableAt (by norm_num)), ← sub_comp]
    apply (opNorm_comp_le _ _).trans
    simpa only [mul_one] using
      mul_le_mul (hderivS x hx) (hR1 x hx) (norm_nonneg _) c.coe_nonneg
  have hH₀ : (fun x => ((σ₀ ∘ R) x).1) = id := by
    funext x
    simp [σ₀, P, R, Prod.fst_sum]
  have hzero (z : E × F) (hz : ∑ i ∈ I, φ i z = 1) : (σ₀ z).2 = 0 := by
    have heq : σ₀ z = P z := by
      dsimp only [σ₀]
      rw [← Finset.sum_smul, hz, one_smul]
      abel
    rw [heq]
    rfl
  have hcore (x : E) (hx : x ∈ A) :
      (fun y => ((σ₀ ∘ R) y).2) =ᶠ[nhds x] fun _ => (0 : F) := by
    filter_upwards [(hRa x (hAU hx)).continuousAt.eventually (hcover x hx)] with y hy
    exact hzero (R y) hy
  have hHbound (x : E) (_hx : x ∈ U) :
      ‖fderiv ℝ (fun y => ((σ₀ ∘ R) y).1 - y) x‖ ≤ (0 : ℝ≥0) := by
    have heq : (fun y => ((σ₀ ∘ R) y).1 - y) = fun _ => (0 : E) := by
      funext y
      rw [congrFun hH₀ y]
      exact sub_self y
    rw [heq, fderiv_const_apply, norm_zero]
    exact le_rfl
  let χ : E × F → ℝ := fun z => ∑ i ∈ I, φ i z
  let θ : E → ℝ := fun x => 1 - χ (R x)
  have hχ (x : E) (hx : x ∈ U) : ContDiffAt ℝ 1 χ (R x) :=
    ContDiffAt.sum (fun i hi => hφ x hx i hi)
  have hχ1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ χ (R x)‖ ≤ (M : ℝ) / r := by
    change ‖fderiv ℝ (fun z => ∑ i ∈ I, φ i z) (R x)‖ ≤ (M : ℝ) / r
    rw [fderiv_fun_sum (fun i hi => (hφ x hx i hi).differentiableAt (by norm_num))]
    exact (norm_sum_le _ _).trans (hcut x hx)
  have hθ (x : E) (hx : x ∈ U) : DifferentiableAt ℝ θ x :=
    (differentiableAt_const (1 : ℝ)).sub
      (((hχ x hx).differentiableAt (by norm_num)).comp x
        ((hRa x hx).differentiableAt (by norm_num)))
  have hθ0 (x : E) (hx : x ∈ U) : 0 ≤ θ x ∧ θ x ≤ 1 := by
    have hχnonneg : 0 ≤ χ (R x) := Finset.sum_nonneg (fun i hi => hweight x hx i hi)
    change 0 ≤ 1 - χ (R x) ∧ 1 - χ (R x) ≤ 1
    exact ⟨sub_nonneg.mpr (hsum x hx), sub_le_self _ hχnonneg⟩
  have hθ1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ θ x‖ ≤ (M : ℝ) / r := by
    rw [fderiv_const_sub (1 : ℝ), norm_neg]
    change ‖fderiv ℝ (χ ∘ R) x‖ ≤ (M : ℝ) / r
    rw [fderiv_comp x ((hχ x hx).differentiableAt (by norm_num))
      ((hRa x hx).differentiableAt (by norm_num))]
    apply (opNorm_comp_le _ _).trans
    simpa only [mul_one] using
      mul_le_mul (hχ1 x hx) (hR1 x hx) (norm_nonneg _)
        (div_nonneg M.coe_nonneg hr.le)
  have hVeq : (fun x => ((σ₀ ∘ R) x).2) = fun x => θ x • u x := by
    funext x
    change ((R x + ∑ i ∈ I, φ i (R x) • (P (R x) - R x))).2 = _
    rw [← Finset.sum_smul]
    change u x + (∑ i ∈ I, φ i (R x)) • ((0 : F) - u x) =
      (1 - ∑ i ∈ I, φ i (R x)) • u x
    rw [_root_.zero_sub, _root_.smul_neg, _root_.sub_smul, _root_.one_smul,
      _root_.sub_eq_add_neg]
  have hVglobal (x : E) (hx : x ∈ U) : ‖((σ₀ ∘ R) x).2‖ ≤ ‖u x‖ := by
    rw [congrFun hVeq x, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 x hx).1]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hθ0 x hx).2 (norm_nonneg (u x))
  have hDVglobal (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fun y => ((σ₀ ∘ R) y).2) x‖ ≤
        ‖fderiv ℝ u x‖ + ((M : ℝ) / r) * ‖u x‖ := by
    rw [hVeq, fderiv_fun_smul (hθ x hx)
      ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 x hx).1,
      norm_smulRight_apply]
    exact add_le_add
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hθ0 x hx).2 (norm_nonneg (fderiv ℝ u x)))
      (mul_le_mul_of_nonneg_right (hθ1 x hx) (norm_nonneg (u x)))
  obtain ⟨g, hg, hi, hpv, hh, hd, hinj, hopen, hlip, hcov⟩ :=
    exists_contDiffOn_graph_of_first_order_perturbation_with_pointwise_bounds
      (f := S ∘ R) (f₀ := σ₀ ∘ R) (c₀ := 0) (e₁ := c)
      hU hUc hf (hf₀.differentiableOn (by norm_num)) (by norm_num)
      (by simpa only [zero_add] using hc) hvalueS hD hHbound
  have hpos : 0 < 1 - (c : ℝ) := sub_pos.mpr (by exact_mod_cast hc)
  have hh' (x : E) (hx : x ∈ U) :
      ‖g ((S (R x)).1)‖ ≤ ‖((σ₀ ∘ R) x).2‖ + ((δ₀ + e₀ : ℝ≥0) : ℝ) * r := hh x hx
  have hd' (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ g ((S (R x)).1)‖ ≤
        (‖fderiv ℝ (fun y => ((σ₀ ∘ R) y).2) x‖ + (c : ℝ)) / (1 - (c : ℝ)) := by
    simpa only [Function.comp_apply, NNReal.coe_zero, sub_zero] using hd x hx
  refine ⟨g, hg, hi, hpv, ?_, ?_, hinj, hopen, ?_, ?_, ?_⟩
  · intro x hx
    have hz := (hcore x hx).eq_of_nhds
    simpa only [hz, norm_zero, zero_add] using hh' x (hAU hx)
  · intro x hx
    have hz := (hcore x hx).fderiv_eq (𝕜 := ℝ)
    simpa only [hz, fderiv_const_apply, norm_zero, zero_add] using hd' x (hAU hx)
  · simpa only [Function.comp_apply, R, c, zero_add] using hlip
  · intro x hx h ε hheight hslope
    constructor
    · calc
        ‖g ((S (R x)).1)‖ ≤ ‖((σ₀ ∘ R) x).2‖ + ((δ₀ + e₀ : ℝ≥0) : ℝ) * r := hh' x hx
        _ ≤ h * r + ((δ₀ + e₀ : ℝ≥0) : ℝ) * r :=
          add_le_add ((hVglobal x hx).trans hheight) le_rfl
        _ = (h + (δ₀ : ℝ) + (e₀ : ℝ)) * r := by
          simp only [NNReal.coe_add]
          ring
    · have hcutheight : ((M : ℝ) / r) * ‖u x‖ ≤ (M : ℝ) * h := by
        calc
          ((M : ℝ) / r) * ‖u x‖ ≤ ((M : ℝ) / r) * (h * r) :=
            mul_le_mul_of_nonneg_left hheight (div_nonneg M.coe_nonneg hr.le)
          _ = (M : ℝ) * h := by field_simp [ne_of_gt hr]
      exact (hd' x hx).trans (div_le_div_of_nonneg_right
        (add_le_add ((hDVglobal x hx).trans (add_le_add hslope hcutheight)) le_rfl) hpos.le)
  · intro a t ht hball
    have haH : (σ₀ (a, u a)).1 = a := congrFun hH₀ a
    simpa only [NNReal.coe_zero, Function.comp_apply, R, haH, dist_self,
      sub_zero, c] using hcov a t ht hball

/-- An actual C¹ perturbation of the same finite weighted update is an exact
C¹ graph. The additional value error is `e₀ * r` and the additional ambient
operator error is `e₁`; the graph budget is `δ₁ + M * δ₀ + e₁`.
The same map `S`, horizontal image, and graph witness occur in every conclusion.
All norms on the product are its ordinary maximum norm. -/
theorem exists_contDiffOn_graph_perturbed_weighted_image_of_projection_bounds
    (I : Finset ι) (φ : ι → E × F → ℝ) (p : ι → E × F → E × F)
    (S : E × F → E × F)
    {u : E → F} {U A : Set E} {δ₀ δ₁ M e₀ e₁ : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hc : δ₁ + M * δ₀ + e₁ < 1)
    (hφ : ∀ x ∈ U, ∀ i ∈ I, ContDiffAt ℝ 1 (φ i) (x, u x))
    (hp : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ContDiffAt ℝ 1 (p i) (x, u x))
    (hweight : ∀ x ∈ U, ∀ i ∈ I, 0 ≤ φ i (x, u x))
    (hsum : ∀ x ∈ U, ∑ i ∈ I, φ i (x, u x) ≤ 1)
    (hcut : ∀ x ∈ U, ∑ i ∈ I, ‖fderiv ℝ (φ i) (x, u x)‖ ≤ (M : ℝ) / r)
    (hvalue : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ‖p i (x, u x) - (x, 0)‖ ≤ (δ₀ : ℝ) * r)
    (hderiv : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ‖fderiv ℝ (p i) (x, u x) - (ContinuousLinearMap.fst ℝ E F).prod 0‖ ≤ δ₁)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (x, u x), ∑ i ∈ I, φ i z = 1)
    (hS : ∀ x ∈ U, ContDiffAt ℝ 1 S (x, u x))
    (hSvalue : ∀ x ∈ U,
      ‖S (x, u x) - ((x, u x) + ∑ i ∈ I, φ i (x, u x) • (p i (x, u x) - (x, u x)))‖ ≤
        (e₀ : ℝ) * r)
    (hSderiv : ∀ x ∈ U,
      ‖fderiv ℝ S (x, u x) -
        fderiv ℝ (fun z => z + ∑ i ∈ I, φ i z • (p i z - z)) (x, u x)‖ ≤ e₁) :
    let H : E → E := fun x => (S (x, u x)).1
    let c : ℝ≥0 := δ₁ + M * δ₀ + e₁
    ∃ g : E → F, ContDiffOn ℝ 1 g (H '' U) ∧
      (fun x => S (x, u x)) '' U = (H '' U).graphOn g ∧
      (∀ x ∈ U, g (H x) = (S (x, u x)).2) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      InjOn (fun x => S (x, u x)) U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      ∀ (a : E) (t : ℝ), 0 ≤ t → closedBall a t ⊆ U →
        closedBall a ((1 - (c : ℝ)) * t - ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ⊆ H '' U := by
  obtain ⟨g, hg, hi, hpv, hh, hd, hinj, hopen, hlip, _hrec, hcov⟩ :=
    exists_contDiffOn_graph_perturbed_weighted_image_with_recurrence I φ p S
      hr hU hUc hAU hu hu1 hc hφ hp hweight hsum hcut hvalue hderiv hcover
      hS hSvalue hSderiv
  exact ⟨g, hg, hi, hpv, hh, hd, hinj, hopen, hlip, hcov⟩

/-- A finite weighted image of a C¹ graph is an exact C¹ graph with reset height,
slope and coverage, using only value and first-derivative projection errors.
All comparisons concern the actual maps on the closed supports of their weights. -/
theorem exists_contDiffOn_graph_weighted_image_of_projection_bounds
    (I : Finset ι) (φ : ι → E × F → ℝ) (p : ι → E × F → E × F)
    {u : E → F} {U A : Set E} {δ₀ δ₁ M : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hc : δ₁ + M * δ₀ < 1)
    (hφ : ∀ x ∈ U, ∀ i ∈ I, ContDiffAt ℝ 1 (φ i) (x, u x))
    (hp : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ContDiffAt ℝ 1 (p i) (x, u x))
    (hweight : ∀ x ∈ U, ∀ i ∈ I, 0 ≤ φ i (x, u x))
    (hsum : ∀ x ∈ U, ∑ i ∈ I, φ i (x, u x) ≤ 1)
    (hcut : ∀ x ∈ U, ∑ i ∈ I, ‖fderiv ℝ (φ i) (x, u x)‖ ≤ (M : ℝ) / r)
    (hvalue : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ‖p i (x, u x) - (x, 0)‖ ≤ (δ₀ : ℝ) * r)
    (hderiv : ∀ x ∈ U, ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
      ‖fderiv ℝ (p i) (x, u x) - (ContinuousLinearMap.fst ℝ E F).prod 0‖ ≤ δ₁)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (x, u x), ∑ i ∈ I, φ i z = 1) :
    let σ : E × F → E × F := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
    let H : E → E := fun x => (σ (x, u x)).1
    let c : ℝ≥0 := δ₁ + M * δ₀
    ∃ g : E → F, ContDiffOn ℝ 1 g (H '' U) ∧
      (fun x => σ (x, u x)) '' U = (H '' U).graphOn g ∧
      (∀ x ∈ U, g (H x) = (σ (x, u x)).2) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ (δ₀ : ℝ) * r) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      InjOn (fun x => σ (x, u x)) U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      ∀ (a : E) (t : ℝ), 0 ≤ t → closedBall a t ⊆ U →
        closedBall a ((1 - (c : ℝ)) * t - (δ₀ : ℝ) * r) ⊆ H '' U := by
  let P : (E × F) →L[ℝ] E × F := (ContinuousLinearMap.fst ℝ E F).prod 0
  let σ : E × F → E × F := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
  have hσ (x : E) (hx : x ∈ U) : ContDiffAt ℝ 1 σ (x, u x) := by
    have hderivP : ∀ i ∈ I, (x, u x) ∈ tsupport (φ i) →
        ‖fderiv ℝ (p i) (x, u x) - fderiv ℝ (fun z => P z) (x, u x)‖ ≤ δ₁ := by
      simpa only [P.fderiv] using hderiv x hx
    exact (weighted_map_perturbation_bounds I φ p (fun _ z => P z) (x, u x) hr
      δ₀.coe_nonneg δ₁.coe_nonneg (hφ x hx) (hweight x hx) (hsum x hx) (hcut x hx)
      (hp x hx) (fun _ _ _ => P.contDiff.contDiffAt) (hvalue x hx) hderivP).1
  simpa only [σ, add_zero, NNReal.coe_zero, zero_mul] using
    exists_contDiffOn_graph_perturbed_weighted_image_of_projection_bounds I φ p σ
      (e₀ := 0) (e₁ := 0) hr hU hUc hAU hu hu1 (by simpa only [add_zero] using hc)
      hφ hp hweight hsum hcut hvalue hderiv hcover hσ
      (fun x _hx => by
        change ‖σ (x, u x) - σ (x, u x)‖ ≤ (0 : ℝ) * r
        simp only [sub_self, norm_zero, zero_mul, le_refl])
      (fun x _hx => by
        change ‖fderiv ℝ σ (x, u x) - fderiv ℝ σ (x, u x)‖ ≤ (0 : ℝ)
        simp only [sub_self, norm_zero, le_refl])

end
