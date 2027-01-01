/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convex.SupportingApproximation
import RicciFlow.MeasureTheory.Integral.Hinge
import Mathlib.Topology.Order.Monotone

/-!
# Hinge order implies full convex order

Equal means, actual constructed supporting envelopes, and countable directed
monotone convergence. Nonnegative affine residuals retain infinite positive
expectations. The finite-expectation corollary first proves integrability.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal

namespace MeasureTheory

private theorem integrable_list_hinges {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ)
    (terms : List (ℝ × ℝ)) :
    Integrable (fun ω => (terms.map (fun c => c.1 * max (X ω - c.2) 0)).sum) μ := by
  induction terms with
  | nil => simpa only [List.map_nil,List.sum_nil] using (integrable_const (0 : ℝ))
  | cons c terms ih =>
    have hh : Integrable (fun ω => c.1 * max (X ω - c.2) 0 +
        (terms.map (fun d => d.1 * max (X ω - d.2) 0)).sum) μ :=
      ((integrable_hinge hX c.2).const_mul c.1).add ih
    simpa only [List.map_cons,List.sum_cons] using hh

private theorem integral_list_hinges_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Integrable X μ) (hY : Integrable Y ν)
    (hhinge : ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ξ, max (Y ξ - t) 0 ∂ν)
    (terms : List (ℝ × ℝ)) (hw : ∀ c ∈ terms, 0 ≤ c.1) :
    (∫ ω, (terms.map (fun c => c.1 * max (X ω - c.2) 0)).sum ∂μ) ≤
      ∫ ξ, (terms.map (fun c => c.1 * max (Y ξ - c.2) 0)).sum ∂ν := by
  induction terms with
  | nil => simp
  | cons c terms ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add ((integrable_hinge hX c.2).const_mul c.1) (integrable_list_hinges hX terms),
      integral_add ((integrable_hinge hY c.2).const_mul c.1) (integrable_list_hinges hY terms),
      integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hhinge c.2) (hw c (by simp)))
      (ih (fun d hd => hw d (by simp [hd])))

/-- Affine functions plus positive hinge sums preserve an integrable equal-mean hinge comparison. -/
theorem integral_affine_hinge_sum_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Integrable X μ) (hY : Integrable Y ν)
    (hmean : (∫ ω, X ω ∂μ) = ∫ ξ, Y ξ ∂ν)
    (hhinge : ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ξ, max (Y ξ - t) 0 ∂ν)
    (α β : ℝ) (terms : List (ℝ × ℝ)) (hw : ∀ c ∈ terms, 0 ≤ c.1) :
    (∫ ω, α * X ω + β + (terms.map (fun c => c.1 * max (X ω - c.2) 0)).sum ∂μ) ≤
      ∫ ξ, α * Y ξ + β + (terms.map (fun c => c.1 * max (Y ξ - c.2) 0)).sum ∂ν := by
  have hiX : Integrable (fun ω => α * X ω + β) μ := (hX.const_mul α).add (integrable_const β)
  have hiY : Integrable (fun ξ => α * Y ξ + β) ν := (hY.const_mul α).add (integrable_const β)
  rw [integral_add hiX (integrable_list_hinges hX terms),
    integral_add hiY (integrable_list_hinges hY terms),
    integral_add (hX.const_mul α) (integrable_const β),
    integral_add (hY.const_mul α) (integrable_const β),
    integral_const_mul,integral_const_mul,hmean]
  simp only [integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (integral_list_hinges_le hX hY hhinge terms hw)

/-- Every actual finite supporting envelope is integrable when its argument is integrable. -/
theorem integrable_finiteRationalSupportEnvelope
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) {f a b : ℝ → ℝ}
    (hle : ∀ z x, a z * x + b z ≤ f x) (htouch : ∀ z, a z * z + b z = f z) (s : Finset ℚ) :
    Integrable (fun ω => Real.finiteRationalSupportEnvelope a b s (X ω)) μ := by
  classical
  obtain ⟨α,β,terms,_,hrep⟩ := Real.exists_positive_hinge_representation hle htouch
    (insert 0 (s.image (fun r : ℚ => (r : ℝ)))) (Finset.insert_nonempty _ _)
  have hi := ((hX.const_mul α).add (integrable_const β)).add (integrable_list_hinges hX terms)
  apply hi.congr
  exact Filter.Eventually.of_forall (fun ω => (hrep (X ω)).symm)

/-- Equal means and hinge comparisons imply comparison for the constructed finite envelopes. -/
theorem integral_finiteRationalSupportEnvelope_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Integrable X μ) (hY : Integrable Y ν)
    (hmean : (∫ ω, X ω ∂μ) = ∫ ξ, Y ξ ∂ν)
    (hhinge : ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ξ, max (Y ξ - t) 0 ∂ν)
    {f a b : ℝ → ℝ} (hle : ∀ z x, a z * x + b z ≤ f x)
    (htouch : ∀ z, a z * z + b z = f z) (s : Finset ℚ) :
    (∫ ω, Real.finiteRationalSupportEnvelope a b s (X ω) ∂μ) ≤
      ∫ ξ, Real.finiteRationalSupportEnvelope a b s (Y ξ) ∂ν := by
  classical
  obtain ⟨α,β,terms,hw,hrep⟩ := Real.exists_positive_hinge_representation hle htouch
    (insert 0 (s.image (fun r : ℚ => (r : ℝ)))) (Finset.insert_nonempty _ _)
  unfold Real.finiteRationalSupportEnvelope
  simp_rw [hrep]
  exact integral_affine_hinge_sum_le hX hY hmean hhinge α β terms hw

end MeasureTheory

namespace MeasureTheory

/-- Directed envelopes recover the extended convex expectation after affine subtraction. -/
theorem lintegral_convex_support_residual_eq_iSup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) {f a b : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hle : ∀ z x, a z * x + b z ≤ f x) (htouch : ∀ z, a z * z + b z = f z) :
    (∫⁻ ω, ENNReal.ofReal (f (X ω) - (a 0 * X ω + b 0)) ∂μ) =
      ⨆ s : Finset ℚ, ∫⁻ ω, ENNReal.ofReal
        (Real.finiteRationalSupportEnvelope a b s (X ω) - (a 0 * X ω + b 0)) ∂μ := by
  have hpoint (x : ℝ) : ENNReal.ofReal (f x - (a 0 * x + b 0)) =
      ⨆ s : Finset ℚ, ENNReal.ofReal
        (Real.finiteRationalSupportEnvelope a b s x - (a 0 * x + b 0)) := by
    have hb : BddAbove (range (fun s : Finset ℚ => Real.finiteRationalSupportEnvelope a b s x)) :=
      ⟨f x,by rintro _ ⟨s,rfl⟩; exact Real.finiteRationalSupportEnvelope_le hle s x⟩
    have hh := Monotone.map_ciSup_of_continuousAt
      (f := fun y : ℝ => ENNReal.ofReal (y - (a 0 * x + b 0)))
      (g := fun s : Finset ℚ => Real.finiteRationalSupportEnvelope a b s x)
      (ENNReal.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt
      (fun u v huv => ENNReal.ofReal_le_ofReal (sub_le_sub_right huv _)) hb
    simpa only [Real.iSup_finiteRationalSupportEnvelope hf hle htouch x] using hh
  simp_rw [hpoint]
  apply lintegral_iSup_directed
  · intro s
    have hi := (integrable_finiteRationalSupportEnvelope hX hle htouch s).sub
      ((hX.const_mul (a 0)).add (integrable_const (b 0)))
    exact hi.aemeasurable.ennreal_ofReal
  · intro s t
    refine ⟨s ∪ t,?_,?_⟩
    · intro ω
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right
        (Real.finiteRationalSupportEnvelope_mono a b Finset.subset_union_left (X ω)) _)
    · intro ω
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right
        (Real.finiteRationalSupportEnvelope_mono a b Finset.subset_union_right (X ω)) _)

/-- Hinge order and equal means imply extended convex order for constructed touching supports. -/
theorem lintegral_convex_support_residual_le_of_hinge
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Integrable X μ) (hY : Integrable Y ν)
    (hmean : (∫ ω, X ω ∂μ) = ∫ ξ, Y ξ ∂ν)
    (hhinge : ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ξ, max (Y ξ - t) 0 ∂ν)
    {f a b : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hle : ∀ z x, a z * x + b z ≤ f x) (htouch : ∀ z, a z * z + b z = f z) :
    (∫⁻ ω, ENNReal.ofReal (f (X ω) - (a 0 * X ω + b 0)) ∂μ) ≤
      ∫⁻ ξ, ENNReal.ofReal (f (Y ξ) - (a 0 * Y ξ + b 0)) ∂ν := by
  rw [lintegral_convex_support_residual_eq_iSup hX hf hle htouch,
    lintegral_convex_support_residual_eq_iSup hY hf hle htouch]
  apply iSup_mono
  intro s
  have hLX : Integrable (fun ω => a 0 * X ω + b 0) μ :=
    (hX.const_mul (a 0)).add (integrable_const (b 0))
  have hLY : Integrable (fun ξ => a 0 * Y ξ + b 0) ν :=
    (hY.const_mul (a 0)).add (integrable_const (b 0))
  have hiX := integrable_finiteRationalSupportEnvelope hX hle htouch s
  have hiY := integrable_finiteRationalSupportEnvelope hY hle htouch s
  have hRX : Integrable (fun ω => Real.finiteRationalSupportEnvelope a b s (X ω) -
      (a 0 * X ω + b 0)) μ := hiX.sub hLX
  have hRY : Integrable (fun ξ => Real.finiteRationalSupportEnvelope a b s (Y ξ) -
      (a 0 * Y ξ + b 0)) ν := hiY.sub hLY
  rw [← ofReal_integral_eq_lintegral_ofReal hRX
      (ae_of_all _ (fun ω => sub_nonneg.mpr
        (Real.zero_support_le_finiteRationalSupportEnvelope a b s (X ω)))),
    ← ofReal_integral_eq_lintegral_ofReal hRY
      (ae_of_all _ (fun ξ => sub_nonneg.mpr
        (Real.zero_support_le_finiteRationalSupportEnvelope a b s (Y ξ)))),
    integral_sub hiX hLX,integral_sub hiY hLY]
  apply ENNReal.ofReal_le_ofReal
  have he : (∫ ω, a 0 * X ω + b 0 ∂μ) = ∫ ξ, a 0 * Y ξ + b 0 ∂ν := by
    rw [integral_add (hX.const_mul (a 0)) (integrable_const (b 0)),
      integral_add (hY.const_mul (a 0)) (integrable_const (b 0)),
      integral_const_mul,integral_const_mul,hmean]
    simp only [integral_const,probReal_univ,one_smul]
  rw [he]
  exact sub_le_sub_right
    (integral_finiteRationalSupportEnvelope_le hX hY hmean hhinge hle htouch s) _

/-- Full finite-convex comparison from hinge order, retaining infinite positive expectations.
The subtracted affine function is the actual right-derivative support at zero. -/
theorem lintegral_convex_residual_le_of_hinge
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Integrable X μ) (hY : Integrable Y ν)
    (hmean : (∫ ω, X ω ∂μ) = ∫ ξ, Y ξ ∂ν)
    (hhinge : ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ξ, max (Y ξ - t) 0 ∂ν)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    (∫⁻ ω, ENNReal.ofReal (f (X ω) - f 0 - derivWithin f (Ioi 0) 0 * X ω) ∂μ) ≤
      ∫⁻ ξ, ENNReal.ofReal (f (Y ξ) - f 0 - derivWithin f (Ioi 0) 0 * Y ξ) ∂ν := by
  let a : ℝ → ℝ := fun z => derivWithin f (Ioi z) z
  let b : ℝ → ℝ := fun z => f z - a z * z
  have hle (z x : ℝ) : a z * x + b z ≤ f x := by
    have h := hf.rightDeriv_support_univ z x
    dsimp [a,b]
    nlinarith
  have htouch (z : ℝ) : a z * z + b z = f z := by dsimp [b]; ring
  have h := lintegral_convex_support_residual_le_of_hinge hX hY hmean hhinge hf hle htouch
  simpa only [a,b,mul_zero,sub_zero,sub_add_eq_sub_sub,sub_right_comm] using h

end MeasureTheory

namespace MeasureTheory

/-- Finite nonnegative residual expectation restores integrability of the actual convex function. -/
theorem integrable_convex_comp_of_residual_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : Integrable X μ) {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hfin : (∫⁻ ω, ENNReal.ofReal (f (X ω) - f 0 - derivWithin f (Ioi 0) 0 * X ω) ∂μ) < ∞) :
    Integrable (fun ω => f (X ω)) μ := by
  have hfc : Continuous f := continuousOn_univ.mp (by
    simpa only [interior_univ] using hf.continuousOn_interior)
  have hm : AEStronglyMeasurable
      (fun ω => f (X ω) - f 0 - derivWithin f (Ioi 0) 0 * X ω) μ :=
    (((hfc.measurable.comp_aemeasurable hX.aemeasurable).sub_const (f 0)).sub
      (hX.aemeasurable.const_mul (derivWithin f (Ioi 0) 0))).aestronglyMeasurable
  have hi : Integrable (fun ω => f (X ω) - f 0 - derivWithin f (Ioi 0) 0 * X ω) μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => hf.residual_nonneg (X ω)))).mpr hfin⟩
  have hh := (hi.add (integrable_const (f 0))).add (hX.const_mul (derivWithin f (Ioi 0) 0))
  apply hh.congr
  filter_upwards [] with ω
  dsimp
  ring

/-- Hinge order controls convex expectations and proves integrability from the upper law. -/
theorem integrable_and_integral_convex_le_of_hinge
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Integrable X μ) (hY : Integrable Y ν)
    (hmean : (∫ ω, X ω ∂μ) = ∫ ξ, Y ξ ∂ν)
    (hhinge : ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ξ, max (Y ξ - t) 0 ∂ν)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hfY : Integrable (fun ξ => f (Y ξ)) ν) :
    Integrable (fun ω => f (X ω)) μ ∧ (∫ ω, f (X ω) ∂μ) ≤ ∫ ξ, f (Y ξ) ∂ν := by
  have hiRY : Integrable (fun ξ => f (Y ξ) - f 0 - derivWithin f (Ioi 0) 0 * Y ξ) ν :=
    (hfY.sub (integrable_const (f 0))).sub (hY.const_mul (derivWithin f (Ioi 0) 0))
  have hRY : 0 ≤ᵐ[ν] (fun ξ => f (Y ξ) - f 0 - derivWithin f (Ioi 0) 0 * Y ξ) :=
    ae_of_all _ (fun ξ => hf.residual_nonneg (Y ξ))
  have hRX : 0 ≤ᵐ[μ] (fun ω => f (X ω) - f 0 - derivWithin f (Ioi 0) 0 * X ω) :=
    ae_of_all _ (fun ω => hf.residual_nonneg (X ω))
  have hle := lintegral_convex_residual_le_of_hinge hX hY hmean hhinge hf
  have hiX := integrable_convex_comp_of_residual_lt_top hX hf
    (hle.trans_lt ((hasFiniteIntegral_iff_ofReal hRY).mp hiRY.hasFiniteIntegral))
  refine ⟨hiX,?_⟩
  have hiRX : Integrable (fun ω => f (X ω) - f 0 - derivWithin f (Ioi 0) 0 * X ω) μ :=
    (hiX.sub (integrable_const (f 0))).sub (hX.const_mul (derivWithin f (Ioi 0) 0))
  rw [← ofReal_integral_eq_lintegral_ofReal hiRX hRX,
    ← ofReal_integral_eq_lintegral_ofReal hiRY hRY] at hle
  have hR := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).mpr hle
  simp only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hRX),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hRY)] at hR
  have hsubX : Integrable (fun ω => f (X ω) - f 0) μ := hiX.sub (integrable_const (f 0))
  have hsubY : Integrable (fun ξ => f (Y ξ) - f 0) ν := hfY.sub (integrable_const (f 0))
  rw [integral_sub hsubX (hX.const_mul _),integral_sub hsubY (hY.const_mul _),
    integral_sub hiX (integrable_const (f 0)),integral_sub hfY (integrable_const (f 0)),
    integral_const_mul,integral_const_mul,hmean] at hR
  simpa only [integral_const,probReal_univ,one_smul,sub_le_sub_iff_right] using hR

/-- Nonnegative convex expectations are compared directly, including infinite expectations. -/
theorem lintegral_nonneg_convex_le_of_hinge
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (hX : Integrable X μ) (hY : Integrable Y ν)
    (hmean : (∫ ω, X ω ∂μ) = ∫ ξ, Y ξ ∂ν)
    (hhinge : ∀ t : ℝ, (∫ ω, max (X ω - t) 0 ∂μ) ≤ ∫ ξ, max (Y ξ - t) 0 ∂ν)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x) :
    (∫⁻ ω, ENNReal.ofReal (f (X ω)) ∂μ) ≤ ∫⁻ ξ, ENNReal.ofReal (f (Y ξ)) ∂ν := by
  by_cases ht : (∫⁻ ξ, ENNReal.ofReal (f (Y ξ)) ∂ν) = ∞
  · rw [ht]
    exact le_top
  have hfc : Continuous f := continuousOn_univ.mp (by
    simpa only [interior_univ] using hf.continuousOn_interior)
  have hiY : Integrable (fun ξ => f (Y ξ)) ν :=
    ⟨(hfc.measurable.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ξ => hn (Y ξ)))).mpr
        (lt_top_iff_ne_top.mpr ht)⟩
  obtain ⟨hiX,h⟩ := integrable_and_integral_convex_le_of_hinge hX hY hmean hhinge hf hiY
  rw [← ofReal_integral_eq_lintegral_ofReal hiX (ae_of_all _ (fun ω => hn (X ω))),
    ← ofReal_integral_eq_lintegral_ofReal hiY (ae_of_all _ (fun ξ => hn (Y ξ)))]
  exact ENNReal.ofReal_le_ofReal h

end MeasureTheory
