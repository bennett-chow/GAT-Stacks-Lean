/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CompactSupportSurvivors
import RicciFlow.Geometry.Operator.AffineContinuityResidual
import RicciFlow.Analysis.Integration.NegativePartBudget

/-!
# Actual survivors from a profile normalized only initially

The actual Eulerian residual is jointly measurable, by composing its
Lagrangian representation with the inverse global flow. An explicit affine
density calculation bounds its integrated negative part. The positive-floor
profile then supplies the smoothness, positivity and initial probability
required by the whole-trajectory survivor theorem.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Inverting the actual flow gives joint Eulerian residual measurability. -/
theorem measurable_continuityResidual_compactSupport
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {ρ : ℝ → M → ℝ}
    (hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2)) :
    Measurable (fun p : ℝ × M => continuityResidual g m v ρ p.1 p.2) := by
  let Φ := _root_.Diffeomorph.compactSupportFlow v v.contMDiff hsupp
  have hr := measurable_continuityResidual_along_flow g v Φ
    (_root_.Diffeomorph.isMIntegralCurve_compactSupportFlow v v.contMDiff hsupp)
    (_root_.Diffeomorph.contMDiff_compactSupportFlow v v.contMDiff hsupp) hm hmpos hρ
  have hi := (_root_.Diffeomorph.contMDiff_compactSupportFlow_symm
    v v.contMDiff hsupp).continuous.measurable
  have hc := hr.comp (measurable_fst.prodMk hi)
  convert hc using 1
  funext p
  change continuityResidual g m v ρ p.1 p.2 =
    continuityResidual g m v ρ p.1 (Φ p.1 ((Φ p.1).symm p.2))
  rw [Diffeomorph.apply_symm_apply]
end DifferentialGeometry.Integral.Measure
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The actual affine density residual has the integrated transport-plus-floor bound. -/
theorem lintegral_continuityResidual_add_div_le
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    {w : ℝ → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2))
    (ν : Measure M) [SFinite ν] {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (L : ℝ) :
    (∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
      ENNReal.ofReal (max (-continuityResidual g m v
        (fun t y => (w t y + ε) / c) s x) 0) ∂ν) ≤
    ((∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
        ENNReal.ofReal |continuityResidual g m v w s x| ∂ν) +
      ENNReal.ofReal ε * ENNReal.ofReal L *
        ∫⁻ x, ENNReal.ofReal |weightedDivergence g m v x| ∂ν) / ENNReal.ofReal c := by
  have hr := measurable_continuityResidual_compactSupport g v hsupp hm hmpos hw
  have hrn : Measurable (fun p : ℝ × M =>
      ENNReal.ofReal |continuityResidual g m v w p.1 p.2|) := by
    simpa only [Real.norm_eq_abs] using hr.norm.ennreal_ofReal
  have hRs := hrn.lintegral_prod_right' (ν := ν)
  simp_rw [continuityResidual_add_div_const g m v hw]
  calc
    _ ≤ ∫⁻ s in Set.Ioc 0 L,
        ((∫⁻ x, ENNReal.ofReal |continuityResidual g m v w s x| ∂ν) +
          ENNReal.ofReal ε * ∫⁻ x, ENNReal.ofReal |weightedDivergence g m v x| ∂ν) /
            ENNReal.ofReal c := by
      apply lintegral_mono
      intro s
      exact lintegral_negativePart_add_div_le (hr.comp measurable_prodMk_left) hε hc
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
        (ne_of_gt (ENNReal.ofReal_pos.mpr hc))), lintegral_add_left hRs]
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ]
      simp only [Set.univ_inter, Real.volume_Ioc, sub_zero]
      ring
end DifferentialGeometry.Integral.Measure
noncomputable section
open Bundle
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace C(ℝ, M) := borel C(ℝ, M)
private local instance : BorelSpace C(ℝ, M) := ⟨rfl⟩

/-- Construct actual survivors directly from a smooth nonnegative profile and a positive floor. -/
theorem compactSupportSurvivorPlan_floor_bounds
    (g : SmoothRiemannianMetric I M)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hsupp : IsCompact (tsupport (v : (x : M) → TangentSpace I x)))
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))]
    {w : ℝ → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2))
    (hwn : ∀ s x, 0 ≤ w s x)
    (hw0 : Integrable (w 0) ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x))))
    {ε L η : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hbudget :
      let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
      ((∫⁻ s in Set.Ioc 0 L, ∫⁻ x,
          ENNReal.ofReal |continuityResidual g m v w s x| ∂ν) +
        ENNReal.ofReal ε * ENNReal.ofReal L *
          ∫⁻ x, ENNReal.ofReal |weightedDivergence g m v x| ∂ν) /
            ENNReal.ofReal ((∫ x, w 0 x ∂ν) + ε) ≤ ENNReal.ofReal η) :
    let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    let ρ := initiallyNormalizedFloorDensity ν w ε
    let plan := compactSupportSurvivorPlan g v hsupp m ρ L
    IsFiniteMeasure plan ∧ 1 - η ≤ plan.real Set.univ ∧ plan.real Set.univ ≤ 1 ∧
      ∀ s ∈ Set.Icc 0 L, Measure.map (fun c : C(ℝ, M) => c s) plan ≤
        ν.withDensity (fun x => ENNReal.ofReal (ρ s x)) := by
  let ν := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let ρ := initiallyNormalizedFloorDensity ν w ε
  have hρ := contMDiff_initiallyNormalizedFloorDensity ν hw ε
  have hρpos := initiallyNormalizedFloorDensity_pos (μ := ν) hwn hε
  let : IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (ρ 0 x))) :=
    isProbabilityMeasure_initiallyNormalizedFloorDensity hw0 (hwn 0) hε
  have hc : 0 < (∫ x, w 0 x ∂ν) + ε :=
    add_pos_of_nonneg_of_pos (integral_nonneg (hwn 0)) hε
  have hb := (lintegral_continuityResidual_add_div_le
    g v hsupp hm hmpos hw ν hε.le hc L).trans hbudget
  exact compactSupportSurvivorPlan_bounds g v hsupp hm hmpos hρ hρpos hL hη hb
end DifferentialGeometry.Integral.Measure

