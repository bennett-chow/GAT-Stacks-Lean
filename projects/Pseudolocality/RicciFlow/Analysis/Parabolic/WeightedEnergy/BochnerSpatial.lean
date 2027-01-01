/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.BochnerCutoffFlux
import RicciFlow.Analysis.Integration.ByParts.SignedCompactLipschitzGreen
import RicciFlow.Analysis.Sobolev.CompactWeightedEnergy
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-! # Compact spatial Bochner energy with locally Lipschitz cutoffs -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Spatial integration by parts absorbs the actual Bochner cutoff flux.
All three integrals are genuinely integrable. The cutoff may be signed and
only locally Lipschitz; no ambient compactness or completeness is needed. -/
theorem compact_bochner_spatial_le
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hwc : HasCompactSupport w) :
    let μ := riemannianVolumeMeasure I M g
    let F := normGradSqFun g u
    let H2 := fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) u u.contMDiff x)
    Integrable (fun x => w x ^ 2 * laplacian (LeviCivita g) g F x) μ ∧
    Integrable (fun x => w x ^ 2 * H2 x) μ ∧
    Integrable (fun x => F x * g.inner x (gradientFun g w x) (gradientFun g w x)) μ ∧
    (∫ x, w x ^ 2 * laplacian (LeviCivita g) g F x ∂μ) ≤
      (∫ x, w x ^ 2 * H2 x ∂μ) +
      4 * ∫ x, F x * g.inner x (gradientFun g w x) (gradientFun g w x) ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  let F := normGradSqFun g u
  let H2 := fun x => normSq0S g x 2
    (hessianSec (metricCov g) (metricCov_smooth g) u u.contMDiff x)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hF := normGradSqFun_contMDiff g u.contMDiff
  have hw2 (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun x => w x ^ 2) ∘ (extChartAt I α).symm) := by
    rw [locallyLipschitzOn_iff_restrict]
    exact (show ContDiff ℝ 1 (fun z : ℝ => z ^ 2) from contDiff_id.pow 2)
      |>.locallyLipschitz.comp (hw α).restrict
  have hw2c : HasCompactSupport (fun x => w x ^ 2) :=
    hwc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  have hg := Integration.ByParts.green_identity_of_compact_locallyLipschitz g hw2 hw2c hF
  have hH : Continuous H2 := normSq0S_cont g
    (hessianSec (metricCov g) (metricCov_smooth g) u u.contMDiff)
  have hiH : Integrable (fun x => w x ^ 2 * H2 x) μ :=
    ((hc.pow 2).mul hH).integrable_of_hasCompactSupport hw2c.mul_right
  have hiG := Sobolev.integrable_weighted_gradient_energy_of_chart_locallyLipschitz
    g hw hwc hF.continuous
  refine ⟨hg.2.1, hiH, hiG, ?_⟩
  have hflux : ∀ᵐ x ∂μ,
      -g.inner x (gradientFun g (fun y => w y ^ 2) x) (gradientFun g F x) ≤
      w x ^ 2 * H2 x + 4 * (F x * g.inner x (gradientFun g w x) (gradientFun g w x)) := by
    filter_upwards [Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hw]
      with x hx
    have ha := RicciFlow.Geometry.Operator.abs_bochner_cutoff_flux_le g u x
      (gradientFun g w x) (w x)
    rw [gradientFun_pow g 1 hx]
    simp only [pow_one, map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x (gradientFun g w x) (gradientFun g F x), inner_gradientFun]
    have hb := (neg_le_abs (2 * w x * mvfderiv I F x (gradientFun g w x))).trans ha
    change -(2 * w x * mvfderiv I F x (gradientFun g w x)) ≤ _ at hb
    dsimp only [F, H2] at hb ⊢
    convert hb using 1
    ring
  have hi := integral_mono_ae hg.1.neg (hiH.add (hiG.const_mul 4)) hflux
  simp only [Pi.neg_apply, Pi.add_apply] at hi
  rw [integral_neg, hg.2.2, neg_neg, integral_add hiH (hiG.const_mul 4),
    integral_const_mul] at hi
  exact hi

end RicciFlow.Analysis.Parabolic
