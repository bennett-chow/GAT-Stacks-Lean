/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.CompleteWeightedGreen
import RicciFlow.Analysis.Entropy.PerelmanAbsoluteControl
import RicciFlow.Analysis.Integration.Integral.CutoffIntegrability
import RicciFlow.Geometry.Metric.Distance.CompleteBallCutoffs
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Complete weighted Perelman decomposition -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact complete-manifold weighted Perelman decomposition, using genuine
integrability of the actual density, Fisher, scalar, entropy and Laplacian terms.
The bounded smooth weight may be signed. -/
theorem complete_integral_slicePerelmanV_mul
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (o : M)
    {u h : M → ℝ} {H G : ℝ} (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {τ : ℝ} (hτ : 0 < τ)
    (hhH : ∀ x, |h x| ≤ H)
    (hhG : ∀ x, g.inner x (gradientFun g h x) (gradientFun g h x) ≤ G ^ 2)
    (hui : Integrable u (riemannianVolumeMeasure I M g))
    (hFi : Integrable (fun x => perelmanPotential (Module.finrank ℝ E) τ u x * u x)
      (riemannianVolumeMeasure I M g))
    (hEi : Integrable (fun x => g.inner x (gradientFun g u x) (gradientFun g u x) / u x)
      (riemannianVolumeMeasure I M g))
    (hRi : Integrable (fun x => metricScalarAt g x * u x)
      (riemannianVolumeMeasure I M g))
    (hΔ : Integrable (laplacian (LeviCivita g) g u) (riemannianVolumeMeasure I M g))
    (hgrad : Integrable (fun x =>
      Real.sqrt (g.inner x (gradientFun g u x) (gradientFun g u x)))
      (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => slicePerelmanV g u τ x * h x) μ ∧
    (∫ x, slicePerelmanV g u τ x * h x ∂μ) =
      τ * (∫ x, (g.inner x (gradientFun g u x) (gradientFun g u x) / u x +
        metricScalarAt g x * u x) * h x ∂μ) +
      (∫ x, perelmanPotential (Module.finrank ℝ E) τ u x * u x * h x ∂μ) -
      (Module.finrank ℝ E : ℝ) * (∫ x, u x * h x ∂μ) +
      2 * τ * (∫ x, g.inner x (gradientFun g h x) (gradientFun g u x) ∂μ) := by
  let μ := riemannianVolumeMeasure I M g
  have hw {v : M → ℝ} (hi : Integrable v μ) :
      Integrable (fun x => v x * h x) μ :=
    hi.mul_bdd hh.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hhH x)
  have hE : Integrable (fun x =>
      (g.inner x (gradientFun g u x) (gradientFun g u x) / u x +
        metricScalarAt g x * u x) * h x) μ := hw (hEi.add hRi)
  have hF := hw hFi
  have hM := hw hui
  have hgreen := Integration.ByParts.complete_weighted_green g hc o
    hH hG hu hh hhH hhG hΔ hgrad
  let W := fun x => τ * ((g.inner x (gradientFun g u x) (gradientFun g u x) / u x +
      metricScalarAt g x * u x) * h x) +
    perelmanPotential (Module.finrank ℝ E) τ u x * u x * h x -
    (Module.finrank ℝ E : ℝ) * (u x * h x) -
    (2 * τ) * (h x * laplacian (LeviCivita g) g u x)
  have hW : Integrable W μ :=
    (((hE.const_mul τ).add hF).sub (hM.const_mul _)).sub (hgreen.1.const_mul _)
  have he : (fun x => slicePerelmanV g u τ x * h x) = W := by
    funext x
    rw [slicePerelmanV_eq_fisher_sub_laplacian g hu hp hτ x]
    dsimp only [W]
    ring
  refine ⟨he ▸ hW, ?_⟩
  rw [he]
  change (∫ x, W x ∂μ) = _
  dsimp only [W]
  erw [integral_sub (((hE.const_mul τ).add hF).sub (hM.const_mul _))
      (hgreen.1.const_mul _),
    integral_sub ((hE.const_mul τ).add hF) (hM.const_mul _),
    integral_add (hE.const_mul τ) hF]
  simp only [integral_const_mul]
  rw [hgreen.2.2]
  ring

end RicciFlow.Analysis.Entropy
