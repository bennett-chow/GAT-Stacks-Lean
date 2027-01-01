/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.CompletePerelmanWeighted
import RicciFlow.Analysis.Entropy.EntropySource
import RicciFlow.Analysis.Entropy.PerelmanAbsoluteControl
import RicciFlow.Analysis.Integration.Integral.CutoffIntegrability
import RicciFlow.Geometry.Metric.Distance.CompleteBallCutoffs
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Complete source form of the Perelman identity -/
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

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [NeZero (Module.finrank ℝ E)] in
/-- Multiplication by the actual density cancels the potential-gradient
quotient with its exact negative sign. -/
theorem density_mul_potential_gradient_pairing
    (g : SmoothRiemannianMetric I M) {u h : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x)
    {τ : ℝ} (hτ : 0 < τ) (x : M) :
    u x * g.inner x (gradientFun g (perelmanPotential (Module.finrank ℝ E) τ u) x)
      (gradientFun g h x) = -g.inner x (gradientFun g h x) (gradientFun g u x) := by
  rw [potential_grad g (Module.finrank ℝ E) hu hp hτ x]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [g.symm x (gradientFun g u x) (gradientFun g h x)]
  field_simp [(hp x).ne']

/-- Complete Perelman algebra in actual source form. The mixed term uses
precisely the original potential gradient and its density factor. -/
theorem complete_perelman_source_identity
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
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    Integrable (fun x => slicePerelmanV g u τ x * h x) μ ∧
    Integrable (fun x => u x * g.inner x (gradientFun g f x) (gradientFun g h x)) μ ∧
    (∫ x, slicePerelmanV g u τ x * h x ∂μ) =
      τ * (∫ x, sliceEntropySource g u τ x * h x ∂μ) +
      (∫ x, f x * u x * h x ∂μ) -
      (Module.finrank ℝ E : ℝ) / 2 * (∫ x, u x * h x ∂μ) -
      2 * τ * (∫ x, u x * g.inner x (gradientFun g f x) (gradientFun g h x) ∂μ) := by
  let μ := riemannianVolumeMeasure I M g
  have hmain := complete_integral_slicePerelmanV_mul g hc o hH hG hu hp hh hτ hhH hhG
    hui hFi hEi hRi hΔ hgrad
  have hw {v : M → ℝ} (hi : Integrable v μ) : Integrable (fun x => v x * h x) μ :=
    hi.mul_bdd hh.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hhH x)
  have hE : Integrable (fun x =>
      (g.inner x (gradientFun g u x) (gradientFun g u x) / u x + metricScalarAt g x * u x) * h x)
      μ := hw (hEi.add hRi)
  have hM := hw hui
  have hS : (∫ x, sliceEntropySource g u τ x * h x ∂μ) =
      (∫ x, (g.inner x (gradientFun g u x) (gradientFun g u x) / u x +
        metricScalarAt g x * u x) * h x ∂μ) -
      (Module.finrank ℝ E : ℝ) / (2 * τ) * ∫ x, u x * h x ∂μ := by
    unfold sliceEntropySource
    simp_rw [sub_mul, mul_assoc ((Module.finrank ℝ E : ℝ) / (2 * τ))]
    rw [integral_sub hE (hM.const_mul _), integral_const_mul]
  have hgreen := Integration.ByParts.complete_weighted_green g hc o hH hG hu hh hhH hhG hΔ hgrad
  have he : (fun x => u x * g.inner x
      (gradientFun g (perelmanPotential (Module.finrank ℝ E) τ u) x) (gradientFun g h x)) =
      (fun x => -g.inner x (gradientFun g h x) (gradientFun g u x)) :=
    funext (density_mul_potential_gradient_pairing g hu hp hτ)
  have hJ : Integrable (fun x => u x * g.inner x
      (gradientFun g (perelmanPotential (Module.finrank ℝ E) τ u) x) (gradientFun g h x)) μ :=
    he ▸ hgreen.2.1.neg
  refine ⟨hmain.1, hJ, ?_⟩
  have hJint := congrArg (fun w : M → ℝ => ∫ x, w x ∂μ) he
  simp only [integral_neg] at hJint
  rw [hS, hJint, hmain.2]
  field_simp [hτ.ne']
  ring

end RicciFlow.Analysis.Entropy
