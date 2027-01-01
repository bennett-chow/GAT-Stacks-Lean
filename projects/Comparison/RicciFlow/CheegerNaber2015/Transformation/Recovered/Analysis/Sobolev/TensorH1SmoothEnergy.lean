/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1WeakEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.WeakGradientIdentification

/-! Actual local smooth-gradient energy controlled by the canonical H1 derivative. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Wherever a canonical H1 representative is C1, its actual classical gradient
energy is integrable and bounded by the energy of the canonical derivative.
The proof identifies the weak and classical gradients almost everywhere. -/
theorem tensorH1_local_smooth_gradient_energy_le
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U)
    (hrep : (tensorH1ScalarLpNoncompact g u : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] f) :
    IntegrableOn (normGradSqFun g f) U (riemannianVolumeMeasure I M g) ∧
      (∫ x in U, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) ≤
        ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 := by
  obtain ⟨G, hG, hGn, hE⟩ := tensorH1_exists_weak_gradient_energy_noncompact g u
  have hident := hG.ae_eq_gradFun_on_open (Lp.memLp _) hGn hrep hU hf
  have hsq (x : M) : (Real.sqrt (g.inner x (G x) (G x))) ^ 2 =
      g.inner x (G x) (G x) := Real.sq_sqrt (metric_inner_self_nonneg g x (G x))
  have hGI : Integrable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    simpa only [hsq] using hGn.integrable_sq
  have ha : (fun x => g.inner x (G x) (G x))
      =ᵐ[(riemannianVolumeMeasure I M g).restrict U] normGradSqFun g f := by
    filter_upwards [hident] with x hx
    rw [hx, normGradSqFun_def]
  refine ⟨hGI.integrableOn.congr ha, ?_⟩
  rw [← integral_congr_ae ha, hE]
  exact setIntegral_le_integral hGI
    (Eventually.of_forall fun x => metric_inner_self_nonneg g x (G x))
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
