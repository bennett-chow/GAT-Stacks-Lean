/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Set integrals for actual normalized Riemannian ball volume. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Restricting the canonical ball probability to the preimage of a measurable
set gives the normalized volume integral on its intersection with the open ball. -/
theorem setIntegral_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (r : ℝ) (hr : 0 < r) (f : M → ℝ)
    {A : Set M} (hA : MeasurableSet A) :
    (∫ x : riemannianClosedBallOf g o r in Subtype.val ⁻¹' A, f (x : M)
      ∂(riemannianBallProbability g hg o r hr : Measure _)) =
      (∫ x in riemannianBallOf g o r ∩ A, f x ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) := by
  rw [← integral_indicator (hA.preimage measurable_subtype_coe)]
  have hind : (Subtype.val ⁻¹' A).indicator (fun x : riemannianClosedBallOf g o r => f (x : M)) =
      fun x : riemannianClosedBallOf g o r => A.indicator f (x : M) := by
    funext x
    exact indicator_comp_right Subtype.val
  rw [hind, integral_riemannianBallProbability g hg o r hr]
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_indicator hA,
    Measure.restrict_restrict hA, inter_comm A]
  simp only [smul_eq_mul, ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
end DifferentialGeometry
