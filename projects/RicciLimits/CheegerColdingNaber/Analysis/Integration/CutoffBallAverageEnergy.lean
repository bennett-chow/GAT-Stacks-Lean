/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbabilitySetIntegral
import CheegerColdingNaber.Analysis.Integration.CutoffL2CollarEnergy

/-! Normalized interior cutoff energy for the actual ball probability. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Normalizing actual volume identifies the cutoff cost with scalar squared
mass for the canonical closed-ball probability. -/
theorem average_normGradSq_cutoff_mul_le_collar_l2
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {u χ : M → ℝ} {K : Set M}
    (hK : IsOpen K)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (huc : HasCompactSupport u)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχ01 : ∀ x ∈ riemannianBallOf g o R, χ x ∈ Icc 0 1)
    (hχK : EqOn χ (fun _ => 1) K)
    {C ε : ℝ} (hε : 0 < ε)
    (hχC : ∀ x ∈ riemannianBallOf g o R, normGradSqFun g χ x ≤ C) :
    (∫ x in riemannianBallOf g o R, normGradSqFun g (fun y => χ y * u y) x
      ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) ≤
      (1 + ε) * ((∫ x in riemannianBallOf g o R, normGradSqFun g u x
        ∂riemannianVolumeMeasure I M g) /
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R)) +
      (1 + ε⁻¹) * C * ∫ x : riemannianClosedBallOf g o R in Subtype.val ⁻¹' Kᶜ,
        (u x) ^ 2 ∂(riemannianBallProbability g hg o R hR : Measure _) := by
  have hU : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hb := integral_normGradSq_cutoff_mul_le_collar_l2 g hU hK hu huc hχ hχc
    hχ01 hχK hε hχC
  have hv : 0 ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g o R) :=
    measureReal_nonneg
  have hh := div_le_div_of_nonneg_right hb hv
  rw [setIntegral_riemannianBallProbability g hg o R hR (fun x => (u x) ^ 2)
    hK.measurableSet.compl]
  simpa only [Set.sdiff_eq, add_div, mul_div_assoc] using hh
end DifferentialGeometry
