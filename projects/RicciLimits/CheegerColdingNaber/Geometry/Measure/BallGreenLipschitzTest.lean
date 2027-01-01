/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Analysis.Integration.LocalLipschitzGreen

/-! Exact normalized Green identity for compact intrinsic Lipschitz tests. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The local compact Lipschitz-test Green identity holds exactly for the canonical
normalized open-ball probability, with smoothness only on the actual ball. -/
theorem integral_ballProbability_inner_gradFun_eq_neg_lipschitz_test_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {u φ : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R))
    {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ riemannianBallOf g o R) :
    (∫ x : riemannianClosedBallOf g o R,
      g.inner x (gradFun g u x) (gradFun g φ x)
      ∂(riemannianBallProbability g hg o R hR : Measure _)) =
      -∫ x : riemannianClosedBallOf g o R,
        φ x * laplacian (LeviCivita g) g u x
        ∂(riemannianBallProbability g hg o R hR : Measure _) := by
  have hU : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hleft : (∫ x in riemannianBallOf g o R,
      g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, g.inner x (gradFun g u x) (gradFun g φ x)
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz := gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφU h)))
    rw [hz, map_zero]
  have hright : (∫ x in riemannianBallOf g o R,
      φ x * laplacian (LeviCivita g) g u x
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, φ x * laplacian (LeviCivita g) g u x
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), zero_mul]
  rw [integral_riemannianBallProbability g hg o R hR
      (fun x => g.inner x (gradFun g u x) (gradFun g φ x)),
    integral_riemannianBallProbability g hg o R hR
      (fun x => φ x * laplacian (LeviCivita g) g u x)]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  rw [hleft, hright, (integrable_inner_gradFun_and_local_lipschitz_green
    g hU hu hφ hφc hφU).2, mul_neg]
end DifferentialGeometry
