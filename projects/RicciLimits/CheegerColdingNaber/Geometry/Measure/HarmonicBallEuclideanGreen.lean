/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Analysis.Integration.LocalHarmonicEuclideanGreen

/-! Exact normalized harmonic tests for smooth functions of all coordinates. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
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


/-- Compact interior tests of a local harmonic function satisfy the exact
nonlinear Green identity for the canonical normalized ball probability. -/
theorem integral_ballProbability_euclidean_weight_gradFun_eq_of_harmonic
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {k : ℕ} {u φ : M → ℝ}
    {q : M → EuclideanSpace ℝ (Fin k)}
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o R))
    (hq : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ q (riemannianBallOf g o R))
    (hharm : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g u x = 0)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ riemannianBallOf g o R)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (∫ x : riemannianClosedBallOf g o R,
      ψ (q x) * g.inner x (gradFun g u x) (gradFun g φ x)
      ∂(riemannianBallProbability g hg o R hR : Measure _)) =
      -∫ x : riemannianClosedBallOf g o R,
        φ x * ∑ β, fderiv ℝ ψ (q x) (EuclideanSpace.single β 1) *
        g.inner x (gradFun g u x) (gradFun g (fun y => q y β) x)
        ∂(riemannianBallProbability g hg o R hR : Measure _) := by
  have hU : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hleft : (∫ x in riemannianBallOf g o R,
      ψ (q x) * g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, ψ (q x) * g.inner x (gradFun g u x) (gradFun g φ x)
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz := gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφU h)))
    rw [hz, map_zero, mul_zero]
  have hright : (∫ x in riemannianBallOf g o R,
      φ x * ∑ β, fderiv ℝ ψ (q x) (EuclideanSpace.single β 1) *
        g.inner x (gradFun g u x) (gradFun g (fun y => q y β) x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, φ x * ∑ β, fderiv ℝ ψ (q x) (EuclideanSpace.single β 1) *
        g.inner x (gradFun g u x) (gradFun g (fun y => q y β) x)
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), zero_mul]
  rw [integral_riemannianBallProbability g hg o R hR
      (fun x => ψ (q x) * g.inner x (gradFun g u x) (gradFun g φ x)),
    integral_riemannianBallProbability g hg o R hR
      (fun x => φ x * ∑ β, fderiv ℝ ψ (q x) (EuclideanSpace.single β 1) *
        g.inner x (gradFun g u x) (gradFun g (fun y => q y β) x))]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  rw [hleft, hright, integral_euclidean_weight_gradFun_eq_of_harmonic
    g hU hu hq hharm hφ hφc hφU hψ, mul_neg]
end DifferentialGeometry
