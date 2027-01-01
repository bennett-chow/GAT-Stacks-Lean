/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.ScalarH10WeakMaximum
import CheegerColdingNaber.Analysis.Elliptic.BallH10Coercivity

/-! Weak comparison on locally Ricci-controlled metric balls. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Tensor0SBundle
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A weak subharmonic H1 function with an actual compact Lipschitz datum
nonpositive outside a Ricci-controlled ball is nonpositive a.e. The boundary
condition is the canonical compact-test H1_0 class, without a sphere trace. -/
theorem ball_lipschitz_datum_ae_nonpos_of_compact_tests
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x z, edist (f x) (f z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x z)
    (hc : HasCompactSupport f)
    (ho : ∀ x ∉ riemannianBallOf g o R, f x ≤ 0)
    (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (u : scalarH10 g (riemannianBallOf g o R))
    (hweak : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ riemannianBallOf g o R →
      (∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) →
      ⟪tensorCovGradL2Compl g 0 0 (v + u),
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ ≤ 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, tensorH1ScalarLpNoncompact g (v + u) x ≤ 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  obtain ⟨C, hC, hcoercive⟩ := exists_ball_scalarH10_coercivity g hg hn o y hR hq hy hRic
  exact scalarH10_lipschitz_datum_ae_nonpos_of_compact_tests g
    (riemannianBallOf g o R) hC.le hcoercive hf hc ho v hv u hweak
end DifferentialGeometry
