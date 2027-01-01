/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SmoothBallHarmonicReplacement
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.CompactLipschitzProduct

/-! Actual harmonic replacement of an intrinsic Lipschitz datum with its boundary class. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Harmonic replacement is constructed from an actual intrinsic Lipschitz
function, including a compact Lipschitz H1 extension equal to it near the closed
double ball. The solution retains its exact H1_0 boundary class and energy
orthogonality. No preconstructed H1 datum or boundary regularity is assumed. -/
theorem exists_smooth_ball_harmonic_replacement_of_lipschitz
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x z, edist (f x) (f z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x z) :
    ∃ (F : M → ℝ) (C : ℝ≥0) (u₀ u : TensorH1Compl g 0 0) (b : M → ℝ),
      HasCompactSupport F ∧
      (∀ x z, edist (F x) (F z) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x z) ∧
      F =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (2 * R))] f ∧
      (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F ∧
      u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b (riemannianBallOf g o R) ∧
      b =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g b x = 0) ∧
      (∀ v ∈ scalarH10 g (riemannianBallOf g o R),
        ‖tensorCovGradL2Compl g 0 0 (u + v)‖ ^ 2 =
          ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 + ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2) ∧
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤ ‖tensorCovGradL2Compl g 0 0 u₀‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace M := { toNonempty := ⟨o⟩ }
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  have hK : IsCompact (riemannianClosedBallOf g o (2 * R)) := hg.closedEBall_isCompact _ _
  obtain ⟨χ, hχ, hχc, hχone⟩ := Analysis.exists_bump_nhds (I := I) hK
  obtain ⟨C, hC, hFc⟩ := exists_intrinsic_lipschitz_compact_mul g hχ hχc hf
  obtain ⟨u₀, hu₀⟩ := exists_tensorH1_of_compact_lipschitz g hC hFc
  obtain ⟨u, b, htrace, hb, hrep, hlap, horth, hmin⟩ :=
    exists_smooth_ball_harmonic_replacement g hg hn o y hR hq hy hRic u₀
  refine ⟨fun x => χ x * f x, C, u₀, u, b, hFc, hC, ?_, hu₀,
    htrace, hb, hrep, hlap, horth, hmin⟩
  filter_upwards [hχone] with x hx
  change χ x = 1 at hx
  rw [hx, one_mul]
end DifferentialGeometry
