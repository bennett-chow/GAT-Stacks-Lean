/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BallHarmonicReplacement
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.H10HarmonicRegularity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Scalar

/-! Smooth harmonic replacement with its exact energy minimizing property. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual H1 datum has a smooth interior harmonic replacement in the same
H1_0 boundary class. The energy splits exactly against every H1_0 perturbation,
so this supplies both a genuine PDE solution and its variational minimum. -/
theorem exists_smooth_ball_harmonic_replacement
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (u₀ : TensorH1Compl g 0 0) :
    ∃ (u : TensorH1Compl g 0 0) (f : M → ℝ),
      u - u₀ ∈ scalarH10 g (riemannianBallOf g o R) ∧
      ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g o R) ∧
      f =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      (∀ x ∈ riemannianBallOf g o R,
        laplacian (Geometry.Connection.LeviCivita g) g f x = 0) ∧
      (∀ v ∈ scalarH10 g (riemannianBallOf g o R),
        ‖tensorCovGradL2Compl g 0 0 (u + v)‖ ^ 2 =
          ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 + ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2) ∧
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤ ‖tensorCovGradL2Compl g 0 0 u₀‖ ^ 2 := by
  obtain ⟨u, hu, _⟩ := exists_unique_ball_harmonic_replacement
    g hg hn o y hR hq hy hRic u₀
  have hU : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  obtain ⟨f, hf, hfu, hflap⟩ := scalarH10_orthogonal_exists_smooth_harmonic g hU u hu.2
  have henergy (v : TensorH1Compl g 0 0)
      (hv : v ∈ scalarH10 g (riemannianBallOf g o R)) :
      ‖tensorCovGradL2Compl g 0 0 (u + v)‖ ^ 2 =
        ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 + ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2 := by
    rw [map_add, norm_add_sq_real, hu.2 v hv, mul_zero, add_zero]
  refine ⟨u, f, hu.1, hf, hfu, hflap, henergy, ?_⟩
  have hv : u₀ - u ∈ scalarH10 g (riemannianBallOf g o R) := by
    rw [← neg_sub]
    exact (scalarH10 g (riemannianBallOf g o R)).neg_mem hu.1
  have he := henergy (u₀ - u) hv
  rw [add_sub_cancel] at he
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)
end DifferentialGeometry
