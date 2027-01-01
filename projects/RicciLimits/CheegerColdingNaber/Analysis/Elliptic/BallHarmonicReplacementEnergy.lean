/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.SmoothBallHarmonicReplacement
import CheegerColdingNaber.Analysis.Sobolev.TensorH1SmoothEnergy

/-! Actual integral energy control for smooth harmonic replacement. -/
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

/-- Harmonic replacement produces an actual smooth harmonic function with
finite geometric gradient energy controlled by the original H1 datum. The
H1_0 boundary class and the canonical scalar representative are retained. -/
theorem exists_smooth_ball_harmonic_replacement_energy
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
      IntegrableOn (normGradSqFun g f) (riemannianBallOf g o R)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x in riemannianBallOf g o R, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g) ≤ ‖tensorCovGradL2Compl g 0 0 u₀‖ ^ 2 := by
  obtain ⟨u, f, hu, hf, hrep, hflap, _, hmin⟩ := exists_smooth_ball_harmonic_replacement
    g hg hn o y hR hq hy hRic u₀
  have hU : IsOpen (riemannianBallOf g o R) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have he := tensorH1_local_smooth_gradient_energy_le g u hU (hf.of_le (by simp)) hrep.symm
  exact ⟨u, f, hu, hf, hrep, hflap, he.1, he.2.trans hmin⟩
end DifferentialGeometry
