/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CurvatureAtScalarScale
import RicciFlow.VolumeDichotomy.ZeroAVRCylinderExclusion
import RicciFlow.VolumeDichotomy.CalibratedEndpoint
import RicciFlow.VolumeDichotomy.SignedMovingThreePlane

/-! # Scalar-scale, horizontal curvature and volume estimates using direct cylinder exclusion -/

noncomputable section
open MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Proposition 2.1 with the direct cylinder exclusion. -/
theorem curvature_at_scalar_scale_of_shrinker_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε) :
    ∃ m f₀ σ c C : ℝ, ∃ Cj : ℕ → ℝ,
      0 < m ∧ 0 < f₀ ∧ 0 < σ ∧ 0 < c ∧ 0 < C ∧ (∀ j, 0 < Cj j) ∧
      (∀ x, m ≤ metricScalarAt g x) ∧ ∀ (t : ℝ) (x : M), t < 1 →
      f₀ ≤ f (canonicalReferencePoint hn t x) →
      metricScalarAt g (canonicalReferencePoint hn t x) ≤ σ * f (canonicalReferencePoint hn t x) →
      let S := scalarCanonicalScalar hn t x
      ENNReal.ofReal (c / Real.sqrt S) ≤ parabolicCurvatureRadius hn t x ∧
        AdmissibleCurvatureCylinderAt hn t x (c / Real.sqrt S) ∧
        (∀ j : ℕ, scalarScaleRmDerivativeNorm hn j t x ≤ Cj j * S^((1 : ℝ) + (j : ℝ)/2)) ∧
        |deriv (fun s => scalarCanonicalScalar hn s x) t| ≤ C * S^2 := by
  exact curvature_at_scalar_scale_of_zero_avr hn hdim hzero κ hcompare hreg
    (zeroAVRCylinderExclusion_of_shrinker hn hdim)

/-- The signed-weight endpoint with finite AVR and cylinder exclusion supplied. -/
theorem volumeDichotomy_of_dirichlet_and_signed_weight
    (h : FourDimensionalShrinker g f)
    (hball : LiWangBallMomentStatement g f) (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hweight : (∀ o, BallVolumeRatioLimit g o 0) → SignedWeightStatement g f) :
    VolumeDichotomyConclusion g := by
  obtain ⟨L, _, _, hall⟩ := exists_modifiedVolume_limit_and_ballVolumeRatioLimit h
  let o := hball.choose
  exact volumeDichotomy_of_dirichlet_comparison_and_signed_weight h ⟨o, L, hall o⟩ hball κ e
    hfinite hreg (zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension) hweight

end RicciFlow.VolumeDichotomy

open Bundle Manifold Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exterior moving-plane estimates with the direct cylinder exclusion. -/
theorem moving_three_plane_estimates_of_shrinker_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ,E) x)) (μ : Fin 3 → ℝ)
        (G : PotentialSynchronousFrameAt g f x (fun i => b i.succ)),
        b 0 = potentialUnitNormal g f x ∧
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => b i.succ) = Matrix.diagonal μ ∧
        |metricScalarAt g x / 2 - ∑ i, μ i| ≤ C*signedBandError (f x) ∧
        (∀ V : TangentSpace 𝓘(ℝ,E) x, g.inner x V V = 1 →
          |covDiv0SField g (signedPlaneTensor g G.normal) x ![V]| ≤ C*signedBandError (f x)) ∧
        ∀ t : Fin 3, let (i,j) := horizontalHodgePair t
          |-(inducedTensorDriftLaplacian g f (potentialUnitNormal g f) (metricRm04 g)
            (signedDifferentiationFrame g hdim x)
            ![G.horizontal i,G.horizontal j,G.horizontal j,G.horizontal i] x) -
            (2*(μ t^2 + μ i*μ j) - μ t)| ≤ C*signedBandError (f x) := by
  exact original_moving_three_plane_estimates_of_zero_avr hn hdim hzero κ hcompare hreg
    (zeroAVRCylinderExclusion_of_shrinker hn hdim) hPDE

end RicciFlow.VolumeDichotomy
