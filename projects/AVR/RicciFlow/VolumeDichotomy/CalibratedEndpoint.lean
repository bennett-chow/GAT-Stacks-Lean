/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ChowLuYangAVR
import RicciFlow.VolumeDichotomy.CalibrationIntegrability
import RicciFlow.VolumeDichotomy.ScalarLowerBound
import RicciFlow.VolumeDichotomy.DirichletComparison

/-! # The volume endpoint with the remaining signed weight estimate explicit -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The single weight and signed estimate to be produced by Sections 3 and 4. -/
def SignedWeightStatement (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∃ F : M → ℝ, RiemannianLocallyLipschitz g F ∧
    ∃ p η c C T₀ : ℝ, WeightBounds (metricScalarAt g) F p c C ∧
      0 < η ∧ η < 1 ∧ 4 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        transposePairing (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g)
          (f : M → ℝ) (metricScalarAt g) F T ≤ C * T ^ (1 - η)

/-- Integrability and passage from finite-domain kernel comparisons are both
derived; the geometric weight construction remains a separate hypothesis. -/
theorem volumeDichotomy_of_dirichlet_comparison_and_signed_weight
    (h : FourDimensionalShrinker g f) (havr : ∃ (o : M) (L : ℝ), BallVolumeRatioLimit g o L)
    (hball : LiWangBallMomentStatement g f) (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement h.normalized)
    (hweight : (∀ o, BallVolumeRatioLimit g o 0) → SignedWeightStatement g f) :
    VolumeDichotomyConclusion g := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have hcompare := positiveSourceComparison_of_dirichletDensityExhaustion h.normalized
    (fun x t => κ x t) e hfinite
  apply volumeDichotomy_of_calibration_and_positive_heat_comparison h havr hball κ
    hcompare hreg hexclude
  intro hz
  obtain ⟨o, -, -⟩ := havr
  obtain ⟨m, hm, hl⟩ := scalar_lower_bound_of_zero_avr_at_center h.normalized h.dimension
    (hz o) κ hcompare hreg hexclude
  obtain ⟨F, hLip, p, η, c, C, T₀, hw, hη, hη1, h₀, hpair⟩ := hweight hz
  exact calibration_of_pairing_bound h.normalized
    (liWangMoment_of_ballMoment g f h.normalized h.dimension hball) hm hl hLip hw hη hη1 h₀ hpair

/-- Chow–Lu–Yang supplies the finite volume ratio in the calibrated endpoint. -/
theorem volumeDichotomy_of_dirichlet_comparison_and_signed_weight_of_shrinker
    (h : FourDimensionalShrinker g f)
    (hball : LiWangBallMomentStatement g f) (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement h.normalized)
    (hweight : (∀ o, BallVolumeRatioLimit g o 0) → SignedWeightStatement g f) :
    VolumeDichotomyConclusion g :=
  volumeDichotomy_of_dirichlet_comparison_and_signed_weight h
    (exists_ballVolumeRatioLimit_of_fourDimensionalShrinker h) hball κ e hfinite hreg
    hexclude hweight

end RicciFlow.VolumeDichotomy
