/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.ChoiceIndependence
import RicciFlow.Geometry.Integration.RiemannianPullback
import RicciFlow.Geometry.Metric.Sphere.VolumeBalance

/-!
# Round fixed points of intrinsic normalization

Actual round isometries transport the round sphere's zero vector moment.
Normalization therefore fixes an actual round metric for any valid supplied
representative. Its candidate is round, so reapplication fixes that candidate.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere
open DifferentialGeometry.Integral.Measure

namespace SphericalNormalization

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ(" g ")" => riemannianVolumeMeasure 𝓘(ℝ, E) M g

/-- An actual isometry to the round sphere transports its zero vector moment. -/
theorem moment_eq_zero_of_roundPullback (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = g) :
    WeightedSphereMoments.moment μ(g) (weight (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯))
      (SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph ψ).val) = 0 := by
  have hf : (fun x => weight (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) x •
      SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph ψ).val x) =
      fun x => inclusion (ψ x) := by
    funext x
    change Real.exp (-(0 : ℝ)) •
      SmoothMapTopology.toEuclidean (sphereCoordinates ψ.toContMDiffMap).val x = inclusion (ψ x)
    rw [toEuclidean_sphereCoordinates]
    simp [RoundThreeSphere.inclusion]
  unfold WeightedSphereMoments.moment
  rw [hf, ← hψ, integral_comp_pullbackMetricCross]
  exact integral_inclusion_eq_zero

/-- A supplied actual round isometry with zero exponent has selected parameter zero. -/
theorem selectedParameter_zero_of_roundPullback (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = g) :
    selectedParameter g 0 (coordinatesOfDiffeomorph ψ) = 0 := by
  simp only [selectedParameter, moment_eq_zero_of_roundPullback g ψ hψ,
    HyperbolicMinimization.minimizer, smul_zero]

/-- A supplied actual round isometry with zero exponent selects the zero smooth exponent. -/
theorem selectedExponent_zero_of_roundPullback (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = g) :
    selectedExponent g 0 (coordinatesOfDiffeomorph ψ) = 0 :=
  selectedExponent_of_moment_eq_zero g 0 (coordinatesOfDiffeomorph ψ)
    (moment_eq_zero_of_roundPullback g ψ hψ)

/-- Round fixation of the actual exponent holds for any valid conformal representative. -/
theorem selectedExponent_eq_zero_of_roundPullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = g)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ = conformalMetric g η) :
    selectedExponent g η (coordinatesOfDiffeomorph χ) = 0 := by
  rw [selectedExponent_eq_of_roundRepresentatives g η 0 χ ψ hχ
    (by simpa only [conformalMetric_zero] using hψ)]
  exact selectedExponent_zero_of_roundPullback g ψ hψ

/-- Normalization fixes an actual round metric for any valid conformal representative. -/
theorem candidateMetric_eq_of_roundPullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = g)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ = conformalMetric g η) :
    candidateMetric g η (coordinatesOfDiffeomorph χ) = g := by
  rw [candidateMetric, selectedExponent_eq_zero_of_roundPullback g ψ hψ η χ hχ,
    conformalMetric_zero]

/-- Curvature one and one actual conformal representative suffice for zero selected exponent. -/
theorem selectedExponent_eq_zero_of_curvature_one
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hK : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = 1) :
    selectedExponent g η (coordinatesOfDiffeomorph ψ) = 0 := by
  have hz : (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) ∈ roundExponents g := by
    change ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature (conformalMetric g 0) x v w = 1
    simpa only [conformalMetric_zero] using hK
  obtain ⟨χ, hχ⟩ := (mem_roundExponents_iff_exists_roundPullback g η ψ hψ 0).mp hz
  rw [conformalMetric_zero] at hχ
  exact selectedExponent_eq_zero_of_roundPullback g χ hχ η ψ hψ

/-- An actual curvature-one metric with a supplied representative is fixed by normalization. -/
theorem candidateMetric_eq_of_curvature_one
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hK : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = 1) :
    candidateMetric g η (coordinatesOfDiffeomorph ψ) = g := by
  rw [candidateMetric, selectedExponent_eq_zero_of_curvature_one g η ψ hψ hK,
    conformalMetric_zero]

/-- Reapplication to the candidate selects zero for any valid new representative. -/
theorem selectedExponent_candidateMetric_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (candidateMetric g η (coordinatesOfDiffeomorph ψ)) θ) :
    selectedExponent (candidateMetric g η (coordinatesOfDiffeomorph ψ)) θ
      (coordinatesOfDiffeomorph χ) = 0 :=
  selectedExponent_eq_zero_of_roundPullback _
    (ψ.trans (SphereLorentz.diffeomorph (selectedParameter g η (coordinatesOfDiffeomorph ψ))))
    (candidateMetric_eq_lorentz_pullback g η ψ hψ).symm θ χ hχ

/-- Reapplication returns the same actual candidate metric for any valid new representative. -/
theorem candidateMetric_candidateMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (candidateMetric g η (coordinatesOfDiffeomorph ψ)) θ) :
    candidateMetric (candidateMetric g η (coordinatesOfDiffeomorph ψ)) θ
      (coordinatesOfDiffeomorph χ) = candidateMetric g η (coordinatesOfDiffeomorph ψ) := by
  rw [candidateMetric, selectedExponent_candidateMetric_eq_zero g η ψ hψ θ χ hχ,
    conformalMetric_zero]

end SphericalNormalization
