/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.ChoiceIndependence
import RicciFlow.Geometry.Integration.RiemannianPullback

/-!
# Naturality of intrinsic spherical normalization

Actual diffeomorphism pullback transports the geometric integral, its admissible
class, and the actual moment coefficients. Parameters agree for the prescribed
transported representative. Arbitrary other valid representatives yield the same
exponent and metric, without a false assertion about their coordinate parameters.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere
open DifferentialGeometry.Integral.Measure

namespace SphericalNormalization

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The displayed exponent commutes with precomposition by the actual diffeomorphism. -/
theorem exponent_pullback (c : Ambient) (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    exponent c (η.comp Φ.toContMDiffMap) (coordinatesOfDiffeomorph (Φ.trans ψ)).toUnit =
      (exponent c η (coordinatesOfDiffeomorph ψ).toUnit).comp Φ.toContMDiffMap := by
  change exponent c (η.comp Φ.toContMDiffMap)
    (sphereCoordinates (Φ.trans ψ).toContMDiffMap) =
      (exponent c η (sphereCoordinates ψ.toContMDiffMap)).comp Φ.toContMDiffMap
  rw [exponent_sphereMap, exponent_sphereMap]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space M] [T2Space N]

/-- The prescribed transported data are an actual round representative of the pulled metric. -/
theorem roundRepresentative_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η) :
    Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (Φ.trans ψ) =
      conformalMetric (Diffeomorph.pullbackMetricCross g Φ) (η.comp Φ.toContMDiffMap) := by
  rw [← Diffeomorph.pullbackMetricCross_trans, hψ,
    SmoothRiemannianMetric.pullback_conformalMetric]
  rfl

/-- Pullback preserves and reflects the actual curvature-one admissible exponent class. -/
theorem mem_roundExponents_pullback_iff (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) :
    u.comp Φ.toContMDiffMap ∈ roundExponents (Diffeomorph.pullbackMetricCross g Φ) ↔
      u ∈ roundExponents g := by
  have h := Curvature.sectionalCurvature_pullbackCross_iff (conformalMetric g u) Φ 1
  rw [SmoothRiemannianMetric.pullback_conformalMetric] at h
  exact h

variable [CompactSpace M] [CompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual intrinsic exponential integral commutes with diffeomorphism pullback. -/
theorem intrinsicObjective_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) :
    intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ) (u.comp Φ.toContMDiffMap) =
      intrinsicObjective g u :=
  integral_comp_pullbackMetricCross g Φ (fun y => Real.exp (-(u y)))

/-- Intrinsic admissible minimality is preserved and reflected by actual pullback. -/
theorem intrinsicMinimum_pullback_iff (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) :
    ((u.comp Φ.toContMDiffMap) ∈ roundExponents (Diffeomorph.pullbackMetricCross g Φ) ∧
      IsMinOn (intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ))
        (roundExponents (Diffeomorph.pullbackMetricCross g Φ)) (u.comp Φ.toContMDiffMap)) ↔
      (u ∈ roundExponents g ∧ IsMinOn (intrinsicObjective g) (roundExponents g) u) := by
  constructor
  · rintro ⟨hu, hmin⟩
    refine ⟨(mem_roundExponents_pullback_iff g Φ u).mp hu, ?_⟩
    intro v hv
    have h := hmin ((mem_roundExponents_pullback_iff g Φ v).mpr hv)
    change intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ) (u.comp Φ.toContMDiffMap) ≤
      intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ) (v.comp Φ.toContMDiffMap) at h
    rwa [intrinsicObjective_pullback, intrinsicObjective_pullback] at h
  · rintro ⟨hu, hmin⟩
    refine ⟨(mem_roundExponents_pullback_iff g Φ u).mpr hu, ?_⟩
    intro v hv
    let w := v.comp Φ.symm.toContMDiffMap
    have hc : w.comp Φ.toContMDiffMap = v := by
      ext x
      change v (Φ.symm (Φ x)) = v x
      rw [Φ.symm_apply_apply]
    have hw : w ∈ roundExponents g :=
      (mem_roundExponents_pullback_iff g Φ w).mp (by rw [hc]; exact hv)
    have hi := intrinsicObjective_pullback g Φ w
    rw [hc] at hi
    change intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ) (u.comp Φ.toContMDiffMap) ≤
      intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ) v
    rw [intrinsicObjective_pullback, hi]
    exact hmin hw

/-- The prescribed transported exponent has exactly the same actual scalar mass. -/
theorem mass_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    WeightedSphereMoments.mass
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (Diffeomorph.pullbackMetricCross g Φ))
      (weight (η.comp Φ.toContMDiffMap)) =
      WeightedSphereMoments.mass (riemannianVolumeMeasure 𝓘(ℝ, F) N g) (weight η) :=
  integral_comp_pullbackMetricCross g Φ (weight η)

/-- The prescribed transported sphere coordinates have exactly the same actual vector moment. -/
theorem moment_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    WeightedSphereMoments.moment
      (riemannianVolumeMeasure 𝓘(ℝ, E) M (Diffeomorph.pullbackMetricCross g Φ))
      (weight (η.comp Φ.toContMDiffMap))
      (SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph (Φ.trans ψ)).val) =
      WeightedSphereMoments.moment (riemannianVolumeMeasure 𝓘(ℝ, F) N g) (weight η)
        (SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph ψ).val) :=
  integral_comp_pullbackMetricCross g Φ
    (fun y => weight η y • SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph ψ).val y)

/-- The parameter agrees for the prescribed transported representative. -/
theorem selectedParameter_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    selectedParameter (Diffeomorph.pullbackMetricCross g Φ) (η.comp Φ.toContMDiffMap)
      (coordinatesOfDiffeomorph (Φ.trans ψ)) =
      selectedParameter g η (coordinatesOfDiffeomorph ψ) := by
  rw [selectedParameter, mass_pullback, moment_pullback]
  rfl

/-- The selected smooth exponent is natural for the prescribed transported representative. -/
theorem selectedExponent_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    selectedExponent (Diffeomorph.pullbackMetricCross g Φ) (η.comp Φ.toContMDiffMap)
      (coordinatesOfDiffeomorph (Φ.trans ψ)) =
      (selectedExponent g η (coordinatesOfDiffeomorph ψ)).comp Φ.toContMDiffMap := by
  rw [selectedExponent, selectedParameter_pullback, exponent_pullback]
  rfl

/-- The candidate metric is the actual metric pullback for the transported representative. -/
theorem candidateMetric_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    candidateMetric (Diffeomorph.pullbackMetricCross g Φ) (η.comp Φ.toContMDiffMap)
      (coordinatesOfDiffeomorph (Φ.trans ψ)) =
      Diffeomorph.pullbackMetricCross (candidateMetric g η (coordinatesOfDiffeomorph ψ)) Φ := by
  unfold candidateMetric
  rw [selectedExponent_pullback, SmoothRiemannianMetric.pullback_conformalMetric]
  rfl

/-- The attained actual normalization integral is unchanged under prescribed transport. -/
theorem intrinsicObjective_selectedExponent_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ)
      (selectedExponent (Diffeomorph.pullbackMetricCross g Φ) (η.comp Φ.toContMDiffMap)
        (coordinatesOfDiffeomorph (Φ.trans ψ))) =
      intrinsicObjective g (selectedExponent g η (coordinatesOfDiffeomorph ψ)) := by
  rw [selectedExponent_pullback, intrinsicObjective_pullback]

/-- Any valid representative of the pulled metric selects the same transported smooth exponent. -/
theorem selectedExponent_pullback_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (Diffeomorph.pullbackMetricCross g Φ) θ) :
    selectedExponent (Diffeomorph.pullbackMetricCross g Φ) θ (coordinatesOfDiffeomorph χ) =
      (selectedExponent g η (coordinatesOfDiffeomorph ψ)).comp Φ.toContMDiffMap :=
  (selectedExponent_eq_of_roundRepresentatives (Diffeomorph.pullbackMetricCross g Φ)
    θ (η.comp Φ.toContMDiffMap) χ (Φ.trans ψ) hχ
    (roundRepresentative_pullback g η ψ Φ hψ)).trans (selectedExponent_pullback g η ψ Φ)

/-- Any valid representative of the pulled metric gives the actual pullback candidate metric. -/
theorem candidateMetric_pullback_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (Diffeomorph.pullbackMetricCross g Φ) θ) :
    candidateMetric (Diffeomorph.pullbackMetricCross g Φ) θ (coordinatesOfDiffeomorph χ) =
      Diffeomorph.pullbackMetricCross (candidateMetric g η (coordinatesOfDiffeomorph ψ)) Φ :=
  (candidateMetric_eq_of_roundRepresentatives (Diffeomorph.pullbackMetricCross g Φ)
    θ (η.comp Φ.toContMDiffMap) χ (Φ.trans ψ) hχ
    (roundRepresentative_pullback g η ψ Φ hψ)).trans (candidateMetric_pullback g η ψ Φ)

/-- Any valid alternate representative has the same actual attained integral after pullback. -/
theorem intrinsicObjective_pullback_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) (η : C^∞⟮𝓘(ℝ, F), N; ℝ⟯)
    (ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (Diffeomorph.pullbackMetricCross g Φ) θ) :
    intrinsicObjective (Diffeomorph.pullbackMetricCross g Φ)
      (selectedExponent (Diffeomorph.pullbackMetricCross g Φ) θ (coordinatesOfDiffeomorph χ)) =
      intrinsicObjective g (selectedExponent g η (coordinatesOfDiffeomorph ψ)) := by
  rw [selectedExponent_pullback_of_roundRepresentatives g η ψ Φ θ χ hψ hχ,
    intrinsicObjective_pullback]

end SphericalNormalization
