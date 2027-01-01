/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.Formula
import RicciFlow.Geometry.Metric.Sphere.Lorentz

/-!
# The normalization candidate from an actual round representative

An actual supplied sphere diffeomorphism identifying one conformal representative
with the round metric turns every displayed factor into a genuine Lorentz round
pullback. Selecting the previously proved minimizing parameter gives the same
identity for the actual candidate metric. Existence of a supplied representative,
exhaustion of all round factors and intrinsic choice independence remain separate.
-/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere

namespace SphericalNormalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The factor of an actual smooth sphere map is the actual sphere denominator composed with it. -/
theorem factor_sphereMap (c : Ambient) (ψ : C^∞⟮𝓘(ℝ, E), M; 𝓡 3, Carrier⟯) :
    (factor c (sphereCoordinates ψ)).val = (SphereLorentz.denominator c).val.comp ψ := by
  ext x
  rw [factor_apply, toEuclidean_sphereCoordinates]
  change Real.sqrt (1 + ‖c‖ ^ 2) - ⟪c, (ψ x).val⟫_ℝ =
    (SphereLorentz.denominator c).val (ψ x)
  rw [SphereLorentz.denominator_apply]
  rfl

/-- The actual exponent is the original exponent plus the composed sphere logarithmic factor. -/
theorem exponent_sphereMap (c : Ambient) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : C^∞⟮𝓘(ℝ, E), M; 𝓡 3, Carrier⟯) :
    exponent c η (sphereCoordinates ψ) =
      η + (-PositiveSmoothFunctions.log (SphereLorentz.denominator c)).comp ψ := by
  ext x
  rw [exponent_apply]
  change η x - Real.log ((factor c (sphereCoordinates ψ)).val x) =
    η x + -Real.log ((SphereLorentz.denominator c).val (ψ x))
  rw [factor_sphereMap]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Every displayed factor is an actual round pullback after a supplied round representative. -/
theorem conformalMetric_eq_lorentz_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (c : Ambient) :
    conformalMetric g (exponent c η (coordinatesOfDiffeomorph ψ).toUnit) =
      Diffeomorph.pullbackMetricCross (roundMetric (n := 3))
        (ψ.trans (SphereLorentz.diffeomorph c)) := by
  change conformalMetric g (exponent c η (sphereCoordinates ψ.toContMDiffMap)) = _
  rw [exponent_sphereMap]
  rw [← Diffeomorph.pullbackMetricCross_trans, SphereLorentz.pullback_roundMetric,
    SmoothRiemannianMetric.pullback_conformalMetric, hψ, ← conformalMetric_add]
  rfl

variable [CompactSpace M]

/-- The actual minimizing candidate is the Lorentz round pullback of the supplied representative. -/
theorem candidateMetric_eq_lorentz_pullback (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η) :
    candidateMetric g η (coordinatesOfDiffeomorph ψ) =
      Diffeomorph.pullbackMetricCross (roundMetric (n := 3))
        (ψ.trans (SphereLorentz.diffeomorph
          (selectedParameter g η (coordinatesOfDiffeomorph ψ)))) :=
  conformalMetric_eq_lorentz_pullback g η ψ hψ _

end SphericalNormalization
