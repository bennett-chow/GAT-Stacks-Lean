/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.RoundPullback
import RicciFlow.Geometry.Metric.Sphere.ConformalClassification
import RicciFlow.Geometry.Curvature.Metric.SectionalPullback

/-!
# Exhaustion of curvature-one exponents from a supplied round representative

One actual round representative identifies every curvature-one conformal exponent
with a unique member of the Lorentz factor family. Compactness is not needed for
this geometric exhaustion; no round representative is assumed for a competitor.
-/

noncomputable section
open Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere

namespace SphericalNormalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- Transporting a displayed exponent to the sphere recovers its actual logarithmic factor. -/
theorem exponent_sub_comp_symm (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier) (c : Ambient) :
    (exponent c η (coordinatesOfDiffeomorph ψ).toUnit - η).comp ψ.symm.toContMDiffMap =
      -PositiveSmoothFunctions.log (SphereLorentz.denominator c) := by
  change (exponent c η (sphereCoordinates ψ.toContMDiffMap) - η).comp
    ψ.symm.toContMDiffMap = _
  rw [exponent_sphereMap]
  ext x
  change η (ψ.symm x) + -PositiveSmoothFunctions.log (SphereLorentz.denominator c)
    (ψ (ψ.symm x)) - η (ψ.symm x) =
      -PositiveSmoothFunctions.log (SphereLorentz.denominator c) x
  rw [ψ.apply_symm_apply]
  ring

/-- A genuine sphere diffeomorphism makes the displayed exponent parameterization injective. -/
theorem exponent_injective (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier) :
    Function.Injective (fun c : Ambient => exponent c η (coordinatesOfDiffeomorph ψ).toUnit) := by
  intro c d h
  have hp := congrArg (fun u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ =>
    SphereConformal.parameter ((u - η).comp ψ.symm.toContMDiffMap)) h
  simpa only [exponent_sub_comp_symm, SphereConformal.parameter_factor] using hp

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The intrinsic set of smooth exponents whose actual conformal metric has curvature one. -/
def roundExponents (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Set C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  {u | ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
    Riemannian.sectionalCurvature (conformalMetric g u) x v w = 1}

/-- Pulling a conformal metric back through the base representative gives its sphere exponent. -/
theorem pullback_conformalMetric_symm (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    Diffeomorph.pullbackMetricCross (conformalMetric g u) ψ.symm =
      conformalMetric (roundMetric (n := 3)) ((u - η).comp ψ.symm.toContMDiffMap) := by
  have he : conformalMetric g u = conformalMetric (conformalMetric g η) (u - η) := by
    rw [← conformalMetric_add]
    congr 1
    ext x
    simp
  rw [he, SmoothRiemannianMetric.pullback_conformalMetric, ← hψ,
    Diffeomorph.pullbackMetricCross_trans, ψ.symm_trans_self,
    Diffeomorph.pullbackMetricCross_refl]
  rfl

private theorem round_curvature (x : Carrier) (v w : TangentSpace (𝓡 3) x)
    (hLI : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature (roundMetric (n := 3)) x v w = 1 := by
  have h := SphereConformal.sectionalCurvature_roundPullback
    (Diffeomorph.refl (𝓡 3) Carrier ∞) x v w hLI
  rwa [Diffeomorph.pullbackMetricCross_refl] at h

/-- Every displayed exponent is intrinsically curvature one after an actual round representative. -/
theorem exponent_mem_roundExponents (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (c : Ambient) : exponent c η (coordinatesOfDiffeomorph ψ).toUnit ∈ roundExponents g := by
  change ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
    Riemannian.sectionalCurvature (conformalMetric g
      (exponent c η (coordinatesOfDiffeomorph ψ).toUnit)) x v w = 1
  rw [conformalMetric_eq_lorentz_pullback g η ψ hψ]
  exact Curvature.sectionalCurvature_pullbackCross_eq _ _ 1 round_curvature

/-- One actual base representative exhausts every curvature-one exponent with a unique parameter. -/
theorem mem_roundExponents_iff_existsUnique_exponent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    u ∈ roundExponents g ↔
      ∃! c : Ambient, u = exponent c η (coordinatesOfDiffeomorph ψ).toUnit := by
  constructor
  · intro hu
    have hK := Curvature.sectionalCurvature_pullbackCross_eq
      (conformalMetric g u) ψ.symm 1 hu
    rw [pullback_conformalMetric_symm g η ψ hψ u] at hK
    obtain ⟨c, hc, _⟩ :=
      (SphereConformal.conformal_sectionalCurvature_iff_existsUnique_factor
        ((u - η).comp ψ.symm.toContMDiffMap)).mp hK
    have he : u = exponent c η (coordinatesOfDiffeomorph ψ).toUnit := by
      change u = exponent c η (sphereCoordinates ψ.toContMDiffMap)
      rw [exponent_sphereMap]
      ext x
      have hx := DFunLike.congr_fun hc (ψ x)
      change u (ψ.symm (ψ x)) - η (ψ.symm (ψ x)) =
        -PositiveSmoothFunctions.log (SphereLorentz.denominator c) (ψ x) at hx
      rw [ψ.symm_apply_apply] at hx
      change u x = η x + -PositiveSmoothFunctions.log (SphereLorentz.denominator c) (ψ x)
      linarith
    exact ⟨c, he, fun d hd => exponent_injective η ψ (hd.symm.trans he)⟩
  · rintro ⟨c, rfl, _⟩
    exact exponent_mem_roundExponents g η ψ hψ c

/-- Given one base representative, curvature one is equivalent to an actual round pullback. -/
theorem mem_roundExponents_iff_exists_roundPullback (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    u ∈ roundExponents g ↔ ∃ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier,
      Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ = conformalMetric g u := by
  constructor
  · intro hu
    obtain ⟨c, rfl, _⟩ := (mem_roundExponents_iff_existsUnique_exponent g η ψ hψ u).mp hu
    exact ⟨ψ.trans (SphereLorentz.diffeomorph c),
      (conformalMetric_eq_lorentz_pullback g η ψ hψ c).symm⟩
  · rintro ⟨χ, hχ⟩
    change ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature (conformalMetric g u) x v w = 1
    rw [← hχ]
    exact Curvature.sectionalCurvature_pullbackCross_eq _ χ 1 round_curvature

end SphericalNormalization
