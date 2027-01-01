import IndexTheory.Integration.RoundSphereVolume4
import IndexTheory.Geometry.EuclideanRadialAngularForm4
import IndexTheory.Integration.OrientedOrthogonalSphereQuotient

/-! # Exact volume normalization on the actual orthogonal sphere quotient -/
noncomputable section
open Manifold Metric Set Module DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff
namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- The actual projection pulls the descended oriented round volume back to
exactly the outward radial sphere form. -/
theorem pullback_volumeForm_orthogonalSphereProjection :
    DifferentialForm.pullback (orthogonalSphereProjection ρ hdet hfree)
      (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).contMDiff
      (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) =
      DifferentialForm.pullback (Subtype.val : S3 → E4) contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet) := by
  rw [← metricVolumeForm_roundSphere_three]
  let p := orthogonalSphereProjection ρ hdet hfree
  let hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  let g := orientedOrthogonalSphereRoundMetric ρ hdet hfree
  let o := (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialForm.pullback_apply, metricVolumeForm_apply, metricVolumeForm_apply]
  have h := metricVolumeFormAt_map (localPullMetric g p hp) g
    (sphereOrientation 3 (by decide)) o x (p x)
    (hp.mfderivToContinuousLinearEquiv (by simp) x)
    (fun v w => (localPullMetric_inner g p hp x v w).symm)
    (orthogonalSphereProjection_positive ρ hdet hfree x)
  rw [localPullMetric_orientedOrthogonalSphereRoundMetric ρ hdet hfree] at h
  exact h

/-- The actual quotient round metric has total oriented volume 2π² divided by
the order of the original acting group. -/
theorem integralTopForm_volume_orthogonalSphereQuotient :
    integralTopForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
      (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) =
      (2 * Real.pi ^ 2) / (Nat.card Γ : ℝ) := by
  have h := integralTopForm_pullback_orthogonalSphereProjection ρ hdet hfree
    (metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation)
  rw [pullback_volumeForm_orthogonalSphereProjection,
    integralTopForm_radial_unitSphere_four] at h
  have hc : (Nat.card Γ : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply (eq_div_iff hc).mpr
  rw [mul_comm]
  exact h.symm

/-- The normalized round boundary correction on this actual quotient is 1/|Γ|. -/
theorem integralTopForm_normalized_volume_orthogonalSphereQuotient :
    integralTopForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
      ((1 / (2 * Real.pi ^ 2)) •
        metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) =
      1 / (Nat.card Γ : ℝ) := by
  rw [integralTopForm_smul, integralTopForm_volume_orthogonalSphereQuotient]
  field_simp

/-- Pulling the actual quotient normalized volume back gives the actual
Euclidean Levi–Civita radial angular form, not a freely chosen comparison form. -/
theorem pullback_normalizedVolume_orthogonalSphereProjection_eq_euclideanAngular :
    let oe := ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
    DifferentialForm.pullback (orthogonalSphereProjection ρ hdet hfree)
      (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).contMDiff
      ((1 / (2 * Real.pi ^ 2)) •
        metricVolumeForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation) =
      DifferentialForm.pullback AngularForm.euclideanRadialUnitSection
        AngularForm.euclideanRadialUnitSection.contMDiff
        (AngularForm.four (euclideanMetric (E := E4)) oe) := by
  dsimp only
  rw [DifferentialForm.pullback_smul, pullback_volumeForm_orthogonalSphereProjection,
    AngularForm.four_euclideanRadialUnitSection]

end IndexTheory
