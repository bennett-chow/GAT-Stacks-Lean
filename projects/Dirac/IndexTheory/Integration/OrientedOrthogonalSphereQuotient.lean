import IndexTheory.Geometry.OrientedOrthogonalSphereQuotient
import IndexTheory.Integration.FiniteCoverTopForm

/-! # Integration on the actual oriented finite sphere quotient -/

noncomputable section
open Metric Manifold Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- Oriented integration for the actual quotient projection, equipped with its
same descended round metric and outward-normal quotient orientation. -/
theorem integralTopForm_pullback_orthogonalSphereProjection
    (α : DifferentialForm (𝓡 3)
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier 3) :
    integralTopForm (roundMetric (E := E4) (n := 3)) (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback (orthogonalSphereProjection ρ hdet hfree)
          (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).contMDiff α) =
      (Nat.card Γ : ℝ) *
        integralTopForm (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
          (orthogonalSphereQuotientManifold ρ hdet hfree).orientation α :=
  integralTopForm_pullback_finiteCover (roundMetric (E := E4) (n := 3))
    (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
    (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree)
    (sphereOrientation 3 (by decide))
    (orthogonalSphereQuotientManifold ρ hdet hfree).orientation
    (orthogonalSphereProjection_positive ρ hdet hfree) (Nat.card Γ)
    (orthogonalSphereProjection_encard_fiber ρ hdet hfree) α

/-- The same canonical oriented projection pushes round volume to the original
group order times the uniquely descended round volume. -/
theorem riemannianVolumeMeasure_map_orthogonalSphereProjection :
    letI : MeasurableSpace S3 := borel S3
    letI : MeasurableSpace (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier :=
      borel (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier
    Measure.map (orthogonalSphereProjection ρ hdet hfree)
        (riemannianVolumeMeasure (I := 𝓡 3) (M := S3)
          (roundMetric (E := E4) (n := 3))) =
      (Nat.card Γ : ENNReal) •
        riemannianVolumeMeasure (I := 𝓡 3)
          (M := (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier)
          (orientedOrthogonalSphereRoundMetric ρ hdet hfree) := by
  let : MeasurableSpace S3 := borel S3
  let : BorelSpace S3 := ⟨rfl⟩
  let : MeasurableSpace (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier :=
    borel (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier
  let : BorelSpace (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier := ⟨rfl⟩
  exact riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (roundMetric (E := E4) (n := 3))
    (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
    (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree)
    (localPullMetric_orientedOrthogonalSphereRoundMetric ρ hdet hfree)
    (Nat.card Γ) (orthogonalSphereProjection_encard_fiber ρ hdet hfree)

end IndexTheory
