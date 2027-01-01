import IndexTheory.Geometry.OrthogonalExteriorMetric
import IndexTheory.Topology.OrthogonalExteriorSphere

/-! # Actual radial vectors under the lifted end map -/
noncomputable section
open Set Manifold DifferentialGeometry Metric
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "RI" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
local notation "Q" => (Topology.ClosedOrientedManifold.Carrier
  (Topology.ConnectedClosedOrientedManifold.toClosedOrientedManifold
    (orthogonalSphereQuotientManifold ρ hdet hfree)))

omit [IsManifold (𝓡 4) ∞ M] in
/-- The actual radius sphere lands at precisely the same quotient point and
physical collar height. -/
theorem orthogonalExteriorMap_exteriorSphereMap
    (p : PartialDiffeomorph RI (𝓡 4) (Q × ℝ) M ∞)
    (r : ℝ) (hr : R₀ < r) (z : S3) :
    orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p
      (exteriorSphereMap R₀ hR₀ r hr z) =
      p (orthogonalSphereProjection ρ hdet hfree z,r-R₀) := by
  unfold orthogonalExteriorMap
  rw [show exteriorSphereMap R₀ hR₀ r hr z =
    ⟨r • (z : E4), (exteriorSphereMap R₀ hR₀ r hr z).property⟩ from rfl]
  rw [orthogonalExteriorCoordinates_smul ρ hdet hfree R₀ hR₀ z hr]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The actual lifted position vector is `r` times the end chart's outward
radial tangent, with the original quotient point and shifted radius retained. -/
theorem mfderiv_orthogonalExteriorMap_radial
    (p : PartialDiffeomorph RI (𝓡 4) (Q × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (r : ℝ) (hr : R₀ < r) (z : S3) :
    mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p)
      (exteriorSphereMap R₀ hR₀ r hr z) (r • (z : E4)) =
      r • mfderiv RI (𝓡 4) p (orthogonalSphereProjection ρ hdet hfree z,r-R₀) (0,1) := by
  let c := orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀
  let x := exteriorSphereMap R₀ hR₀ r hr z
  have he : c x = (orthogonalSphereProjection ρ hdet hfree z,r-R₀) :=
    orthogonalExteriorCoordinates_smul ρ hdet hfree R₀ hR₀ z hr
  have hs : c x ∈ p.source := by
    rw [he]
    exact hsource ⟨mem_univ _,sub_pos.mpr hr⟩
  have h := mfderiv_comp_apply x (p.mdifferentiableAt (by simp) hs)
    ((orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀).contMDiff.mdifferentiable (by simp) x)
    (r • (z : E4))
  change mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) x
      (r • (z : E4)) = mfderiv RI (𝓡 4) p (c x)
      (mfderiv (𝓡 4) RI c x (r • (z : E4))) at h
  erw [mfderiv_orthogonalExteriorCoordinates_radial R₀ hR₀ ρ hdet hfree r hr z,he] at h
  have hv : ((0,r) : EuclideanSpace ℝ (Fin 3) × ℝ) = r • (0,1) := by simp
  calc
    _ = mfderiv RI (𝓡 4) p (orthogonalSphereProjection ρ hdet hfree z,r-R₀) (0,r) := h
    _ = _ := by erw [hv,map_smul]


end IndexTheory
