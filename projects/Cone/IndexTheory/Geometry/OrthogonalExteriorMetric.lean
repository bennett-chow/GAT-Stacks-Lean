import IndexTheory.Topology.OrthogonalExteriorCoordinates
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The actual lifted metric of an orthogonal quotient end -/
noncomputable section
open Set Manifold DifferentialGeometry Metric
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- Compose the actual quotient coordinates with the supplied smooth end
chart. The radius is shifted by the core's physical radius. -/
def orthogonalExteriorMap
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞) : Ext → M :=
  fun x => p (orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x)

omit [IsManifold (𝓡 4) ∞ M] in
/-- The actual lifted end map is a local diffeomorphism; positivity of the
radial coordinate follows from the defining exterior inequality. -/
theorem orthogonalExteriorMap_isLocalDiffeomorph
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞
      (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) := by
  intro x
  have hs : orthogonalExteriorCoordinates ρ hdet hfree R₀ hR₀ x ∈ p.source := by
    apply hsource
    refine ⟨mem_univ _,?_⟩
    change 0 < ‖x.val‖ - R₀
    exact sub_pos.mpr x.property
  exact ((orthogonalExteriorCoordinates_isLocalDiffeomorph ρ hdet hfree R₀ hR₀) x).comp
    (𝓡 4) M (p.isLocalDiffeomorphAt _ _ ∞ hs)

/-- The lifted metric is constructed from the actual ambient metric and the
actual quotient end map. It is not an independent coordinate metric family. -/
def orthogonalExteriorMetric
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source) :
    SmoothRiemannianMetric (𝓡 4) Ext :=
  localPullMetric g (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p)
    (orthogonalExteriorMap_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource)

/-- The defining pullback equation retains the literal map and ambient metric. -/
theorem orthogonalExteriorMetric_inner
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (x : Ext) (v w : E4) :
    (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource).inner x v w =
      g.inner (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p x)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) x v)
        (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) x w) :=
  localPullMetric_inner g _ _ x v w

end IndexTheory
