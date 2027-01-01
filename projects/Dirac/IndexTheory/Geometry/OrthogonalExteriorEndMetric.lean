import IndexTheory.Topology.OrthogonalExteriorEndCover
import IndexTheory.Geometry.OrthogonalExteriorMetric

/-! # Metric compatibility for the actual quotient covering of an end -/
noncomputable section
open Set Manifold DifferentialGeometry Metric
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))
variable (g : SmoothRiemannianMetric (𝓡 4) M)
  (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
  (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))

/-- The actual lifted metric is also exactly the pullback of the actual
restricted end metric by the end-valued covering map. -/
theorem orthogonalExteriorMetric_eq_localPullMetric_end :
    orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p (by rw [hsource]) =
      localPullMetric (g.restrictOpen ⟨p.target,p.open_target⟩)
        (orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource)
        (orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource) := by
  let q := orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource
  have hq := orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource
  have hd (x : Ext) : mfderiv (𝓡 4) (𝓡 4)
      (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) x = mfderiv (𝓡 4) (𝓡 4) q x := by
    have h := mfderiv_comp x
      ((isLocalDiffeomorph_subtype_val (I := 𝓡 4) ⟨p.target,p.open_target⟩).mdifferentiable (by simp) (q x))
      (hq.mdifferentiable (by simp) x)
    change mfderiv (𝓡 4) (𝓡 4)
      (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) x = _ at h
    rw [mfderiv_subtype_val] at h
    exact h
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change g.inner (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p x)
      (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) x v)
      (mfderiv (𝓡 4) (𝓡 4) (orthogonalExteriorMap ρ hdet hfree R₀ hR₀ p) x w) =
    g.inner (q x).val (mfderiv (𝓡 4) (𝓡 4) q x v) (mfderiv (𝓡 4) (𝓡 4) q x w)
  rw [hd]
  rfl

end IndexTheory
