import IndexTheory.Integration.ExteriorGlobalCurvatureEnergy
import IndexTheory.Integration.CurvatureIntegrability4
import IndexTheory.Integration.ExteriorCollarIntegralLimit

/-! # Euler integrability and exhaustion from actual ALE decay -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Metric Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {Γ : Type} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The actual Euler density is absolutely integrable, and its integrals on the
same coordinate truncations converge to the whole-manifold integral. -/
theorem integrable_metricEulerDensity4_and_tendsto_of_orthogonal_exterior_decay
    {K : Set M} (hK : IsCompact K)
    (e : ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier, (e (z,⟨0,by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ (z : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) (r : ℝ) (hr : 0 < r),
      p (z,r) = (e (z,⟨r,hr.le⟩) : M))
    {C τ Rdecay : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
          (by rw [hsource])) y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Integrable (metricEulerDensity4 g)
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ∧
    Tendsto (fun T : ℝ => ∫ x in exteriorCollarTruncation e T, metricEulerDensity4 g x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) atTop
      (𝓝 (∫ x : M, metricEulerDensity4 g x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  have hRm := integrable_riemannNormSq_of_orthogonal_exterior_decay
    ρ hdet hfree R₀ hR₀ hK e hboundary hzero g p hsource hp hC hτ hdecay
  have hEuler := integrable_metricEulerDensity4_of_riemannNormSq g hRm
  exact ⟨hEuler,tendsto_integral_exteriorCollarTruncation hK e _ hEuler⟩

end IndexTheory
