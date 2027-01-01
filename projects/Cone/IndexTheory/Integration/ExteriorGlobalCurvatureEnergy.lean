import IndexTheory.Integration.ExteriorCollarCurvatureTail
import IndexTheory.Integration.EulerCurvatureIntegral

/-! # Global curvature integrability from an actual compact core and ALE end -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Metric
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
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Smoothness on the actual compact core and C² decay of the actual lifted
end metric imply global square integrability of curvature. The analytic decay
threshold is independent of the geometric end radius. -/
theorem integrable_riemannNormSq_of_orthogonal_exterior_decay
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
    Integrable (riemannNormSq g) (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  obtain ⟨T₀,_,_,_,_,_,htail⟩ := exists_exteriorCollarTruncation_curvature_energy_tail
    ρ hdet hfree R₀ hR₀ hK e hboundary hzero g p hsource hp hC hτ hdecay
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcore := integrableOn_riemannNormSq_of_isCompact g
    (μ := riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)
    (isCompact_exteriorCollarTruncation hK e T₀)
  have hall := integrableOn_union.mpr ⟨hcore,(htail T₀ le_rfl).1⟩
  simpa only [union_compl_self,integrableOn_univ] using hall

end IndexTheory
