import IndexTheory.Integration.FiniteExteriorCurvatureEnergy
import IndexTheory.Integration.CurvatureIntegrability4
import IndexTheory.Integration.ExteriorCollarIntegralLimit

/-! # Euler integrability and exhaustion for finitely many actual ALE ends -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Metric Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
variable {J : Type} [Finite J] {Γ : J → Type} [∀ j, Group (Γ j)] [∀ j, Finite (Γ j)]
  (ρ : ∀ j, Γ j →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ j a, LinearMap.det (ρ j a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ j (a : Γ j) (x : sphere (0 : E4) 1), ρ j a (x : E4) = x → a = 1)
  (R₀ : J → ℝ) (hR₀ : ∀ j, 0 ≤ R₀ j)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
local notation "Ext" j => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi (R₀ j))) (isOpen_Ioi.preimage continuous_norm))

/-- Independent positive C² decay orders on finitely many actual ends give
absolute Euler integrability and convergence on the same common-core collar
truncations. The empty end set is included. -/
theorem integrable_metricEulerDensity4_and_tendsto_of_finite_orthogonal_exterior_decay
    {K : Set M} (hK : IsCompact K)
    (e : ((Σ j, (orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier) × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : ∀ j, PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ((orthogonalSphereQuotientManifold (ρ j) (hdet j) (hfree j)).Carrier × ℝ) M ∞)
    (hsource : ∀ j, (p j).source = univ ×ˢ Ioi (0 : ℝ))
    (hp : ∀ j z t (ht : 0 < t), p j (z,t) = (e (⟨j,z⟩,⟨t,ht.le⟩) : M))
    {C τ Rdecay : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hτ : ∀ j, 0 < τ j)
    (hdecay : ∀ j (k : ℕ), k ≤ 2 → ∀ x : Ext j, Rdecay j ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen (Ext j) (orthogonalExteriorMetric (ρ j) (hdet j) (hfree j)
          (R₀ j) (hR₀ j) g (p j) (by rw [hsource])) y -
            (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C j * ‖(x : E4)‖ ^ (-τ j - (k : ℝ))) :
    let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    Integrable (metricEulerDensity4 g)
      (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ∧
    Tendsto (fun T : ℝ => ∫ x in exteriorCollarTruncation e T, metricEulerDensity4 g x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) atTop
      (𝓝 (∫ x : M, metricEulerDensity4 g x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g)) := by
  let : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  have hRm := integrable_riemannNormSq_of_finite_orthogonal_exterior_decay
    ρ hdet hfree R₀ hR₀ hK e g p hsource hp hC hτ hdecay
  have hEuler := integrable_metricEulerDensity4_of_riemannNormSq g hRm
  exact ⟨hEuler,tendsto_integral_exteriorCollarTruncation hK e _ hEuler⟩

end IndexTheory
