import IndexTheory.Integration.ExteriorCollarCurvatureTail

/-! # Absolute Euler tails on the actual ALE truncations -/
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
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Actual C² end decay gives an absolute Euler tail of order R^(-2τ)
outside the same compact truncations. The constants are uniform over every
sufficiently large physical radius T + R₀. -/
theorem exists_exteriorCollarTruncation_euler_tail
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
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
    ∃ T₀ D : ℝ, 0 ≤ T₀ ∧ max R₀ Rdecay ≤ T₀+R₀ ∧ 1 ≤ T₀+R₀ ∧ 0 ≤ D ∧
      ∀ T : ℝ, T₀ ≤ T →
        IntegrableOn (metricEulerDensity4 g) (exteriorCollarTruncation e T)ᶜ
          (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ∧
        (∫ x in (exteriorCollarTruncation e T)ᶜ, |metricEulerDensity4 g x|
          ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ≤
          D * (T+R₀)^(-2*τ) := by
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  obtain ⟨T₀,D,hT₀,hR,hOne,hD,htail⟩ :=
    exists_exteriorCollarTruncation_curvature_energy_tail
      ρ hdet hfree R₀ hR₀ hK e hboundary hzero g p hsource hp hC hτ hdecay
  let B : ℝ := 33 / (32 * Real.pi ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨T₀,B * (D / (Nat.card Γ : ℝ)),hT₀,hR,hOne,
    mul_nonneg hB (div_nonneg hD (Nat.cast_nonneg _)),fun T hT => ?_⟩
  obtain ⟨hi,hbound⟩ := htail T hT
  refine ⟨integrable_metricEulerDensity4_of_riemannNormSq g hi,?_⟩
  calc
    _ ≤ B * ∫ x in (exteriorCollarTruncation e T)ᶜ, riemannNormSq g x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g :=
      integral_abs_metricEulerDensity4_le_riemannNormSq g hi
    _ ≤ B * ((D / (Nat.card Γ : ℝ)) * (T+R₀)^(-2*τ)) :=
      mul_le_mul_of_nonneg_left hbound hB
    _ = _ := (mul_assoc _ _ _).symm

end IndexTheory
