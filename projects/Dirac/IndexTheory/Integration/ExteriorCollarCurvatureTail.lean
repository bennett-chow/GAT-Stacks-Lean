import IndexTheory.Integration.OrthogonalEndCurvatureEnergy
import IndexTheory.Geometry.CurvatureOpenRestriction
import IndexTheory.Integration.OpenScalarIntegrability
import IndexTheory.Integration.OpenScalarIntegral
import IndexTheory.Integration.CurvatureIntegrability4
import IndexTheory.Topology.ExteriorCollarEndCompatibility
import IndexTheory.Topology.ExteriorCollarExhaustion

/-! # Quantitative curvature tails outside actual collar truncations -/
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

/-- C² metric decay gives a quantitative bound on the complement of every
sufficiently large actual collar truncation. The physical radius is T + R₀. -/
theorem exists_exteriorCollarTruncation_curvature_energy_tail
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
        IntegrableOn (riemannNormSq g) (exteriorCollarTruncation e T)ᶜ
          (riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ∧
        (∫ x in (exteriorCollarTruncation e T)ᶜ, riemannNormSq g x
          ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) ≤
          (D / (Nat.card Γ : ℝ)) * (T+R₀)^(-2*τ) := by
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_exterior_collar hK e
  let U : TopologicalSpace.Opens M := ⟨p.target,p.open_target⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  obtain ⟨R₁,D,hR₁,hR₁',hD,htail⟩ :=
    exists_end_riemannNormSq_integrable_tail_of_coefficient_decay
      ρ hdet hfree R₀ hR₀ g p hsource hC hτ hdecay
  let T₀ := max 0 (R₁-R₀)
  have hT₀ : 0 ≤ T₀ := le_max_left _ _
  have hRT₀ : R₁ ≤ T₀+R₀ := by dsimp [T₀]; linarith [le_max_right (0:ℝ) (R₁-R₀)]
  refine ⟨T₀,D,hT₀,hR₁.trans hRT₀,hR₁'.trans hRT₀,hD,fun T hT => ?_⟩
  have hT' : 0 ≤ T := hT₀.trans hT
  have hRT : R₁ ≤ T+R₀ := by linarith
  obtain ⟨hi,hbound⟩ := htail (T+R₀) hRT
  let S := (exteriorCollarTruncation e T)ᶜ
  have hS : MeasurableSet S :=
    (isCompact_exteriorCollarTruncation hK e T).isClosed.measurableSet.compl
  have hset := compl_exteriorCollarTruncation_eq_end_tail e hboundary hzero
    p.toOpenPartialHomeomorph hsource hp hT'
  have hpre : (Subtype.val : U → M) ⁻¹' S =
      {y : U | T+R₀ < (p.symm y.val).2+R₀} := by
    ext y
    change y.val ∈ (exteriorCollarTruncation e T)ᶜ ↔ _
    rw [hset]
    change (y.val ∈ p.target ∧ T < (p.symm y.val).2) ↔
      T+R₀ < (p.symm y.val).2+R₀
    have hy : y.val ∈ p.target := y.property
    simp only [hy,true_and,add_lt_add_iff_right]
  have hrestrict : (fun y : U => riemannNormSq g y.val) =
      riemannNormSq (g.restrictOpen U) := by
    funext y
    exact (riemannNormSq_restrictOpen g U y).symm
  have hsubset : S ⊆ (U : Set M) := by
    intro x hx
    change x ∈ (exteriorCollarTruncation e T)ᶜ at hx
    rw [hset] at hx
    exact hx.1
  have hiff := integrableOn_restrictOpen_iff g U
    (riemannNormSq_contMDiff g).continuous.measurable hS
  rw [hpre,hrestrict,inter_eq_left.mpr hsubset] at hiff
  refine ⟨hiff.mp hi,?_⟩
  have heq := setIntegral_restrictOpen g U (riemannNormSq g) S
  rw [hpre,inter_eq_left.mpr hsubset] at heq
  change (∫ y : U in {y : U | T+R₀ < (p.symm y.val).2+R₀},
    (fun y : U => riemannNormSq g y.val) y
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := U) (g.restrictOpen U)) = _ at heq
  rw [hrestrict] at heq
  exact heq ▸ hbound

end IndexTheory
