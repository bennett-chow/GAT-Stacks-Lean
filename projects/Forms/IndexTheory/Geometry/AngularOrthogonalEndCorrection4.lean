import IndexTheory.Geometry.AngularRescaledAnnulusCorrection4
import IndexTheory.Geometry.OrthogonalExteriorMetric

/-! # The radial end correction for the actual lifted exterior metric -/
noncomputable section
open Manifold Module Set Filter Metric DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ)



variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
local notation "Ext" => (TopologicalSpace.Opens.mk
  (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- C² decay on the actual lifted exterior, starting at its own decay radius,
forces the actual fixed-annulus radial angular integral to tend to one. No
estimate on points outside the exterior is required. -/
theorem tendsto_integral_normalizedRadial_orthogonalExterior_standardAnnulus_one
    (g : SmoothRiemannianMetric (𝓡 4) M)
    (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
      ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) {C τ Rdecay : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
          hsource) y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    let gm := orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p hsource
    let A : TopologicalSpace.Opens E4 :=
      ⟨{x | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2},
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)⟩
    let hS : sphere (0 : E4) 1 ⊆ (A : Set E4) := by
      intro x hx
      change (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2
      rw [mem_sphere_zero_iff_norm.mp hx]
      norm_num
    let q := sphereInclusionToOpen (n := 3) A hS
    let o := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A
    let hne : ∀ p : S3, (q p : E4) ≠ 0 := fun p => ne_zero_of_mem_unit_sphere p
    let gR := rescaleMetricOnFixedOpen Ext A gm
    let u := fun R => normalizeAlong (gR R) q (fun y => (q y : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    Tendsto (fun R => integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (u R) (u R).contMDiff (four (gR R) o))) atTop (𝓝 1) := by
  intro gm A hS q o hne gR u
  have hU : ∀ x : E4, R₀ + 1 ≤ ‖x‖ → x ∈ Ext := by
    intro x hx
    change R₀ < ‖x‖
    linarith
  have hd : ∀ k : ℕ, k ≤ 2 → ∀ y : E4, max Rdecay (R₀ + 1) ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen Ext gm z -
        (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) y‖ ≤ C * ‖y‖ ^ (-τ - (k : ℝ)) := by
    intro k hk y hy
    exact hdecay k hk ⟨y,hU y ((le_max_right _ _).trans hy)⟩
      ((le_max_left _ _).trans hy)
  exact tendsto_integral_normalizedRadial_standardAnnulus_one Ext gm σ hC hτ hU hd

end IndexTheory.AngularForm
