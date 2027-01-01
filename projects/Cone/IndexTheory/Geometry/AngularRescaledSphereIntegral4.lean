import IndexTheory.Geometry.AngularRadialSphereIntegralLimit4
import IndexTheory.Geometry.MetricFixedOpenRescaleLimit

/-! # Radial angular integral convergence from actual exterior C² decay -/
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



/-- The actual fixed-annulus rescalings have radial angular integrals converging
to the flat radial integral, from the original exterior C² decay estimates. -/
theorem tendsto_integral_normalizedRadial_rescaleMetricOnFixedOpen
    (U A : TopologicalSpace.Opens E4) (g : SmoothRiemannianMetric (𝓡 4) U)
    (o : ManifoldOrientation (𝓡 4) A 4)
    (q : C^∞⟮𝓡 3,S3;𝓡 4,A⟯) (hq : ∀ p : S3, (q p : E4) = (p : E4))
    (σ : SmoothRiemannianMetric (𝓡 3) S3) {C τ Rdecay Rdom a : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (ha : 0 < a)
    (hA : ∀ x ∈ A, a ≤ ‖x‖) (hU : ∀ x : E4, Rdom ≤ ‖x‖ → x ∈ U)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ y : E4, Rdecay ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen U g z - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) y‖ ≤
        C * ‖y‖ ^ (-τ - (k : ℝ))) :
    let hne : ∀ p : S3, (q p : E4) ≠ 0 := by
      intro p
      rw [hq]
      exact ne_zero_of_mem_unit_sphere p
    let gR := rescaleMetricOnFixedOpen U A g
    let u := fun R => normalizeAlong (gR R) q (fun y => (q y : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    let g₀ := (euclideanMetric (E := E4)).restrictOpen A
    let u₀ := normalizeAlong g₀ q (fun y => (q y : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    Tendsto (fun R => integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (u R) (u R).contMDiff (four (gR R) o))) atTop
      (𝓝 (integralTopForm σ (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback u₀ u₀.contMDiff (four g₀ o)))) := by
  have hlim := tendstoUniformlyOn_rescaleMetricOnFixedOpen_twoJet U A g ((show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ))
    hC hτ ha hA hU hdecay
  have hSA : sphere (0 : E4) 1 ⊆ (A : Set E4) := by
    intro x hx
    have hp := (q ⟨x,hx⟩).property
    change (q ⟨x,hx⟩ : E4) ∈ A at hp
    rw [hq] at hp
    exact hp
  exact tendsto_integral_normalizedRadial_sphere_of_metricCoefficient_twoJet A
    (rescaleMetricOnFixedOpen U A g) o q hq σ (by exact hlim.mono hSA)

end IndexTheory.AngularForm
