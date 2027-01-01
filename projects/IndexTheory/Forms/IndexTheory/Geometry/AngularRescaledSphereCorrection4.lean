import IndexTheory.Geometry.AngularRescaledSphereIntegral4
import IndexTheory.Geometry.AngularFlatOpenSphere4

/-! # The actual rescaled radial angular correction is one -/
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



/-- With the standard ambient orientation, exterior C² decay forces the actual
rescaled radial angular integral on the unit sphere to tend to +1. -/
theorem tendsto_integral_normalizedRadial_rescaleMetricOnFixedOpen_one
    (U A : TopologicalSpace.Opens E4) (g : SmoothRiemannianMetric (𝓡 4) U)
    (q : C^∞⟮𝓡 3,S3;𝓡 4,A⟯) (hq : ∀ p : S3, (q p : E4) = (p : E4))
    (σ : SmoothRiemannianMetric (𝓡 3) S3) {C τ Rdecay Rdom a : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ) (ha : 0 < a)
    (hA : ∀ x ∈ A, a ≤ ‖x‖) (hU : ∀ x : E4, Rdom ≤ ‖x‖ → x ∈ U)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ y : E4, Rdecay ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen U g z - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) y‖ ≤
        C * ‖y‖ ^ (-τ - (k : ℝ))) :
    let o := (ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A
    let hne : ∀ p : S3, (q p : E4) ≠ 0 := by
      intro p
      rw [hq]
      exact ne_zero_of_mem_unit_sphere p
    let gR := rescaleMetricOnFixedOpen U A g
    let u := fun R => normalizeAlong (gR R) q (fun y => (q y : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    Tendsto (fun R => integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (u R) (u R).contMDiff (four (gR R) o))) atTop (𝓝 1) := by
  dsimp only
  have h := tendsto_integral_normalizedRadial_rescaleMetricOnFixedOpen U A g
    ((ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)).restrictOpen A)
    q hq σ hC hτ ha hA hU hdecay
  dsimp only at h
  rw [integral_four_normalizedRadial_flatOpen_sphere A q hq σ] at h
  exact h

end IndexTheory.AngularForm
