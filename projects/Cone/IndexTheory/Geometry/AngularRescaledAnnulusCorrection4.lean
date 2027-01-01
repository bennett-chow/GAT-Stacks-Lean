import IndexTheory.Geometry.AngularRescaledSphereCorrection4
import IndexTheory.Topology.SphereOpenInclusion

/-! # The end correction on the standard fixed annulus -/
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



/-- For the standard annulus and its canonical sphere inclusion, the actual
rescaled angular integral tends to one. Domain containment and C² decay retain
independent original thresholds. -/
theorem tendsto_integral_normalizedRadial_standardAnnulus_one
    (U : TopologicalSpace.Opens E4) (g : SmoothRiemannianMetric (𝓡 4) U)
    (σ : SmoothRiemannianMetric (𝓡 3) S3) {C τ Rdecay Rdom : ℝ}
    (hC : 0 ≤ C) (hτ : 0 < τ)
    (hU : ∀ x : E4, Rdom ≤ ‖x‖ → x ∈ U)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ y : E4, Rdecay ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (fun z => metricCoefficientsOnOpen U g z -
        (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) y‖ ≤ C * ‖y‖ ^ (-τ - (k : ℝ))) :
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
    let gR := rescaleMetricOnFixedOpen U A g
    let u := fun R => normalizeAlong (gR R) q (fun y => (q y : E4))
      (contMDiff_radialFieldAlong_onOpen A q) hne
    Tendsto (fun R => integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (u R) (u R).contMDiff (four (gR R) o))) atTop (𝓝 1) := by
  intro A hS q o hne gR u
  exact tendsto_integral_normalizedRadial_rescaleMetricOnFixedOpen_one U A g q
    (fun _ => rfl) σ hC hτ (by norm_num : (0 : ℝ) < 1/2)
    (fun _ hx => hx.1.le) hU hdecay

end IndexTheory.AngularForm
