import IndexTheory.Geometry.MetricCoefficientDecay

/-! # Coefficient jets of a constant metric on an open subset -/
noncomputable section
open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

/-- A metric with constant bilinear coefficients has the actual constant
coefficient germ at every interior point. This includes all derivative orders
without making a smoothness claim for its zero extension across the boundary. -/
theorem metricCoefficientsOnOpen_eventuallyEq_const
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x : U, g.inner x = B) (x : U) :
    metricCoefficientsOnOpen U g =ᶠ[𝓝 (x : E)] fun _ => B := by
  filter_upwards [U.isOpen.mem_nhds x.property] with y hy
  exact (metricCoefficientsOnOpen_apply U g ⟨y,hy⟩).trans (hB ⟨y,hy⟩)

/-- The actual first two coefficient derivatives of a constant metric vanish. -/
theorem metricCoefficientsOnOpen_const_twoJet
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x : U, g.inner x = B) (x : U) :
    (metricCoefficientsOnOpen U g x, fderiv ℝ (metricCoefficientsOnOpen U g) x,
      fderiv ℝ (fderiv ℝ (metricCoefficientsOnOpen U g)) x) = (B,0,0) := by
  have h := metricCoefficientsOnOpen_eventuallyEq_const U g B hB x
  exact Prod.ext h.eq_of_nhds (Prod.ext (by simpa using h.fderiv_eq)
    (by simpa using h.fderiv.fderiv_eq))

end IndexTheory
