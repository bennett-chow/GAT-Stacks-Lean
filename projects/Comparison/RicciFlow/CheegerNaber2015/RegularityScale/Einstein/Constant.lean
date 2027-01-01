/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Scaling
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # The Einstein equation on an open region and its invariant norm under homotheties -/

noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Operator Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {U V : Set M} {c : ℝ}

/-- A single real Einstein constant works for all tangent vectors at every point of the region. -/
def HasEinsteinConstantOn (g : SmoothRiemannianMetric I M) (U : Set M) (c : ℝ) : Prop :=
  ∀ x ∈ U, ∀ v w : TangentSpace I x, ricciTensor g x v w = c * g.inner x v w

theorem HasEinsteinConstantOn.mono (h : HasEinsteinConstantOn g U c) (hVU : V ⊆ U) :
    HasEinsteinConstantOn g V c := fun x hx => h x (hVU hx)

theorem HasEinsteinConstantOn.scaleMetric (h : HasEinsteinConstantOn g U c) {a : ℝ}
    (ha : 0 < a) : HasEinsteinConstantOn (scaleMetric a ha g) U (c / a) := by
  intro x hx v w
  rw [ricciTensor_scaleMetric, h x hx, scaleMetric_inner]
  field_simp

theorem HasEinsteinConstantOn.normSq_ricci (h : HasEinsteinConstantOn g U c) {x : M} (hx : x ∈ U) :
    normSq0S g x 2 (metricRicciAt g x) = c ^ 2 * Module.finrank ℝ E := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hid : metricRicciAt g x = c • metricTensor0S g x := by
    ext v
    have he : v = vec2 (I := I) (x := x) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
    rw [he, metricRicciAt_apply_eq_ricciTensor, Tensor0SSpace.smul_apply, metricTensor0S_apply]
    exact h x hx _ _
  rw [hid, normSq0S_smul, normSq0S_metricTensor0S_eq_card g b _ (metricInverseInBasis_of_orthonormal
    g b hb), Fintype.card_fin]
  rfl

theorem HasEinsteinConstantOn.sqrt_normSq_ricci (h : HasEinsteinConstantOn g U c)
    {x : M} (hx : x ∈ U) :
    Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) = |c| * Real.sqrt (Module.finrank ℝ E) := by
  rw [h.normSq_ricci hx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end DifferentialGeometry
