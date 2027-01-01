/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Comparison.Splitting.AffineFunctionFlow
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Local translations of the signed coordinate on a regular chart

For the restricted slice metric, the gradient of a smooth affine coordinate is
parallel. From each interior point its unit gradient has a local integral curve
along which the coordinate translates by the physical curve parameter.
-/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A zero Hessian in the tensor representation delivered by the closed-flow
limit makes its actual gradient parallel on the chart. -/
theorem closedLine_chart_gradient_parallel (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hH : ∀ x, hessTensorAt g u x = 0)
    (p : M) (v : TangentSpace I p) : (LeviCivita g) (gradientFun g u) p v = 0 := by
  apply cov_gradient_eq_zero_of_hessian_eq_zero g hu _ p v
  intro x
  ext a b
  have hz := congrArg (fun A => A (vec2 a b)) (hH x)
  change hessFun g u x a b = 0
  simpa only [hessTensorAt_apply, zero_apply] using hz

omit [T2Space M] in
/-- Each point of the chart lies on a local unit-gradient trajectory with
the exact signed translation law throughout an open interval about zero. -/
theorem closedLine_exists_local_signed_translation (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hunit : ∀ x, normGradSqFun g u x = 1)
    (p : M) : ∃ (γ : ℝ → M) (a b : ℝ), 0 ∈ Ioo a b ∧ γ 0 = p ∧
      IsMIntegralCurveOn γ (gradientFun g u) (Ioo a b) ∧
      ∀ t ∈ Ioo a b, u (γ t) = u p + t := by
  obtain ⟨γ, hγ, hflow⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (I := I) (v := gradientFun g u) 0 ((gradientFun_contMDiffAt g (hu p)).of_le (by simp))
  obtain ⟨a,b,h0,hmem⟩ := mem_nhds_iff_exists_Ioo_subset.mp hflow
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => u (γ s)) 1 t := by
    have H := hmem ht
    have H' := hasDerivAt_comp_mfderiv_along I u γ t
      (hu.mdifferentiable (by simp) _) H.mdifferentiableAt
    apply H'.congr_deriv
    change mvfderiv I u (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1
    rw [H.mfderiv]
    change mvfderiv I u (γ t) ((1 : ℝ) • gradientFun g u (γ t)) = 1
    rw [one_smul]
    exact (inner_gradientFun g u (γ t) _).symm.trans (hunit (γ t))
  have hi (t : ℝ) : HasDerivAt (fun s => u p + s) 1 t := (hasDerivAt_id t).const_add _
  refine ⟨γ,a,b,h0,hγ,(fun t ht => (hmem ht).hasMFDerivWithinAt), ?_⟩
  exact fun t ht => isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t _ => (hi t).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv.trans (hi t).deriv.symm) h0 (by simp [hγ]) ht

end RicciFlow.VolumeDichotomy
