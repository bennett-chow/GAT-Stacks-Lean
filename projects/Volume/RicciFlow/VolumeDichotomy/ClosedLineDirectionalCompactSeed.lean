/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed
import RicciFlow.Geometry.Operator.Gradient.Support

/-! # A compact directional derivative on the actual earlier comparison map -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]

/-- Differentiating a compact seed after zero extension agrees on the entire
closed source with extending its pulled-back directional derivative. The
original compact support contains the support of every such chart derivative. -/
theorem closedLine_directional_derivative_of_extended_compact_seed
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) (e : M → N)
    (he : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e) (hin : Injective e)
    (y : N → ℝ) (hy : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ y) (a : M → ℝ)
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ a) (hC : HasCompactSupport a) :
    let g' := localPullMetric g e he
    let D (x : M) := g'.inner x (gradientFun g' (y ∘ e) x) (gradientFun g' a x)
    (fun z => g.inner z (gradientFun g y z) (gradientFun g (e.extend a 0) z)) = e.extend D 0 ∧
      ∀ x ∉ tsupport a, D x = 0 := by
  intro g' D
  let f := e.extend a 0
  have hf := closedLine_compact_chart_seed_smooth e he hin ha hC
  refine ⟨?_, fun x hx => ?_⟩
  · funext z
    by_cases h : z ∈ range e
    · obtain ⟨x, rfl⟩ := h
      rw [hin.extend_apply]
      change g.inner (e x) (gradientFun g y (e x)) (gradientFun g f (e x)) =
        g'.inner x (gradientFun g' (y ∘ e) x) (gradientFun g' a x)
      rw [← show f ∘ e = a from funext (hin.extend_apply a 0)]
      rw [gradientFun_localPull g e he y x (hy.mdifferentiableAt (by simp)),
        gradientFun_localPull g e he f x (hf.mdifferentiableAt (by simp)), localPullMetric_inner]
      rw [← he.mfderivToContinuousLinearEquiv_coe (by simp)]
      simp
    · have hout : z ∉ tsupport f := by
        rw [show tsupport f = e '' tsupport a from
          hC.tsupport_extend_zero he.contMDiff.continuous hin]
        exact fun h' => h (image_subset_range _ _ h')
      rw [extend_apply' _ _ _ h,
        RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g hout, map_zero,
        Pi.zero_apply]
  · change g'.inner x _ (gradientFun g' a x) = 0
    rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g' hx, map_zero]

end RicciFlow.VolumeDichotomy
