/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.IntrinsicFamilyContinuity
import RicciFlow.Geometry.Metric.Family.TensorNormContinuity

/-! # Joint continuity of the actual intrinsic Hessian square -/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Joint metric and scalar regularity give continuity of the intrinsic
Hessian square on any unique-differentiability time set. No compactness
or evolution equation is needed. -/
theorem hessTensorAt_normSq_family_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hgm : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × M => normSq0S (g z.1) z.2 2
      (hessTensorAt (g z.1) (u z.1) z.2)) (J ×ˢ univ) :=
  continuousOn_normSq0S_family g (fun t x => hessTensorAt (g t) (u t) x) hgm
    (hessTensorAt_family_continuousOn g hJ hg u hu)

end DifferentialGeometry.Geometry.Operator
