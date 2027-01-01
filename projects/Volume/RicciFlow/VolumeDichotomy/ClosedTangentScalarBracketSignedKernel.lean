/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedKernelLocalIsometries
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # Entropy calibration preserves signed kernel transport

This identity concerns the pole-motion parameter on a fixed earlier slice.
It preserves the literal kernel and its transport sign under subtraction of
the source entropy constant. It does not identify pole motion with physical
time or assert global kernel preservation by a shrinking soliton.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Entropy calibration leaves the actual signed kernel transport equation,
including its continuity and spatial smoothness requirements, unchanged. -/
theorem closedLine_kernel_transport_sub_entropy_iff {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ)
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (W : ℝ) (J : Set ℝ) (k : ℝ → M → ℝ) :
    ClosedLineKernelTransport g (fun x => u x - W) J k ↔
      ClosedLineKernelTransport g u J k := by
  have hgrad : gradientFun g (fun x => u x - W) = gradientFun g u := by
    funext x
    rw [gradientFun_sub g (hu.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      gradientFun_const, sub_zero]
  simp only [ClosedLineKernelTransport, hgrad]

end RicciFlow.VolumeDichotomy
