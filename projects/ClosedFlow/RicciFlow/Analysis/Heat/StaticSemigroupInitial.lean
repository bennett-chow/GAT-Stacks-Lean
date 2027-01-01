/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.StaticSemigroupSmoothing

/-!
# Continuity of the static heat evolution of smooth data up to the initial time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7,
static case. For smooth `φ` on a compact boundaryless manifold, the static heat evolution
`(r, x) ↦ ∫ φ dν_{x, s + r; s}`, equal to `φ x` at `r = 0`, is jointly continuous on
`[0, T] × M`.

The evolution is identified with DifferentialGeometry's spectral flow
`scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g φ))`, which is continuous on the
closed slab (`scalarHeatFlowTensor_smoothInitial_continuousOn_closed`). At `r = 0` both sides
are `φ` (`scalarHeatFlowTensor_zero_apply`). At `r > 0` the identification is
`integral_staticHeatKernel_eq_scalarHeatFlow` together with the equality of the two `L²`
representatives of `φ`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar smoothToLp smoothToLp_apply)
open DifferentialGeometry.Analysis.Spectral (scalar_eigen_tail)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

omit [NeZero (Module.finrank ℝ E)] in
/-- The two `L²` representatives of a smooth function agree. -/
theorem tensor00ScalarL2Equiv_symm_continuousToL2 (g : SmoothRiemannianMetric I M)
    (φ : SmoothScalar g) :
    (tensor00ScalarL2Equiv g).symm (continuousToL2 g φ.smooth.continuous) =
      SmoothCcTensor.toL2 (scalarCcLift g φ) := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  change continuousToL2 g φ.smooth.continuous =
    tensor00ToScalarL2 g (SmoothCcTensor.toL2 (scalarCcLift g φ))
  rw [tensor00ToScalarL2_toL2, scalar0ToLp_scalarCcLift, smoothToLp_apply]
  rfl

/-- **Continuity up to the initial time.** For smooth `φ`, the static heat evolution
`(r, x) ↦ ∫ φ dν_{x, s + r; s}` is continuous on `[0, T] × M`. -/
theorem continuousOn_integral_staticHeatKernel_Icc (g : SmoothRiemannianMetric I M) (s : ℝ)
    (φ : SmoothScalar g) (T : ℝ) :
    ContinuousOn (fun p : ℝ × M => ∫ y, φ.toFun y ∂staticHeatKernel g s (s + p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  have := borelSpace_borelOf M
  have hcont := scalarHeatFlowTensor_smoothInitial_continuousOn_closed g φ (scalar_eigen_tail g)
    (T := T)
  refine hcont.congr fun p hp => ?_
  rcases hp.1.1.eq_or_lt with h0 | hpos
  · rw [← h0, add_zero, staticHeatKernel_self, Kernel.id_apply, integral_dirac]
    change φ.toFun p.2 =
      scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g φ)) p.1 p.2
    rw [← h0, scalarHeatFlowTensor_zero_apply]
  · rw [integral_staticHeatKernel_eq_scalarHeatFlow g (by linarith) φ.smooth.continuous,
      add_sub_cancel_left, scalarHeatFlow, tensor00ScalarL2Equiv_symm_continuousToL2]

end RicciFlow.Analysis.Heat.SmoothKernel

end
