/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelContract
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelMass
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion

/-! # Exact equivalence of the zero-potential and original full kernel contracts -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Setting the actual scalar potential to zero recovers exactly the original
full kernel contract, including mass one derived from solution uniqueness.
No coefficient regularity, connectedness or construction assumption is added. -/
theorem evolvingPotentialKernel_zero_iff
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (K : KernelFunction M) :
    IsEvolvingPotentialKernel g (fun _ _ => 0) a b K ↔ IsEvolvingHeatKernel g a b K := by
  constructor
  · intro hK
    have hc := (potentialKernelCore_zero_iff g a b K).mp hK.toIsClassicalPotentialKernelCore
    refine ⟨hK.smooth, hK.positive, hc.forward, ?_, hc.integrableEarlier, hc.integrableLater,
      hc.mass, hc.composition, hc.solvesContinuousData, hc.uniqueContinuousData,
      hK.smoothPositiveTimeData, hc.uniformInitial, hK.smoothInitial, hK.weakEarlier, hK.weakLater⟩
    intro s t has hst htb x y
    simpa only [zero_mul, add_zero] using hK.adjoint s t has hst htb x y
  · intro hK
    refine ⟨(potentialKernelCore_zero_iff g a b K).mpr hK.classicalCore,
      hK.smooth, hK.positive, ?_, hK.smoothPositiveTimeData, hK.smoothInitial,
      hK.weakEarlier, hK.weakLater⟩
    intro s t has hst htb x y
    simpa only [zero_mul, add_zero] using hK.adjoint s t has hst htb x y

end RicciFlow.Analysis.Heat.Evolving
