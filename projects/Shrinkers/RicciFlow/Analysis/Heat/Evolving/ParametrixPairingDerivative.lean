/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingDerivative
import RicciFlow.Analysis.Heat.Evolving.ParametrixPairingLimits

/-!
# The actual derivative in signed parametrix comparison

The evolving-volume heat-adjoint pairing yields the actual residual integral.
The adjoint volume-rate term cancels the moving measure term. All hypotheses
are the original local metric and kernel contracts in a general normed model.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
/-- The original forward residual of a smooth candidate is jointly continuous
at every interior positive time gap under the original local metric hypothesis. -/
theorem continuousOn_forwardResidual_of_kernelSmoothOn
    {g : ℝ → SmoothRiemannianMetric I M} {P : KernelFunction M} {a b s : ℝ}
    (hP : KernelSmoothOn (I := I) P a b) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (y : M) :
    ContinuousOn (fun q : ℝ × M => forwardResidual g P b q.2 q.1 y s)
      (Ioo s b ×ˢ univ) := by
  exact continuousOn_fixedPoleResidual (u := fun r z => P z r y s)
    (hP.contMDiffOn_fixed_earlier_pole has y) hg has

/-- The actual moving-volume pairing has derivative equal to the heat kernel
paired with the original signed residual. No approximate identity or residual
estimate is assumed for this interior differential identity. -/
theorem kernel_parametrix_pairing_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K P : KernelFunction M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : IsEvolvingHeatKernel g a b K) (hP : KernelSmoothOn (I := I) P a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t) (x y : M) :
    HasDerivAt (fun q => ∫ z, K x t z q * P z q y s ∂sliceVolume g q)
      (∫ z, K x t z r * forwardResidual g P b z r y s ∂sliceVolume g r) r := by
  exact fixedPole_pairing_hasDerivAt (u := fun r z => P z r y s) hg hK
    (hP.contMDiffOn_fixed_earlier_pole has y) has htb hr x

/-- The actual residual pairing is continuous on the open integration interval;
this supplies measurability for the subsequent numerical remainder estimate. -/
theorem kernel_parametrix_residual_pairing_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K P : KernelFunction M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hK : KernelSmoothOn (I := I) K a b) (hP : KernelSmoothOn (I := I) P a b)
    (has : a ≤ s) (htb : t ≤ b) (x y : M) :
    ContinuousOn (fun r => ∫ z, K x t z r * forwardResidual g P b z r y s ∂sliceVolume g r)
      (Ioo s t) := by
  exact fixedPole_residual_pairing_continuousOn (u := fun r z => P z r y s) hg hK
    (hP.contMDiffOn_fixed_earlier_pole has y) has htb x

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
