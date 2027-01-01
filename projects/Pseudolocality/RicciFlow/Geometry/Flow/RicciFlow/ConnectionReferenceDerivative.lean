/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.DifferenceTimeDerivative

/-! # Time derivatives of connection differences from any reference time -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- The actual connection variation formula holds relative to any fixed time.
The reference time need not lie in the regular time set. -/
theorem hasDerivAt_connection_difference_pairing_reference
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (a : ℝ) {s : ℝ} (hs : s ∈ D.regular) (x : M) (u w v : TangentSpace I x) :
    HasDerivAt
      (fun t => (S.base.metric a).inner x (CovariantDerivative.difference
        (LeviCivita (S.base.metric t)) (LeviCivita (S.base.metric a)) x u w) v)
      ((S.base.metric a).inner x (connectionVariationSpeed S s x u w) v) s := by
  have hs' : s - a ∈ (D.timeShift a).regular := by
    change s - a + a ∈ D.regular
    simpa only [sub_add_cancel] using hs
  have h := hasDerivWithinAt_connectionDifference_pairing (S.timeShift a)
    (isSolutionOn_timeShift hS a) (K := (D.timeShift a).carrier) (Subset.refl _) hs' x u w v
  have hn : (D.timeShift a).carrier ∈ 𝓝 (s - a) :=
    mem_of_superset ((D.timeShift a).regular_isOpen.mem_nhds hs') (D.timeShift a).regular_subset
  have hc := (h.hasDerivAt hn).comp s ((hasDerivAt_id s).sub_const a)
  have he : connectionVariationSpeed (S.timeShift a) (s - a) x u w =
      connectionVariationSpeed S s x u w := by
    change connectionVariationSpeed S (s - a + a) x u w = _
    rw [sub_add_cancel]
  rw [he] at hc
  simpa only [Function.comp_def, id_eq, SolutionOn.timeShift_base_metric,
    zero_add, sub_add_cancel, mul_one] using hc

end RicciFlow.Geometry.Flow
