/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDiagonalSource
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Ordinary closed-source Ricci flows supply native super Ricci flows

Every chosen closed pole slab lies strictly inside the regular time domain of
the actual rescaled source solution. The native smooth Ricci and super Ricci
flow predicates, including endpoint-safe derivatives, follow from that fact.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- An actual solution supplies the native Ricci-flow contract on every closed
slab strictly contained in its regular domain. No endpoint extension is assumed. -/
theorem nativeRicciFlowOn_of_solutionOn_regular_subset {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hsub : Icc a b ⊆ D.regular) :
    RicciFlow.Geometry.IsRicciFlowOn S.family.metric (Icc a b) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  refine ⟨?_, ?_⟩
  · intro c hc d hd _
    apply MetricFamilyLocallySmoothOn.of_contMDiffOn
      (hS.smoothMetric.metricCLMSection_contMDiffOn Subset.rfl)
    apply (D.regular_isOpen.prod isOpen_univ).mem_nhdsSet.mpr
    apply Set.prod_mono _ Subset.rfl
    exact (Icc_subset_Icc hc.1 hd.2).trans hsub
  · intro t ht x v w
    have hd := metricDerivAt S hS ⟨t, hsub ht⟩ x v w
    simpa only [SolutionOn.ricciAt, SolutionOn.family, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hd.hasDerivWithinAt (s := Icc a b)

namespace ClosedPoleSlabTail
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ} {h : ℝ} {hh : 0 ≤ h}

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The actual closed-source rescalings satisfy the native smooth Ricci-flow
contract through the positive terminal pole time. -/
theorem nativeRicciFlowOn (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    RicciFlow.Geometry.IsRicciFlowOn (W.metric i) (Icc (-((n : ℝ) + 1)) h) := by
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  exact nativeRicciFlowOn_of_solutionOn_regular_subset
    (parabolicSolution B.flow (closedPoleSourceTime B h (W.offset + i))
      (B.scale (W.offset + i)) (B.scale_pos (W.offset + i)) (W.time_mem i))
    (parabolicSolution_isSolutionOn B.flow B.isSolution
      (closedPoleSourceTime B h (W.offset + i))
      (B.scale (W.offset + i)) (B.scale_pos (W.offset + i)) (W.time_mem i))
    (W.interior i)

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The native super Ricci-flow hypothesis for closed-source compactness is a
consequence of the ordinary Ricci-flow equation of the same actual source. -/
theorem nativeSuperRicciFlowOn (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    RicciFlow.Geometry.IsSuperRicciFlowOn (W.metric i) (Icc (-((n : ℝ) + 1)) h) :=
  (W.nativeRicciFlowOn i).isSuperRicciFlowOn

end ClosedPoleSlabTail
end RicciFlow.VolumeDichotomy
