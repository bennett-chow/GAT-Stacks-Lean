/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedCollarConvergence
import RicciFlow.Bamler.Regularity.CollarMomentConvergence
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# Uniform moments of actual kernels along a pointed flow limit

The geometric limit supplies collar convergence through its original maps.
Actual source Ricci flows supply endpoint regularity. The resulting second
moment uses the same supplied kernel and the actual metric at the source time,
uniformly over the original selected indices and the whole closed slab.
The limit remains a geometric input; no mass statement about a density limit
is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Regularity RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- Actual kernels on compact Ricci flows converging through the supplied
pointed limit have one source-metric second-moment bound for every selected
index and every time in the closed slab. No curvature, distance or moment
estimate is supplied. The terminal measure is the actual Dirac measure. -/
theorem exists_uniform_kernel_secondMoment_bound
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t (ht : t ∈ Icc (-T) 0),
      (∫ y, (riemannianEDistOf (g (L.subseq i) t)
        (X.obj (L.subseq i)).basepoint y).toReal ^ 2
        ∂(conjugateKernelProbability (g (L.subseq i)) (K (L.subseq i))
          (hK (L.subseq i)) ht.1 ht.2 le_rfl (X.obj (L.subseq i)).basepoint :
            Measure (X.obj (L.subseq i)).M)) ≤ C := by
  have hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))) := fun i =>
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  let Y := X.withFlow (fun i => ({ base.metric := g i } :
    SolutionOn (I := I) (M := (X.obj i).M)
      (RealTimeInterval.closed (-T) 0 (by linarith)))) hg
  let : ∀ i, CompactSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (CompactSpace (X.obj (L.subseq i)).M)
  let : ∀ i, PreconnectedSpace (Y.term (L.subseq i)).M :=
    fun i => inferInstanceAs (PreconnectedSpace (X.obj (L.subseq i)).M)
  let Φ := L.collarMaps hg
  let : ConnectedSpace L.space.M := L.connected
  have hG : tensor0SFamilyContinuousOnSet (I := I) (M := L.space.M) 2 (Icc (-T) 0)
      (fun t x => metricTensorField (L.flow t) x) :=
    L.solution.smoothMetric.metricTensor_cont
  obtain ⟨C, hC, hmoment⟩ :=
    exists_uniform_kernel_secondMoment_bound_of_collar_convergence
      Φ L.space.metric L.flow (L.sourceSpacetimeConvergence hg)
      (neg_lt_zero.mpr hT) le_rfl le_rfl (Subset.refl _) (Subset.refl _)
      (fun i => (hflow (L.subseq i)).metric_local_extension) hG
      (fun i => K (L.subseq i)) (fun i => hK (L.subseq i))
      (isCompact_singleton (x := L.space.basepoint))
  refine ⟨C, hC, fun i t ht => ?_⟩
  have h := hmoment i t ht L.space.basepoint (mem_singleton _)
  have hp : Φ.map i L.space.basepoint = (X.obj (L.subseq i)).basepoint :=
    Φ.basepoint_map i
  rw [hp] at h
  exact h

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
