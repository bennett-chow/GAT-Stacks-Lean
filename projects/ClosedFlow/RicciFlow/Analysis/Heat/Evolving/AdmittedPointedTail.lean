/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedSubsequence
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-!
# An admitted tail of the same pointed source flows and kernels

An actual eventual time-domain admission supplies a finite tail for any
fixed closed slab. The retained sources, kernels, terminal poles and
pointed maps are original ones at index `L.subseq (i + N)`.
No source is extended to an earlier time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology

universe u uE uH

namespace RicciFlow.Analysis.Heat.Evolving

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Eventual admission of a fixed closed slab gives a retained source
sequence on which the actual Ricci equation and the same full kernel hold
at every index. The reindexed geometric limit has identity index map,
the original limiting flow, and the original pointed maps shifted by N. -/
theorem exists_admitted_pointed_tail
    (X : PointedRiemannianSeq.{u, uE, uH} I) [∀ i, CompactSpace (X.obj i).M]
    (D : ℕ → RealTimeInterval)
    (S : ∀ i, SolutionOn (I := I) (M := (X.obj i).M) (D i))
    (hS : ∀ i, IsSolutionOn (S i))
    {T : ℝ} {hT : 0 < T}
    (L : ClosedPointedFlowLimit X (fun i => (S i).base.metric) T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
    (hwindow : ∀ᶠ i in atTop,
      Icc (-T) 0 ⊆ (D i).carrier ∧ Ioo (-T) 0 ⊆ (D i).regular) :
    ∃ N : ℕ,
      (∀ i, Icc (-T) 0 ⊆ (D (L.subseq (i + N))).carrier ∧
        Ioo (-T) 0 ⊆ (D (L.subseq (i + N))).regular) ∧
      (∀ i, IsSolutionOn ({ base.metric := (S (L.subseq (i + N))).base.metric } :
        SolutionOn (I := I) (M := (X.obj (L.subseq (i + N))).M)
          (RealTimeInterval.closed (-T) 0 (by linarith)))) ∧
      (∀ i, IsEvolvingHeatKernel (S (L.subseq (i + N))).base.metric (-T) 0
        (K (L.subseq (i + N)))) ∧
      (L.reindexTail N).subseq = id ∧
      (∀ i (x : L.space.M),
        (L.reindexTail N).maps.map i x = L.maps.map (i + N) x) ∧
      (L.reindexTail N).flow = L.flow := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hwindow
  have hadmit (i : ℕ) := hN (L.subseq (i + N)) (L.le_reindexTail_index N i)
  refine ⟨N, hadmit, ?_, ?_, rfl, fun _ _ => rfl, rfl⟩
  · intro i
    exact isSolutionOn_timeRestrict (hS (L.subseq (i + N)))
      (hadmit i).1 (hadmit i).2
  · intro i
    exact hK (L.subseq (i + N)) (-T) 0 (neg_neg_of_pos hT) (hadmit i).1

omit [NeZero (Module.finrank ℝ E)] in
/-- Actual Ricci flows with smooth endpoint extensions produce an admitted
tail retaining that stronger closed-slab contract. The pinned solution
interface is derived only after restriction to the nondegenerate slab;
no unique-differentiability assumption is made on an early source time set. -/
theorem exists_admitted_pointed_tail_of_isRicciFlowOn
    (X : PointedRiemannianSeq.{u, uE, uH} I) [∀ i, CompactSpace (X.obj i).M]
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (J : ℕ → Set ℝ) (hg : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (J i))
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    (hwindow : ∀ᶠ i in atTop, Icc (-T) 0 ⊆ J i) :
    ∃ N : ℕ,
      (∀ i, Icc (-T) 0 ⊆ J (L.subseq (i + N))) ∧
      (∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
        (g (L.subseq (i + N))) (Icc (-T) 0)) ∧
      (∀ i, IsSolutionOn ({ base.metric := g (L.subseq (i + N)) } :
        SolutionOn (I := I) (M := (X.obj (L.subseq (i + N))).M)
          (RealTimeInterval.closed (-T) 0 (by linarith)))) ∧
      (∀ i, IsEvolvingHeatKernel (g (L.subseq (i + N))) (-T) 0
        (K (L.subseq (i + N)))) ∧
      (L.reindexTail N).subseq = id ∧
      (∀ i (x : L.space.M),
        (L.reindexTail N).maps.map i x = L.maps.map (i + N) x) ∧
      (L.reindexTail N).flow = L.flow := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hwindow
  have hadmit (i : ℕ) := hN (L.subseq (i + N)) (L.le_reindexTail_index N i)
  have hflow (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (g (L.subseq (i + N))) (Icc (-T) 0) :=
    (hg (L.subseq (i + N))).mono (hadmit i)
  refine ⟨N, hadmit, hflow, ?_, ?_, rfl, fun _ _ => rfl, rfl⟩
  · exact fun i => (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  · exact fun i => hK (L.subseq (i + N)) (-T) 0 (neg_neg_of_pos hT) (hadmit i)

end RicciFlow.Analysis.Heat.Evolving
