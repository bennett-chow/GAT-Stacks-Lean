/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import RicciFlow.Geometry.Compactness.Pointed.SourceReindex

/-!
# Subsequences and source tails of the same closed pointed limit

These constructions retain the given limit flow and actual pointed maps.
They select no new geometric limit and assert no extension of source flows
outside their genuine time domains.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

universe u uE uH

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
  {T : ℝ} {hT : 0 < T}

/-- Pass to a further strict subsequence of the same actual geometric
convergence. The domain exhaustion, limit flow and time slab are retained. -/
def compSubseq (L : ClosedPointedFlowLimit X g T hT) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) : ClosedPointedFlowLimit X g T hT where
  subseq := L.subseq ∘ φ
  strictMono := L.strictMono.comp hφ
  space := L.space
  maps := L.maps.compSubseq φ hφ
  metricConvergence := L.metricConvergence.compSubseq φ hφ
  canonical := by
    intro i
    change MetricSourceData.compSubseq φ hφ i (L.metricConvergence.domain (φ i)) = _
    rw [L.canonical]
    rfl
  complete := L.complete
  connected := L.connected
  captures := fun R hR => hφ.tendsto_atTop.eventually (L.captures R hR)
  domain := L.domain
  tail := L.tail
  domain_eq_ball := L.domain_eq_ball
  monotone := L.monotone
  covers := L.covers
  in_source := fun k i hi => L.in_source k (φ i) (hi.trans (hφ.id_le i))
  localMap := fun k i hi => L.localMap k (φ i) (hi.trans (hφ.id_le i))
  localDiffeomorph := fun k i hi =>
    L.localDiffeomorph k (φ i) (hi.trans (hφ.id_le i))
  localMap_eq := fun k i hi z => L.localMap_eq k (φ i) (hi.trans (hφ.id_le i)) z
  flow := L.flow
  terminal := L.terminal
  solution := L.solution
  slice_complete := L.slice_complete
  converges := by
    intro k A hA p ε hε
    obtain ⟨i0, hi0⟩ := L.converges k A hA p ε hε
    refine ⟨max i0 (L.tail k), fun i hi => ?_⟩
    obtain ⟨hki, hb⟩ := hi0 (φ i) (((le_max_left _ _).trans hi).trans (hφ.id_le i))
    exact ⟨(le_max_right _ _).trans hi, hb⟩

/-- Treat the selected original sources as a new sequence with identity
index map. All actual metrics, maps and limit witnesses stay unchanged. -/
def reindexSource (L : ClosedPointedFlowLimit X g T hT) :
    ClosedPointedFlowLimit (X.subseq L.subseq) (fun i => g (L.subseq i)) T hT where
  subseq := id
  strictMono := strictMono_id
  space := L.space
  maps := L.maps.reindexSource
  metricConvergence := L.metricConvergence.reindexSource
  canonical := by
    intro i
    change MetricSourceData.reindexSource i (L.metricConvergence.domain i) = _
    rw [L.canonical]
    rfl
  complete := L.complete
  connected := L.connected
  captures := L.captures
  domain := L.domain
  tail := L.tail
  domain_eq_ball := L.domain_eq_ball
  monotone := L.monotone
  covers := L.covers
  in_source := L.in_source
  localMap := L.localMap
  localDiffeomorph := L.localDiffeomorph
  localMap_eq := L.localMap_eq
  flow := L.flow
  terminal := L.terminal
  solution := L.solution
  slice_complete := L.slice_complete
  converges := L.converges

/-- Drop a finite prefix of the given convergence and regard the retained
sources as the new source sequence. Source time admission is a separate fact. -/
def reindexTail (L : ClosedPointedFlowLimit X g T hT) (N : ℕ) :
    ClosedPointedFlowLimit (X.subseq (fun i => L.subseq (i + N)))
      (fun i => g (L.subseq (i + N))) T hT :=
  (L.compSubseq (fun i => i + N) (fun _ _ hij => Nat.add_lt_add_right hij N)).reindexSource

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A tail chosen beyond an original source threshold keeps every retained
index beyond that threshold, including the first retained source. -/
theorem le_reindexTail_index (L : ClosedPointedFlowLimit X g T hT) (N i : ℕ) :
    N ≤ L.subseq (i + N) :=
  (Nat.le_add_left N i).trans (L.strictMono.id_le (i + N))

end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
