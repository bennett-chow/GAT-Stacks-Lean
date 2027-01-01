/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence

/-!
# Reindexing the source of pointed convergence

The original source index map becomes part of the source sequence.
The actual partial diffeomorphisms and all three intrinsic metrics are
unchanged, and the new index map is the identity.
-/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

universe u uE uH

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {f : ℕ → ℕ}

namespace PointedRiemannianConvergenceMaps

/-- Regard the already selected source manifolds as the source sequence.
The actual maps, their domains and targets, and the pointed poles are unchanged. -/
def reindexSource (F : PointedRiemannianConvergenceMaps X P f) :
    PointedRiemannianConvergenceMaps (X.subseq f) P id where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [I.Boundaryless] in
/-- Reindexing source labels leaves the actual convergence domains unchanged. -/
@[simp] theorem reindexSource_source (F : PointedRiemannianConvergenceMaps X P f)
    (i : ℕ) : F.reindexSource.source i = F.source i := rfl

end PointedRiemannianConvergenceMaps

namespace MetricSourceData

/-- Preserve the actual limit, pullback and reference metrics under source
reindexing, including their differential identities. -/
def reindexSource {F : PointedRiemannianConvergenceMaps X P f}
    (i : ℕ) (D : MetricSourceData F i) : MetricSourceData F.reindexSource i where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := D.pullback_inner

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Intrinsic compact derivative norms are identical after source reindexing. -/
@[simp] theorem reindexSource_supOn {F : PointedRiemannianConvergenceMaps X P f}
    (i : ℕ) (D : MetricSourceData F i) (A : Set P.M) (p : ℕ) :
    (D.reindexSource i).derivNormSupOn A p = D.derivNormSupOn A p := rfl

end MetricSourceData

namespace MetricConvergenceData

/-- Reindex terminal metric convergence through the identical actual maps. -/
def reindexSource {F : PointedRiemannianConvergenceMaps X P f}
    (C : MetricConvergenceData F) : MetricConvergenceData F.reindexSource where
  domain i := (C.domain i).reindexSource i
  converges := by
    intro A hA p ε hε
    simpa only [PointedRiemannianConvergenceMaps.reindexSource_source,
      MetricSourceData.reindexSource_supOn] using C.converges A hA p ε hε

end MetricConvergenceData

end DifferentialGeometry.CheegerGromovCompactness
