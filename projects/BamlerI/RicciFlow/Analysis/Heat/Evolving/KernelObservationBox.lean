/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.EventualCoreJointBounds

/-! # Separated closed observation boxes for one original kernel sequence -/
noncomputable section
open Set Metric Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A fixed relatively compact core with two buffered chart balls and separated
time windows. Both outer time faces are always the original slab endpoints. -/
structure KernelObservationBox (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (a b : ℝ) where
  /-- The fixed relatively compact original observation core. -/
  source : TopologicalSpace.Opens M
  compactClosure : IsCompact (closure (source : Set M))
  /-- The center of the later-variable chart on the core. -/
  laterChart : source
  /-- The center of the earlier-variable chart on the core. -/
  earlierChart : source
  /-- The center of the earlier Euclidean observation ball. -/
  earlierCenter : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  /-- The center of the later Euclidean observation ball. -/
  laterCenter : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  /-- The positive inner observation radius in the earlier chart. -/
  earlierRadius : ℝ
  /-- The buffered earlier chart radius used for local estimates. -/
  earlierOuterRadius : ℝ
  /-- The positive inner observation radius in the later chart. -/
  laterRadius : ℝ
  /-- The buffered later chart radius used for local estimates. -/
  laterOuterRadius : ℝ
  earlierRadius_pos : 0 < earlierRadius
  earlierRadius_lt : earlierRadius < earlierOuterRadius
  earlierOuterRadius_le_one : earlierOuterRadius ≤ 1
  laterRadius_pos : 0 < laterRadius
  laterRadius_lt : laterRadius < laterOuterRadius
  earlierBall : closedBall earlierCenter earlierOuterRadius ⊆
    (toEuclidean (E := E)).symm ⁻¹' (extChartAt I earlierChart).target
  laterBall : closedBall laterCenter laterOuterRadius ⊆
    (toEuclidean (E := E)).symm ⁻¹' (extChartAt I laterChart).target
  /-- The upper original earlier-time observation cutoff. -/
  earlier : ℝ
  /-- The upper earlier-time cutoff for the larger estimate domain. -/
  earlierBuffer : ℝ
  /-- The lower later-time cutoff for the larger estimate domain. -/
  laterBuffer : ℝ
  /-- The lower original later-time observation cutoff. -/
  later : ℝ
  a_lt_earlier : a < earlier
  earlier_lt_buffer : earlier < earlierBuffer
  buffers_separated : earlierBuffer < laterBuffer
  buffer_lt_later : laterBuffer < later
  later_lt_b : later < b

variable {I} {a b : ℝ}
namespace KernelObservationBox

/-- The fixed full within-derivative domain in the two chart pairs. -/
def derivativeDomain (B : KernelObservationBox I M a b) :
    Set ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
  (Icc B.later b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I B.laterChart).target)) ×ˢ
    (Icc (-B.earlier) (-a) ×ˢ
      ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I B.earlierChart).target))

/-- The compact observation box, with both original outer time faces. -/
def observationSet (B : KernelObservationBox I M a b) :
    Set ((ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
  (Icc B.later b ×ˢ closedBall B.laterCenter B.laterRadius) ×ˢ
    (Icc (-B.earlier) (-a) ×ˢ closedBall B.earlierCenter B.earlierRadius)

/-- Actual original spacetime points represented by the two core charts. The
earlier coordinate is reversed, exactly as in the core kernel estimates. -/
def pointMap (B : KernelObservationBox I M a b)
    (w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
      (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) : (ℝ × M) × (ℝ × M) :=
  ((w.1.1, ((extChartAt I B.laterChart).symm
    ((toEuclidean (E := E)).symm w.1.2)).val),
   (-w.2.1, ((extChartAt I B.earlierChart).symm
    ((toEuclidean (E := E)).symm w.2.2)).val))

end KernelObservationBox
end RicciFlow.Analysis.Heat.Evolving
