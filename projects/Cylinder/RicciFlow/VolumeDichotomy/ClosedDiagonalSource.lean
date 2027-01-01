/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalModel

/-! # Closed source slabs with a fixed positive pole time

Recenter the source at the strict past time `time_i - h / scale_i`.
Then rescaled time `h` is the original source time `time_i`, and every finite
slab ending at `h` lies in the original smooth closed flow after a tail.
No positive future window at `time_i` or Type I assumption is used.
This constructs the geometric source flows; convergence to the specified model
and convergence of based kernel densities are separate producer obligations.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [SigmaCompactSpace N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]

/-- A finite closed rescaled slab ending at the fixed pole time `h`. -/
def closedPoleSlab (n : ℕ) (h : ℝ) (hh : 0 ≤ h) : RealTimeInterval :=
  RealTimeInterval.closed (-((n : ℝ) + 1)) h
    (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)

/-- Moving the rescaled origin into the past keeps the old pole time available. -/
def closedPoleSourceTime (B : ClosedBlowupSource (E := E) (N := N))
    (h : ℝ) (i : ℕ) : ℝ := B.time i - h / B.scale i

/-- All times of a chosen rescaled closed slab are strictly inside the original
source interval; in particular the new terminal pole has two-sided smooth time. -/
structure ClosedPoleSlabTail (B : ClosedBlowupSource (E := E) (N := N))
    (n : ℕ) (h : ℝ) (hh : 0 ≤ h) where
  offset : ℕ
  interior : ∀ i s, s ∈ (closedPoleSlab n h hh).carrier →
    closedPoleSourceTime B h (offset + i) + s / B.scale (offset + i) ∈ Ioo 0 B.T

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Divergence of the source scales supplies each positive-pole slab by
shifting the rescaled origin into the past of the original source pole. -/
theorem exists_closedPoleSlabTail (B : ClosedBlowupSource (E := E) (N := N))
    (n : ℕ) (h : ℝ) (hh : 0 ≤ h) : Nonempty (ClosedPoleSlabTail B n h hh) := by
  have hp := B.scale_limit.atTop_mul_pos B.T_pos B.time_limit
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hp.eventually_gt_atTop ((n : ℝ) + 1 + h))
  refine ⟨⟨j, ?_⟩⟩
  intro i s hs
  have hprod := hj (j + i) (Nat.le_add_right j i)
  have hscale := B.scale_pos (j + i)
  have hslo : -((n : ℝ) + 1) ≤ s := hs.1
  have hshi : s ≤ h := hs.2
  have hlo : -(B.time (j + i)) < (s - h) / B.scale (j + i) := by
    apply (lt_div_iff₀ hscale).mpr
    nlinarith
  have hhi : (s - h) / B.scale (j + i) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hshi) hscale.le
  dsimp only [closedPoleSourceTime]
  change 0 < B.time (j + i) - h / B.scale (j + i) + s / B.scale (j + i) ∧ _
  rw [show B.time (j + i) - h / B.scale (j + i) + s / B.scale (j + i) =
    B.time (j + i) + (s - h) / B.scale (j + i) by ring]
  exact ⟨by linarith, by linarith [(B.time_mem (j + i)).2]⟩

namespace ClosedPoleSlabTail
variable {B : ClosedBlowupSource (E := E) (N := N)} {n : ℕ} {h : ℝ} {hh : 0 ≤ h}

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The shifted origins are actual admissible source times. -/
theorem time_mem (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    closedPoleSourceTime B h (W.offset + i) ∈ Ico 0 B.T := by
  have hzero : (0 : ℝ) ∈ (closedPoleSlab n h hh).carrier :=
    ⟨by have hn := Nat.cast_nonneg (α := ℝ) n; linarith, hh⟩
  have hi := W.interior i 0 hzero
  simp only [zero_div, add_zero] at hi
  exact ⟨hi.1.le, hi.2⟩

/-- The actual metric family, before restricting its time domain. -/
def metric (W : ClosedPoleSlabTail B n h hh) (i : ℕ) (s : ℝ) :
    SmoothRiemannianMetric 𝓘(ℝ, E) N :=
  scaleMetric (B.scale (W.offset + i)) (B.scale_pos (W.offset + i))
    (B.flow.family.metric
      (closedPoleSourceTime B h (W.offset + i) + s / B.scale (W.offset + i)))

/-- The actual rescaled Ricci flows on the original closed source manifold. -/
def pointedSeq (W : ClosedPoleSlabTail B n h hh) : PointedFlowSeq (I := 𝓘(ℝ, E)) :=
  parabolicPointedFlowSeq B.flow B.isSolution
    (fun i => closedPoleSourceTime B h (W.offset + i)) (fun i => B.scale (W.offset + i))
    (fun i => B.scale_pos (W.offset + i)) W.time_mem
    (fun i s hs => ⟨(W.interior i s hs).1.le, (W.interior i s hs).2⟩)
    (fun i s hs => W.interior i s ⟨hs.1.le, hs.2.le⟩)
    (fun i => B.point (W.offset + i))

@[simp] theorem pointedSeq_interval (W : ClosedPoleSlabTail B n h hh) :
    W.pointedSeq.D = closedPoleSlab n h hh := rfl

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- The pole at the common rescaled time `h` is exactly the original source
pole time, not a time beyond the source's singularity interval. -/
@[simp] theorem source_time_at_pole (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    closedPoleSourceTime B h (W.offset + i) + h / B.scale (W.offset + i) =
      B.time (W.offset + i) := by
  dsimp only [closedPoleSourceTime]
  ring

/-- The unrestricted formula and the actual pointed flow have the same metric. -/
@[simp] theorem pointedSeq_metric (W : ClosedPoleSlabTail B n h hh) (i : ℕ) (s : ℝ) :
    letI : TopologicalSpace (W.pointedSeq.term i).M := (W.pointedSeq.term i).topology
    letI : ChartedSpace E (W.pointedSeq.term i).M := (W.pointedSeq.term i).charted
    letI : IsManifold 𝓘(ℝ, E) ∞ (W.pointedSeq.term i).M := (W.pointedSeq.term i).smooth
    (W.pointedSeq.term i).S.family.metric s = W.metric i s := rfl

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- At the common pole time the metric is the rescaled original source metric. -/
theorem metric_at_pole (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    W.metric i h = scaleMetric (B.scale (W.offset + i)) (B.scale_pos (W.offset + i))
      (B.flow.family.metric (B.time (W.offset + i))) := by
  unfold metric
  rw [W.source_time_at_pole]

/-- Every flow in the constructed sequence has the original compact carrier. -/
theorem carrier_compact (W : ClosedPoleSlabTail B n h hh) (i : ℕ) :
    letI : TopologicalSpace (W.pointedSeq.term i).M := (W.pointedSeq.term i).topology
    IsCompact (univ : Set (W.pointedSeq.term i).M) := B.closed

end ClosedPoleSlabTail
end RicciFlow.VolumeDichotomy
