/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.InterpolatedMean
import RicciFlow.Analysis.Elliptic.MomentCover

/-! # The same smoothing patches work on every intermediate background -/

open Set Filter
open scoped ContDiff

namespace Real

variable {Y I J A : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [OpensMeasurableSpace Y] {D : I → LeviMean Y}
  {E : Type*} [NormedAddCommGroup E] {O L U : Set Y} {z : Y → E}
  {T : Y → E → Y} {a b : Y → ℝ}

/-- Translation uses only the underlying probability tests. -/
theorem IsMeanChart.interpolate (h : IsMeanChart D O U L z T a b) (t : ℝ) :
    IsMeanChart (fun i => (D i).interpolate t) O U L z T (fun y => (1 - t) * a y + t * b y) b := by
  refine ⟨h.interior, h.compact, h.regular, h.larger, h.coord, h.shift, ⟨h.disks.move⟩,
    (continuousOn_const.mul h.cont₁).add (continuousOn_const.mul h.cont₂), h.cont₂, ?_⟩
  exact fun i hi => (h.primitive i hi).interpolate (h.cont₁.mono hi) (h.cont₂.mono hi) t

variable [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {center : J → Y} {chart : J → A → Y} {core K : Set Y}

/-- The moment estimates use the same scale, so their constants remain
valid even as t goes to zero. -/
theorem HasMomentPatch.interpolate (h : HasMomentPatch E D center chart U core K O) (t : ℝ) :
    HasMomentPatch E (fun i => (D i).interpolate t) center chart U core K O := by
  obtain ⟨L, z, T, a, b, geom, sz, sa, sb, moments, balls⟩ := h.coordinates
  refine ⟨h.open_core, h.core_sub, h.closed, h.sub, L, z, T, _, b, geom.interpolate t,
    sz, ?_, sb, moments, balls⟩
  intro y hy j hj
  exact (contDiffAt_const.mul (sa y hy j hj)).add (contDiffAt_const.mul (sb y hy j hj))

/-- Keep the same cores, supports, coordinate neighborhoods and order
of replacement on every interpolated class. -/
theorem HasMomentCover.interpolate (h : HasMomentCover E D center chart U) (t : ℝ) :
    HasMomentCover E (fun i => (D i).interpolate t) center chart U := by
  obtain ⟨core, K, O, cover, tail, patch⟩ := h
  exact ⟨core, K, O, cover, tail, fun i => (patch i).interpolate t⟩

end Real
