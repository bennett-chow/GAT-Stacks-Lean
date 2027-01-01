/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanCutoff
import RicciFlow.Analysis.Elliptic.ChartApproximation
import RicciFlow.Analysis.Elliptic.MeanCover

/-! # Local smoothing in a chart from primitives and moments -/

open Set Metric
open scoped ContDiff

namespace Real

variable {Y I J A : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The smaller closed ball covers the core. The exterior of the
support avoids the larger open ball. Both mean corrections have
smooth primitives, and the tests have controlled coordinate moments. -/
structure HasMomentPatch (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → LeviMean Y) (center : J → Y) (chart : J → A → Y)
    (U core K O : Set Y) : Prop where
  open_core : IsOpen core
  core_sub : core ⊆ O
  closed : IsClosed K
  sub : K ⊆ O
  coordinates : ∃ (L : Set Y) (z : Y → E) (T : Y → E → Y) (a b : Y → ℝ),
    IsMeanChart D O U L z T a b ∧
    (∀ y ∈ O, ∀ i, center i = y → ContDiffAt ℝ ∞ (z ∘ chart i) 0) ∧
    (∀ y ∈ O, SmoothInCharts center chart y a) ∧
    (∀ y ∈ O, SmoothInCharts center chart y b) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ i, (D i).carrier ⊆ O → (D i).HasMoments z B) ∧
    ∃ (p : E) (r R : ℝ), 0 < r ∧ r < R ∧ (∀ y ∈ core, z y ∈ closedBall p r) ∧
      ∀ y ∈ O, y ∉ K → R ≤ dist (z y) p

variable [T2Space Y] [OpensMeasurableSpace Y] {D : I → LeviMean Y}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {center : J → Y} {chart : J → A → Y} {U core K O : Set Y}

/-- Produce both the cutoff and the smooth approximations on the patch. -/
theorem HasMomentPatch.local_smoothing (h : HasMomentPatch E D center chart U core K O) :
    HasLocalSmoothing D (SmoothInCharts center chart) U core K O := by
  obtain ⟨L, z, T, a, b, geom, sz, sa, sb, ⟨B, hb, moments⟩, p, r, R, hr, gap, high, low⟩ :=
    h.coordinates
  have into : O ⊆ L := subset_closure.trans geom.subset
  refine ⟨geom.interior, h.open_core, h.core_sub, h.closed, h.sub,
    exists_mean_cutoff (geom.continuous.mono into) sz hb moments hr gap high low, ?_⟩
  intro u cu strict
  obtain ⟨c, hc, approx⟩ := geom.approximate cu strict
  refine ⟨c, hc, fun δ hd => ?_⟩
  obtain ⟨g, smooth, mean, err⟩ := approx δ hd
  refine ⟨fun y => g (z y) - a y + c * b y, ?_, ?_, mean, err⟩
  · exact (((smooth.continuous.comp_continuousOn geom.continuous).sub geom.cont₁).add
      (continuousOn_const.mul geom.cont₂)).mono into
  · exact fun y hy => IsMeanChart.smooth_correction c (sz y hy) (sa y hy) (sb y hy) smooth

omit [T2Space Y] [OpensMeasurableSpace Y] [FiniteDimensional ℝ E] in
/-- The support lies in the regular part by the nested chart condition. -/
theorem HasMomentPatch.regular (h : HasMomentPatch E D center chart U core K O) : K ⊆ U := by
  obtain ⟨_, _, _, _, _, geom, _⟩ := h.coordinates
  exact h.sub.trans (subset_closure.trans geom.regular)

end Real
