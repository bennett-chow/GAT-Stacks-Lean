/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskAtlas
import RicciFlow.Analysis.Elliptic.MomentCover

/-! # The patch requirements of the regularization proof from disk data -/

open Filter Set Metric Topology
open scoped ContDiff

namespace Real

variable {Y I A V : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smaller patch O lies in a larger coordinate region L. On the
overlap, shifts are ordinary translations. The scale primitive has
a pointwise lower Levi estimate. No moment inequalities are fields. -/
structure DiskPatch (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → LeviMean Y) (center : A → Y) (chart : A → V → Y)
    (U core K O : Set Y) : Prop where
  open_core : IsOpen core
  core_sub : core ⊆ O
  closed : IsClosed K
  sub : K ⊆ O
  interior : IsOpen O
  compact : IsCompact (closure O)
  regular : closure O ⊆ U
  coordinates : ∃ (L : Set Y) (z : Y → E) (T : Y → E → Y) (a b : Y → ℝ)
      (J : E →L[ℝ] E) (β : E → ℝ) (B : ℝ),
    (∀ x ∈ closure O, L ∈ 𝓝 x) ∧ IsClosedEmbedding (fun y : L => z y) ∧
    (∀ x ∈ closure O, Tendsto (fun p : Y × E => T p.1 p.2) (𝓝 (x, 0)) (𝓝 x)) ∧
    (∀ t : E, ContinuousOn (fun y => T y t) {y | y ∈ O ∧ T y t ∈ L}) ∧
    (∀ y ∈ O, ∀ t, T y t ∈ L → z (T y t) = z y - t) ∧
    ContinuousOn a L ∧ ContinuousOn b L ∧
    (∀ i, (D i).carrier ⊆ L → (D i).Represents a b) ∧
    (∀ y ∈ O, ∀ i, center i = y → ContDiffAt ℝ ∞ (z ∘ chart i) 0) ∧
    (∀ y ∈ O, SmoothInCharts center chart y a) ∧
    (∀ y ∈ O, SmoothInCharts center chart y b) ∧
    (∀ v, J (J v) = -v) ∧ RegistersDisks D J z O L ∧ 0 ≤ B ∧
    ControlsLeviScale J β (z '' L) B ∧ EqOn b (β ∘ z) L ∧
    ∃ (p : E) (r R : ℝ), 0 < r ∧ r < R ∧ (∀ y ∈ core, z y ∈ closedBall p r) ∧
      ∀ y ∈ O, y ∉ K → R ≤ dist (z y) p

/-- Chart data with locally finite supports along the regular locus. -/
def HasDiskCover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → LeviMean Y) (center : A → Y) (chart : A → V → Y) (U : Set Y) : Prop :=
  ∃ core K O : ℕ → Set Y, (∀ x ∈ U, ∃ i, x ∈ core i) ∧
    (∀ x ∈ U, ∃ i, ∀ᶠ z in 𝓝 x, ∀ j ≥ i, z ∉ K j) ∧
    ∀ i, DiskPatch E D center chart U (core i) (K i) (O i)

variable [T2Space Y] [BorelSpace Y] {D : I → LeviMean Y}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {center : A → Y} {chart : A → V → Y} {U core K O : Set Y}

/-- The very disks giving the two moment bounds also supply the shifted tests. -/
theorem DiskPatch.moments (p : DiskPatch E D center chart U core K O) :
    HasMomentPatch E D center chart U core K O := by
  obtain ⟨L, z, T, a, b, J, β, B, larger, coord, move, cont, shift,
    ca, cb, rep, sz, sa, sb, sq, disks, pos, control, value, radii⟩ := p.coordinates
  have chartData : IsMeanChart D O U L z T a b :=
    ⟨p.interior, p.compact, p.regular, larger, coord, move, disks.translations cont shift,
      ca, cb, rep⟩
  refine ⟨p.open_core, p.core_sub, p.closed, p.sub, L, z, T, a, b, chartData, sz, sa, sb,
    ⟨B, pos, ?_⟩, radii⟩
  intro i hi
  have sub := hi.trans (subset_closure.trans chartData.subset)
  exact (disks.lift i hi).moments sq (chartData.continuous.mono sub) control sub (rep i sub) value

/-- A coordinate cover can now be used directly for smoothing and
for the separating perturbations in the mass comparison argument. -/
theorem HasDiskCover.moments (h : HasDiskCover E D center chart U) :
    HasMomentCover E D center chart U := by
  obtain ⟨core, K, O, cover, tail, patch⟩ := h
  exact ⟨core, K, O, cover, tail, fun i => (patch i).moments⟩

end Real
