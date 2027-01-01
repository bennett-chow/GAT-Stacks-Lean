/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ThirdBounds
import RicciFlow.Analysis.Elliptic.SecondAxisLimit

/-! # One regular patch controls values, carriers and the complex matrix

Fix a single regular chart. Its image must contain a neighborhood
of the center. There is no size, rate or derivative bound shared
by all charts.
-/

open Real Filter Set
open scoped Topology ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} [TopologicalSpace Y] {d : ℕ}
  {C : RegularMassChart X Y d} {x : X} {V : ℕ → Y → ℝ} {u : Y → ℝ}
  {K : Set (Fin d → ℂ)}

/-- Pull back a scalar function from the compact space. -/
def chartValue (C : RegularMassChart X Y d) (x : X) (v : Y → ℝ) : (Fin d → ℂ) → ℝ :=
  (v ∘ C.inclusion) ∘ C.chart x

/-- Interior estimates and weak identification on one patch.
Smoothness of the representative is still required on the regular locus. -/
structure IsJetPatch (C : RegularMassChart X Y d) (x : X)
    (V : ℕ → Y → ℝ) (u : Y → ℝ) (K : Set (Fin d → ℂ)) : Prop where
  /-- The patch is compact in coordinates. -/
  compact : IsCompact K
  /-- Line segments stay in the patch. -/
  convex : Convex ℝ K
  /-- The origin lies strictly inside. -/
  inside : (0 : Fin d → ℂ) ∈ interior K
  /-- The chart covers a neighborhood in the compact space. -/
  covers : (C.inclusion ∘ C.chart x) '' K ∈ 𝓝 (C.inclusion x)
  /-- Smooth approximants at the center. -/
  smooth : ∀ j, ContDiffAt ℝ ∞ (C.chartValue x (V j)) 0
  /-- Smooth representative on the regular chart. -/
  regular : ∀ z ∈ K, ContDiffAt ℝ ∞ (C.chartValue x u) z
  /-- Local a priori estimates. -/
  bounds : ∃ B, ThirdBounds K (fun j => C.chartValue x (V j)) B
  /-- Convergence in measure for one full-support measure on this patch. -/
  weak : ∃ μ : Measure K, μ.IsOpenPosMeasure ∧
    TendstoInMeasure μ (fun j (z : K) => C.chartValue x (V j) z) atTop
      (fun z => C.chartValue x u z)

/-- Uniform convergence of chart values. The conclusion concerns
a single patch, including its boundary. -/
theorem IsJetPatch.values (p : C.IsJetPatch x V u K) :
    TendstoUniformlyOn (fun j => C.chartValue x (V j)) (C.chartValue x u) atTop K := by
  obtain ⟨_, b⟩ := p.bounds
  obtain ⟨μ, pos, h⟩ := p.weak
  exact b.uniform p.compact p.convex
    (fun z hz => (p.regular z hz).continuousAt.continuousWithinAt) h

/-- The same convergence holds on every carrier contained in the image.
Choosing a measurable inverse to the chart is unnecessary. -/
theorem IsJetPatch.carrier (p : C.IsJetPatch x V u K) {S : Set Y}
    (hs : S ⊆ (C.inclusion ∘ C.chart x) '' K) : TendstoUniformlyOn V u atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp p.values ε hε] with j hj y hy
  obtain ⟨z, hz, rfl⟩ := hs hy
  exact hj z hz

/-- Pointwise convergence at the center of the chosen chart. -/
theorem IsJetPatch.center (p : C.IsJetPatch x V u K) :
    Tendsto (fun j => V j (C.inclusion x)) atTop (𝓝 (u (C.inclusion x))) := by
  simpa only [chartValue, Function.comp_apply, C.centered] using
    p.values.tendsto_at (interior_subset p.inside)

/-- Approximate metrics can have varying background coefficients.
Only the potential part is differentiated. -/
noncomputable def jetMatrix (C : RegularMassChart X Y d) (x : X) (v : Y → ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A + chartLevi (C.chartValue x v) realAxis imagAxis

/-- Convergence to the actual spatial matrix in the regular
volume identity. No derivative convergence is assumed. -/
theorem IsJetPatch.metric (p : C.IsJetPatch x V u K)
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} (bg : Tendsto A atTop (𝓝 (C.background x))) :
    Tendsto (fun j => C.jetMatrix x (V j) (A j)) atTop
      (𝓝 (C.spatialMatrix (u ∘ C.inclusion) x)) := by
  obtain ⟨_, b⟩ := p.bounds
  have hh := b.second p.compact p.convex p.values p.inside
  have H := (continuous_matrixOfSecond (realAxis (n := d)) imagAxis).continuousAt.tendsto.comp hh
  have g := bg.add H
  change Tendsto (fun j => A j + chartLevi (C.chartValue x (V j)) realAxis imagAxis) atTop
    (𝓝 (C.background x + chartLevi (C.chartValue x u) realAxis imagAxis))
  simp only [chartLevi_eq_second (p.regular 0 (interior_subset p.inside)),
    chartLevi_eq_second (p.smooth _)]
  exact g

end MeasureTheory.RegularMassChart
