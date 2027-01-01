/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticDominatedSamples

/-! # Passing heat domination on a spatial carrier to the actual supports -/
open Set MeasureTheory
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section

private theorem closedEmbedding_of_common_ratio
    {X Z : Type*} [MetricSpace X] [MetricSpace Z] [CompleteSpace X] (f : X → Z)
    (c : ℝ≥0) (hc : 0 < c) (hf : ∀ x y, dist x y = (c : ℝ) * dist (f x) (f y)) :
    Topology.IsClosedEmbedding f := by
  have ha : AntilipschitzWith c f := AntilipschitzWith.of_le_mul_dist fun x y => (hf x y).le
  have hL : LipschitzWith c⁻¹ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hf, NNReal.coe_inv, inv_mul_cancel_left₀ (show (c : ℝ) ≠ 0 from ne_of_gt hc)]
  exact ha.isClosedEmbedding hL.uniformContinuous

/-- Two measurements of the same physical length scale, with domination of
the pushed probability measures, give an isometric inclusion between their
actual complete supports. No positivity of the heat density is imposed. -/
theorem exists_support_isometry_of_dominated_physical_rows
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z] [CompleteSpace X] [CompleteSpace Y]
    (f : X → Z) (g : Y → Z) (l : ℝ≥0) (hl : 0 < l)
    (hf : ∀ x y, dist x y = (l : ℝ) * dist (f x) (f y))
    (hg : ∀ x y, dist x y = (l : ℝ) * dist (g x) (g y))
    (μ : Measure X) (ν : Measure Y) (hfull : μ.support = univ) (C : ℝ≥0∞)
    (hdom : μ.map f ≤ C • ν.map g) :
    ∃ m : X → Y, Isometry m ∧ μ.map m ≤ C • ν ∧ ∀ x, g (m x) = f x := by
  classical
  have hcf := closedEmbedding_of_common_ratio f l hl hf
  have hcg := closedEmbedding_of_common_ratio g l hl hg
  let : μ.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr hfull
  have hx (x : X) : f x ∈ range g := by
    by_contra hn
    let U : Set Z := (range g)ᶜ
    have hU : IsOpen U := hcg.isClosed_range.isOpen_compl
    have hpos := (hU.preimage hcf.continuous).measure_pos μ (show (f ⁻¹' U).Nonempty from ⟨x,hn⟩)
    have H := hdom U
    rw [Measure.map_apply hcf.continuous.measurable hU.measurableSet, Measure.smul_apply,
      Measure.map_apply hcg.continuous.measurable hU.measurableSet] at H
    have hzero : g ⁻¹' U = ∅ := by ext y; simp [U]
    rw [hzero, measure_empty, smul_eq_mul, mul_zero] at H
    exact hpos.not_ge H
  choose m hm using hx
  have hmi : Isometry m := Isometry.of_dist_eq fun x y => by rw [hg, hm, hm, ← hf]
  refine ⟨m, hmi, ?_, hm⟩
  apply Measure.le_iff.mpr
  intro S hS
  have hme := hcg.measurableEmbedding
  have hE := hme.measurableSet_image.mpr hS
  have H := hdom (g '' S)
  have hpre : f ⁻¹' (g '' S) = m ⁻¹' S := by
    ext x
    change f x ∈ g '' S ↔ m x ∈ S
    rw [← hm x]
    exact hcg.injective.mem_set_image
  rw [Measure.map_apply hcf.continuous.measurable hE, hpre, Measure.smul_apply,
    hme.map_apply, hcg.injective.preimage_image] at H
  rw [Measure.map_apply hmi.continuous.measurable hS, Measure.smul_apply]
  exact H

end
end BryantBlueprint.SphericalEnd
