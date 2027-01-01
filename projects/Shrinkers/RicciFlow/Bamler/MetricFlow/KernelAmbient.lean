/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TransportGap
import RicciFlow.MeasureTheory.WassersteinOne.Space
import RicciFlow.Topology.EMetricSpace.FiniteComponent
import RicciFlow.Topology.MetricSpace.ApproximateAmalgamation
import Mathlib.Topology.MetricSpace.Thickening
/-! # Metric ambients from small kernel transport distortion
This proves the first existence assertion of journal Lemma 4.6. The actual
metric is constructed using approximate gluing in a finite Wasserstein component.
When all point-mass transport costs are infinite, a separate ordinary metric
sum handles the source's vacuous upper bound. The later integral-cost assertion
requires additional estimates and is not asserted here.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Construct an actual ambient metric using the finite Wasserstein component of a point mass. -/
theorem exists_kernel_ambient_of_finite (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) {W : Set (F.Slice t)} (hW : W.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap s t hst (y₁, y₂) ≤ δ)
    (x₀ : F.Slice s) (y₀ : F.Slice t)
    (hfinite : wassersteinOnePrimal (Measure.dirac x₀).toProbabilityMeasure
      (F.kernelProbability s t hst y₀) ≠ ∞) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (i : F.Slice s → Z) (j : F.Slice t → Z),
      Isometry i ∧ Isometry j ∧ ∀ x y, y ∈ W →
        ENNReal.ofReal (dist (i x) (j y)) ≤
          wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
            (F.kernelProbability s t hst y) + ENNReal.ofReal δ := by
  let κ := F.kernelProbability s t hst
  let P := EMetric.FiniteComponent
    (WassersteinOne.ofProbabilityMeasure (Measure.dirac x₀).toProbabilityMeasure)
  have hκ (y : F.Slice t) : wassersteinOnePrimal
      (Measure.dirac x₀).toProbabilityMeasure (κ y) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (wassersteinOnePrimal_triangle
      (Measure.dirac x₀).toProbabilityMeasure (κ y₀) (κ y))
    exact ENNReal.add_ne_top.mpr ⟨hfinite,
      ne_top_of_le_ne_top (edist_ne_top y₀ y)
        (F.wassersteinOnePrimal_kernel_le_edist s t hst y₀ y)⟩
  let ι : F.Slice s → P := fun x =>
    ⟨WassersteinOne.ofProbabilityMeasure (Measure.dirac x).toProbabilityMeasure, by
      change wassersteinOnePrimal (Measure.dirac x₀).toProbabilityMeasure
        (Measure.dirac x).toProbabilityMeasure ≠ ∞
      rw [wassersteinOnePrimal_eq_wassersteinOne, wassersteinOne_dirac_dirac]
      exact edist_ne_top _ _⟩
  have hι : Isometry ι := by
    apply Isometry.of_dist_eq
    intro x y
    change (wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure).toReal = dist x y
    rw [wassersteinOnePrimal_eq_wassersteinOne, wassersteinOne_dirac_dirac,
      edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  let Φ : W → P := fun y => ⟨WassersteinOne.ofProbabilityMeasure (κ y), hκ y⟩
  let Ψ : W → F.Slice t := Subtype.val
  let : Nonempty W := hW.to_subtype
  have hd : ∀ a b, |dist (Φ a) (Φ b) - dist (Ψ a) (Ψ b)| ≤ 2 * δ := by
    intro a b
    change |(wassersteinOnePrimal (κ a) (κ b)).toReal - dist a.val b.val| ≤ 2 * δ
    have hn := F.kernelTransportGap_nonneg s t hst (a.val, b.val)
    have hb := hgap a.val a.property b.val b.property
    change 0 ≤ dist a.val b.val - (wassersteinOnePrimal (κ a) (κ b)).toReal at hn
    change dist a.val b.val - (wassersteinOnePrimal (κ a) (κ b)).toReal ≤ δ at hb
    rw [abs_sub_comm, abs_of_nonneg hn]
    linarith
  obtain ⟨Z, mZ, i, j, hi, hj, hcross⟩ :=
    Metric.exists_approximate_amalgam ι hι Φ Ψ hδ hd
  refine ⟨Z, mZ, i, j, hi, hj, ?_⟩
  intro x y hy
  have hc := hcross x ⟨y, hy⟩
  have hfin : wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure (κ y) ≠ ∞ := by
    change edist (ι x) (Φ ⟨y, hy⟩) ≠ ∞
    exact edist_ne_top _ _
  change dist (i x) (j y) ≤
    (wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure (κ y)).toReal + δ at hc
  have he := ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal hfin] at he
  exact he
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Small kernel transport distortion gives isometric slice embeddings and the source cross bound.
The infinite-first-moment case uses an ordinary metric sum; no finite moment is assumed. -/
theorem exists_kernel_ambient (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) {W : Set (F.Slice t)} (hW : W.Nonempty)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap s t hst (y₁, y₂) ≤ δ) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (i : F.Slice s → Z) (j : F.Slice t → Z),
      Isometry i ∧ Isometry j ∧ ∀ x y, y ∈ W →
        ENNReal.ofReal (dist (i x) (j y)) ≤
          wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
            (F.kernelProbability s t hst y) + ENNReal.ofReal δ := by
  classical
  by_cases hfin : ∃ (x : F.Slice s) (y : F.Slice t), y ∈ W ∧
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) ≠ ∞
  · obtain ⟨x, y, _, hxy⟩ := hfin
    exact F.exists_kernel_ambient_of_finite s t hst hW hδ hgap x y hxy
  · let : MetricSpace (F.Slice s ⊕ F.Slice t) := Metric.metricSpaceSum
    refine ⟨F.Slice s ⊕ F.Slice t, inferInstance, Sum.inl, Sum.inr,
      Metric.isometry_inl, Metric.isometry_inr, ?_⟩
    intro x y hy
    have htop : wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) = ∞ := by
      by_contra h
      exact hfin ⟨x, y, hy, h⟩
    rw [htop, top_add]
    exact le_top

/-- The first assertion of journal Lemma 4.6, including the variance-root comparison. -/
theorem exists_kernel_ambient_variance_bound (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) {W : Set (F.Slice t)} (hW : W.Nonempty)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hgap : ∀ y₁ ∈ W, ∀ y₂ ∈ W, F.kernelTransportGap s t hst (y₁, y₂) ≤ δ) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (i : F.Slice s → Z) (j : F.Slice t → Z),
      Isometry i ∧ Isometry j ∧ ∀ x y, y ∈ W →
        ENNReal.ofReal (dist (i x) (j y)) ≤
          wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
            (F.kernelProbability s t hst y) + ENNReal.ofReal ε ∧
        wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
            (F.kernelProbability s t hst y) + ENNReal.ofReal ε ≤
          metricVariance (Measure.dirac x) (F.kernel s t hst y) ^ (1 / (2 : ℝ)) +
            ENNReal.ofReal ε := by
  obtain ⟨Z, mZ, i, j, hi, hj, hc⟩ := F.exists_kernel_ambient s t hst hW hδ hgap
  refine ⟨Z, mZ, i, j, hi, hj, fun x y hy => ⟨?_, ?_⟩⟩
  · exact (hc x y hy).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hδε))
  · exact add_le_add (wassersteinOnePrimal_le_metricVariance_rpow_half
      (Measure.dirac x).toProbabilityMeasure (F.kernelProbability s t hst y)) le_rfl
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Extend the ambient cross-distance bound from a set to its delta-neighborhood. -/
theorem kernel_ambient_bound_on_thickening (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) {Z : Type v} [MetricSpace Z]
    (i : F.Slice s → Z) (j : F.Slice t → Z) (hj : Isometry j)
    {W : Set (F.Slice t)} {δ : ℝ}
    (hc : ∀ x y, y ∈ W → ENNReal.ofReal (dist (i x) (j y)) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) + ENNReal.ofReal δ)
    (x : F.Slice s) (y : F.Slice t) (hy : y ∈ Metric.thickening δ W) :
    ENNReal.ofReal (dist (i x) (j y)) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability s t hst y) + ENNReal.ofReal (3 * δ) := by
  obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp hy
  have hδ : 0 ≤ δ := dist_nonneg.trans hyw.le
  have he : edist y w ≤ ENNReal.ofReal δ := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hyw.le
  have hwe : edist w y ≤ ENNReal.ofReal δ := by simpa only [edist_comm] using he
  rw [← edist_dist]
  calc
    _ ≤ edist (i x) (j w) + edist (j w) (j y) := edist_triangle _ _ _
    _ ≤ (wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
          (F.kernelProbability s t hst w) + ENNReal.ofReal δ) + edist w y := by
      rw [hj.edist_eq]
      exact add_le_add (by simpa only [edist_dist] using hc x w hw) le_rfl
    _ ≤ (wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
          (F.kernelProbability s t hst y) + edist y w + ENNReal.ofReal δ) + edist w y := by
      apply add_le_add _ le_rfl
      apply add_le_add _ le_rfl
      exact (wassersteinOnePrimal_triangle _ _ _).trans
        (add_le_add le_rfl (F.wassersteinOnePrimal_kernel_le_edist s t hst y w))
    _ ≤ (wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
          (F.kernelProbability s t hst y) + ENNReal.ofReal δ + ENNReal.ofReal δ) +
          ENNReal.ofReal δ :=
      add_le_add (add_le_add (add_le_add le_rfl he) le_rfl) hwe
    _ = _ := by
      rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hδ hδ,
        ← ENNReal.ofReal_add hδ (add_nonneg hδ hδ)]
      congr 2
      ring
end Bamler.MetricFlow
