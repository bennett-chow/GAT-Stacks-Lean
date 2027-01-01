/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentLineRetention
import RicciFlow.VolumeDichotomy.TangentSplitRegularity
import RicciFlow.VolumeDichotomy.TangentRegularityHomothety

/-! Intrinsic regularity of an actual tangent from Gaussian-line retention and
the published spatial codimension estimate. Slice propagation uses the actual
native metric-soliton model, not an assumption that its points are smooth. -/
noncomputable section
open Set Filter MeasureTheory Metric TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The spatial Minkowski cover conclusion of the four-dimensional tangent
structure theorem, stated on its actual slices and intrinsic metric singular
sets. The exponent is strictly below one. -/
def TangentSpatialMinkowskiCoverStatement
    (n : ℕ) {I : Set ℝ} (T : MetricFlowPair.{u} I) : Prop :=
  ∀ t : T.times, (t : ℝ) < 0 → ∃ A : ℕ → Set (T.flow.Slice t),
    {x | ¬ IsMetricRegularPoint n x} ⊆ ⋃ k, A k ∧
    ∀ k, ∃ C d : ℝ, d < 1 ∧ ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧
      Tendsto r atTop (𝓝 0) ∧ ∃ Z : ℕ → Finset (T.flow.Slice t),
        (∀ j, A k ⊆ ⋃ z ∈ Z j, closedBall z (r j)) ∧
          ∀ j, ((Z j).card : ℝ) ≤ C * (r j) ^ (-d)

/-- Restrict the actual tangent metric flow to its actual negative times. -/
def tangentNegativeFlow {I : Set ℝ} (T : MetricFlowPair.{u} I) :
    MetricFlow.{u} (T.times ∩ Iio (0 : ℝ)) :=
  T.flow.restrict inter_subset_left

/-- The actual distinguished tangent probability family on the negative flow. -/
def tangentNegativeConjugate {I : Set ℝ} (T : MetricFlowPair.{u} I) :
    (tangentNegativeFlow T).ConjugateHeatFlow :=
  T.conjugate.restrict T.flow inter_subset_left

/-- Actual line retention and a spatial codimension bound make an actual
negative tangent slice intrinsically regular at every point. -/
theorem AncientGaussianSplit.tangent_has_regular_negative_slice
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (p : P.Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0)
    [∀ i, NeZero (scale i)] {H : ℝ≥0} (hP : P.IsHConcentrated H)
    (hT : P.IsTangentFlowAlong ⟨0, by simp⟩ p T scale) (n : ℕ)
    (hcover : TangentSpatialMinkowskiCoverStatement n T) :
    ∃ t : T.times, (t : ℝ) < 0 ∧ ∀ x : T.flow.Slice t, IsMetricRegularPoint n x := by
  obtain ⟨Q,_,_,tq,tt,_,ht,e,_⟩ := L.tangent_retains_gaussian_line p T scale hP hT
  obtain ⟨A,hA,hcov⟩ := hcover tt ht
  exact ⟨tt,ht,metricRegular_everywhere_of_split_isometry n e.symm A hA hcov⟩

/-- Every actual negative tangent slice is intrinsically regular. The native
metric-soliton hypothesis supplies genuine homotheties; it does not assert any
regularity of the tangent. -/
theorem AncientGaussianSplit.tangent_metricRegular_all_negative_slices
    {P : MetricFlow.{u} (Iic (0 : ℝ))} (L : AncientGaussianSplit P)
    (p : P.Slice ⟨0, by simp⟩)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0)
    [∀ i, NeZero (scale i)] {H : ℝ≥0} (hP : P.IsHConcentrated H)
    (hT : P.IsTangentFlowAlong ⟨0, by simp⟩ p T scale) (n : ℕ)
    (hcover : TangentSpatialMinkowskiCoverStatement n T)
    (hsol : IsMetricSoliton (tangentNegativeFlow T) (tangentNegativeConjugate T)) :
    ∀ t : T.times, (t : ℝ) < 0 → ∀ x : T.flow.Slice t, IsMetricRegularPoint n x := by
  obtain ⟨s,hs,hreg⟩ := L.tangent_has_regular_negative_slice p T scale hP hT n hcover
  have hall := metricSoliton_metricRegular_all_slices hsol n
    (⟨s,s.2,hs⟩ : ↥(T.times ∩ Iio (0 : ℝ))) hreg
  intro t ht
  exact hall ⟨t,t.2,ht⟩

end RicciFlow.VolumeDichotomy
