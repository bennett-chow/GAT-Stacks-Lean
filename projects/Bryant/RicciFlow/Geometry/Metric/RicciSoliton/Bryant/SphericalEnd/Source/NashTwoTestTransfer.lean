/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTwoTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashRegularSliceTransfer

/-! # Two-test Nash transfer at moving poles in any Bamler smooth-convergence setting

The limit heat potential can have unknown global integrability. The positive
thresholds force integrability of the two tests whenever their thresholds are
passed. The variance bound is needed only in the approximating flows.
-/
open Set Filter MeasureTheory Topology Bamler ProbabilityTheory
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal
noncomputable section
universe u v w
namespace BryantBlueprint

/-- Two calibrated potential tests that imply the stated lower mean bound on every
probability space in the given universe with the stated centered variance bound. -/
def DetectMeanBound (A B : BoundedPotentialTest) (V q : ℝ) : Prop :=
  0 < A.threshold ∧ 0 < B.threshold ∧
    ∀ {Y : Type u} [MeasurableSpace Y] (μ : ProbabilityMeasure Y) (w : Y → ℝ),
      MemLp w 2 μ.toMeasure → variance w μ.toMeasure ≤ V →
      A.threshold < (∫ y, A.test (w y) ∂μ) → B.threshold < (∫ y, B.test (w y) ∂μ) →
      q < ∫ y, w y ∂μ

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {U J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) U} {H : ℝ≥0}

/-- Near-Euclidean one-sided lower transfer on a fixed retained slice from two
strict intrinsic test thresholds, full regular mass, and source centered variance.
The result uses the actual intrinsic pointed Nash entropies on the source slices. -/
theorem eventually_kernelNashIntegral_gt_of_two_tests
    (hS : Setting P C J H) (x : ∀ o, (P o).flow.SpaceTime) {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) J₀)
    (n : ℕ) {s : ℝ} (hs : ∀ o, s ∈ C.times o) (hg : ∀ o, s < (x o).time)
    (htw : Setting P C (J ∪ {s}) H) {Λ : Type w} (K : Λ → ConvergenceChart P C J)
    {A B : BoundedPotentialTest} {V q : ℝ} (hdetect : DetectMeanBound.{u} A B V q) :
    let τ := fun o => (⟨s, C.subset_domain _ (hs o)⟩ : (P o).times)
    let u := fun o (y : (P o).flow.Slice (τ o)) =>
      (P o).flow.regularPartHeatKernel (x o) ⟨τ o, y⟩
    let μ := fun o => (P o).flow.kernelProbability (τ o) (x o).time (hg o).le (x o).point
    let f := fun o => perelmanPotential n (((x o).time : ℝ)-s) (u o)
    (∀ i, MemLp (f (some i)) 2 (μ (some i)).toMeasure) →
    (∀ᶠ i in atTop, variance (f (some i)) (μ (some i)).toMeasure ≤ V) →
    (∀ᵐ y ∂(μ none).toMeasure, 0 < u none y ∧
      ∃ a : Λ, ∃ h : s ∈ interior (K a).lim.times, ∃ p : (K a).lim.Carrier,
        (K a).lim.slice ⟨s, interior_subset h⟩ p = y) →
    A.threshold < (∫ y, A.test (f none y) ∂μ none) →
    B.threshold < (∫ y, B.test (f none y) ∂μ none) →
    ∀ᶠ i in atTop, q-n/2 <
      kernelNashIntegral (P (some i)).flow n (τ (some i)) (x (some i)).time
        (hg (some i)) (x (some i)).point (u (some i)) := by
  intro τ u μ f hsq hv hfull ha hb
  have ht (G : BoundedPotentialTest) (hpos : 0 < G.threshold)
      (hpass : G.threshold < ∫ y, G.test (f none y) ∂μ none) :
      ∀ᶠ i in atTop, G.threshold < ∫ y, G.test (f (some i) y) ∂μ (some i) := by
    apply eventually_recentered_test_gt_of_retained_slice hS x hx n hs hg htw K G.test
      G.continuous _ ⟨0,fun i y => G.nonneg _⟩ hfull _ hpass
    intro o
    cases o with
    | some i => exact G.integrable_comp _ (hsq i).aemeasurable
    | none =>
      by_contra h
      have he := integral_undef h
      exact (hpos.trans hpass).ne' he
  filter_upwards [ht A hdetect.1 ha,ht B hdetect.2.1 hb,hv] with i hA hB hV
  exact sub_lt_sub_right (hdetect.2.2 (μ (some i)) (f (some i)) (hsq i) hV hA hB) _

end BryantBlueprint
