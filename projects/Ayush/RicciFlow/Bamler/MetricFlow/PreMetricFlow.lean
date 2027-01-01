/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Bamler.MetricFlow.GaussianLawLipschitz

/-!
# Pre-metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023
(arXiv 2008.09298v2), Definition 3.1 (`Def_metric_flow`) and the paragraph before Theorem 3.37
(`Thm_sing_flow_to_met_flow`). For a branch of a singular Ricci flow the source first has
incomplete time slices with conjugate heat kernels, and then passes to the metric completions of
the slices. A `PreMetricFlow` records exactly the data and axioms of `MetricFlow` except
completeness of the slices: separable Borel metric slices, Markov backward kernels, the
equal-time and reproduction laws, and the exact Gaussian regularization law of
Definition 3.1(6), stated verbatim as in `MetricFlow`.

`MetricFlow` is an existing structure, so it is not refactored to extend this one; instead
`MetricFlow.toPreMetricFlow` (also a coercion) forgets completeness and
`PreMetricFlow.toMetricFlow` restores it, with definitional round trips.

The analytic facts proved here use only the Gaussian law, never completeness. They are the
flow-level forms of the kernel lemmas of `MetricFlow/GaussianLawLipschitz.lean`:
* `PreMetricFlow.lipschitzWith_heat`: every backward kernel of a pre-metric flow maps
  `L`-Lipschitz integrable data to `L`-Lipschitz functions;
* `PreMetricFlow.wassersteinOne_map_kernel_le_edist`: hence the rows `x ↦ ν_{x;s}`, pushed
  along any `1`-Lipschitz measurable map, are `1`-Lipschitz for the bounded-test Wasserstein
  distance.

`PreMetricFlow.ofRestrictedGaussianLaw` mirrors `MetricFlow.ofRestrictedGaussianLaw`: only the
restricted law of journal Lemma 3.3 has to be checked. `PreMetricFlow.singleTime` and
`exists_not_completeSpace_slice` show that incomplete slices really occur; see
`MetricFlow/PreMetricFlowInstantMixing.lean` for incomplete slices with nontrivial kernels.

This is an ABSTRACT layer: no singular Ricci flow is constructed and Theorem 3.37 is not proved.
-/

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal NNReal Topology

universe u

namespace Bamler

/-- A pre-metric flow over a set of times: the data and axioms of `MetricFlow` (journal
Definition 3.1) except that the time slices need not be complete. -/
structure PreMetricFlow (I : Set ℝ) where
  /-- The family of time slices. -/
  Slice : I → Type u
  /-- The distance on each slice. -/
  metric : ∀ t, MetricSpace (Slice t)
  /-- Each slice is separable. -/
  separable : ∀ t, SeparableSpace (Slice t)
  /-- The measurable structure on each slice. -/
  measurableSpace : ∀ t, MeasurableSpace (Slice t)
  /-- The slice measurable structures are their Borel structures. -/
  borelSpace : ∀ t, BorelSpace (Slice t)
  /-- Backward transition kernels, from the later slice to the earlier slice. -/
  kernel : ∀ (s t : I), s ≤ t → Kernel (Slice t) (Slice s)
  /-- Every transition row is a probability measure. -/
  markov : ∀ s t hst, IsMarkovKernel (kernel s t hst)
  /-- Equal-time transition is the point mass at the starting point. -/
  kernel_refl : ∀ t, kernel t t le_rfl = Kernel.id
  /-- Backward transitions reproduce by kernel composition. -/
  kernel_comp : ∀ (r s t : I) (hrs : r ≤ s) (hst : s ≤ t),
    (kernel r s hrs) ∘ₖ (kernel s t hst) = kernel r t (hrs.trans hst)
  /-- The exact Gaussian regularization law, as in `MetricFlow`. -/
  gaussian_regularization : ∀ (s t : I) (hst : s < t) (T : NNReal)
    (u : Slice s → ℝ), Measurable u → (∀ y, u y ∈ Icc (0 : ℝ) 1) →
    (0 < T → ∃ f : Slice s → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f ∧
      ∀ y, u y = gaussianProfile (f y)) →
    (∃ c : ℝ, ∀ x, (∫ y, u y ∂kernel s t hst.le x) = c) ∨
    ∃ f : Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ f ∧
      ∀ x, (∫ y, u y ∂kernel s t hst.le x) = gaussianProfile (f x)

attribute [instance] PreMetricFlow.metric PreMetricFlow.separable
  PreMetricFlow.measurableSpace PreMetricFlow.borelSpace PreMetricFlow.markov

/-- Forget completeness: every metric flow is a pre-metric flow. -/
def MetricFlow.toPreMetricFlow {I : Set ℝ} (F : MetricFlow.{u} I) : PreMetricFlow.{u} I where
  Slice := F.Slice
  metric := F.metric
  separable := F.separable
  measurableSpace := F.measurableSpace
  borelSpace := F.borelSpace
  kernel := F.kernel
  markov := F.markov
  kernel_refl := F.kernel_refl
  kernel_comp := F.kernel_comp
  gaussian_regularization := F.gaussian_regularization

instance {I : Set ℝ} : Coe (MetricFlow.{u} I) (PreMetricFlow.{u} I) :=
  ⟨MetricFlow.toPreMetricFlow⟩

namespace PreMetricFlow

variable {I : Set ℝ}

/-- A pre-metric flow whose slices are complete is a metric flow. -/
def toMetricFlow (Y : PreMetricFlow.{u} I) [complete : ∀ t, CompleteSpace (Y.Slice t)] :
    MetricFlow.{u} I where
  Slice := Y.Slice
  metric := Y.metric
  complete := complete
  separable := Y.separable
  measurableSpace := Y.measurableSpace
  borelSpace := Y.borelSpace
  kernel := Y.kernel
  markov := Y.markov
  kernel_refl := Y.kernel_refl
  kernel_comp := Y.kernel_comp
  gaussian_regularization := Y.gaussian_regularization

@[simp] theorem toMetricFlow_toPreMetricFlow (Y : PreMetricFlow.{u} I)
    [∀ t, CompleteSpace (Y.Slice t)] : Y.toMetricFlow.toPreMetricFlow = Y := rfl

@[simp] theorem _root_.Bamler.MetricFlow.toPreMetricFlow_toMetricFlow (F : MetricFlow.{u} I) :
    F.toPreMetricFlow.toMetricFlow (complete := F.complete) = F := rfl

/-- The slices of the underlying pre-metric flow. This is an equality of types, so it is not a
`simp` lemma. -/
theorem _root_.Bamler.MetricFlow.toPreMetricFlow_slice (F : MetricFlow.{u} I) (t : I) :
    F.toPreMetricFlow.Slice t = F.Slice t := rfl

/-- The kernels of the underlying pre-metric flow. The two sides carry the measurable
structures of `F.toPreMetricFlow` and of `F`, which agree only after unfolding, so this is not a
`simp` lemma. -/
theorem _root_.Bamler.MetricFlow.toPreMetricFlow_kernel (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) : F.toPreMetricFlow.kernel s t hst = F.kernel s t hst := rfl

/-- `H`-concentration (journal Definition 3.23). The body is that of `MetricFlow.IsHConcentrated`,
since `MetricFlow` does not extend `PreMetricFlow`; the two are identified by
`MetricFlow.isHConcentrated_toPreMetricFlow_iff` and `isHConcentrated_toMetricFlow_iff`. -/
def IsHConcentrated (Y : PreMetricFlow.{u} I) (H : NNReal) : Prop :=
  ∀ (s t : I) (hst : s ≤ t) (x y : Y.Slice t),
    metricVariance (Y.kernel s t hst x) (Y.kernel s t hst y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))

/-- Concentration of a metric flow is concentration of its underlying pre-metric flow. -/
theorem _root_.Bamler.MetricFlow.isHConcentrated_toPreMetricFlow_iff (F : MetricFlow.{u} I)
    (H : NNReal) : F.toPreMetricFlow.IsHConcentrated H ↔ F.IsHConcentrated H :=
  Iff.rfl

/-- Concentration of a pre-metric flow with complete slices is concentration of the
corresponding metric flow. -/
theorem isHConcentrated_toMetricFlow_iff (Y : PreMetricFlow.{u} I)
    [∀ t, CompleteSpace (Y.Slice t)] (H : NNReal) :
    Y.toMetricFlow.IsHConcentrated H ↔ Y.IsHConcentrated H :=
  Iff.rfl

/-- A transition row as an actual probability measure. -/
noncomputable def kernelProbability (Y : PreMetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (x : Y.Slice t) : ProbabilityMeasure (Y.Slice s) :=
  (Y.kernel s t hst x).toProbabilityMeasure

/-- The Gaussian field is the full law of `GaussianReduction`. -/
theorem gaussianRegularizationLaw (Y : PreMetricFlow.{u} I) :
    GaussianRegularizationLaw Y.kernel :=
  Y.gaussian_regularization

/-- The restricted law of journal Lemma 3.3 holds on every pre-metric flow. -/
theorem restrictedGaussianLaw (Y : PreMetricFlow.{u} I) : RestrictedGaussianLaw Y.kernel :=
  Y.gaussianRegularizationLaw.restricted

/-- Build a pre-metric flow from separable Borel slices, which need not be complete, and Markov
kernels with the identity and reproduction laws, assuming only the restricted Gaussian law of
journal Lemma 3.3. This mirrors `MetricFlow.ofRestrictedGaussianLaw`. -/
def ofRestrictedGaussianLaw (Slice : I → Type u) [metric : ∀ t, MetricSpace (Slice t)]
    [separable : ∀ t, SeparableSpace (Slice t)]
    [measurableSpace : ∀ t, MeasurableSpace (Slice t)] [borelSpace : ∀ t, BorelSpace (Slice t)]
    (kernel : ∀ s t : I, s ≤ t → Kernel (Slice t) (Slice s))
    [markov : ∀ s t hst, IsMarkovKernel (kernel s t hst)]
    (kernel_refl : ∀ t, kernel t t le_rfl = Kernel.id)
    (kernel_comp : ∀ (r s t : I) (hrs : r ≤ s) (hst : s ≤ t),
      (kernel r s hrs) ∘ₖ (kernel s t hst) = kernel r t (hrs.trans hst))
    (h : RestrictedGaussianLaw kernel) : PreMetricFlow.{u} I where
  Slice := Slice
  metric := metric
  separable := separable
  measurableSpace := measurableSpace
  borelSpace := borelSpace
  kernel := kernel
  markov := markov
  kernel_refl := kernel_refl
  kernel_comp := kernel_comp
  gaussian_regularization := h.full

/-- Heat evolution on a pre-metric flow preserves every Lipschitz constant, including zero and
equal times, for data integrable against each row. This is the analytic step behind the
continuous extension of `x ↦ ν_{x;s}` to the completed slices; completeness is not used. For a
metric flow `F`, `F.toPreMetricFlow.lipschitzWith_heat` has the statement of
`MetricFlow.lipschitzWith_heat`. -/
theorem lipschitzWith_heat (Y : PreMetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    {L : ℝ≥0} (u : Y.Slice s → ℝ) (hu : LipschitzWith L u)
    (hi : ∀ x, Integrable u (Y.kernel s t hst x)) :
    LipschitzWith L (fun x => ∫ y, u y ∂Y.kernel s t hst x) := by
  rcases lt_or_eq_of_le hst with hst' | rfl
  · exact lipschitzWith_integral_of_gaussianLaw (Y.kernel s t hst) _
      (Y.restrictedGaussianLaw s t hst') u hu hi
  · simpa only [Y.kernel_refl, Kernel.id_apply, integral_dirac] using hu

/-- Pushed along any `1`-Lipschitz measurable map, the backward rows of a pre-metric flow are
`1`-Lipschitz for the bounded-test Wasserstein distance, including equal times and infinite
first moments. For a metric flow and `i = id` this is `MetricFlow.wassersteinOne_kernel_le_edist`.
-/
theorem wassersteinOne_map_kernel_le_edist (Y : PreMetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {i : Y.Slice s → Z} (hi : LipschitzWith 1 i) (hm : Measurable i) (x y : Y.Slice t) :
    ProbabilityMeasure.wassersteinOne ((Y.kernelProbability s t hst x).map i)
      ((Y.kernelProbability s t hst y).map i) ≤ edist x y := by
  have := Kernel.IsMarkovKernel.map (Y.kernel s t hst) hm
  have hpush (w : Y.Slice t) : (Y.kernelProbability s t hst w).map i =
      ((Y.kernel s t hst).map i w).toProbabilityMeasure :=
    Subtype.ext (Kernel.map_apply _ hm w).symm
  rw [hpush x, hpush y]
  refine Kernel.wassersteinOne_le_edist_of_lipschitzWith_integral _ (fun f hf => ?_) x y
  have hfi : LipschitzWith 1 (fun z => f (i z)) := by
    have h := hf.comp hi
    rw [mul_one] at h
    exact h
  have hfm : Measurable fun z => f (i z) := f.continuous.measurable.comp hm
  have hL := Y.lipschitzWith_heat s t hst _ hfi fun w =>
    Integrable.of_bound hfm.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z => f.norm_coe_le_norm (i z))
  have heq : (fun w => ∫ z, f z ∂(Y.kernel s t hst).map i w) =
      fun w => ∫ z, f (i z) ∂Y.kernel s t hst w := by
    funext w
    rw [Kernel.map_apply _ hm, integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  exact (congrArg (LipschitzWith 1) heq).mpr hL

/-- Any separable Borel metric space, complete or not, is the slice of a pre-metric flow over a
single time. The Gaussian law is vacuous there and the kernel is the identity. -/
noncomputable def singleTime (Z : Type u) [MetricSpace Z] [SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (a : ℝ) : PreMetricFlow.{u} ({a} : Set ℝ) where
  Slice _ := Z
  metric _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel _ _ _ := Kernel.id
  markov _ _ _ := inferInstance
  kernel_refl _ := rfl
  kernel_comp _ _ _ _ _ := Kernel.id_comp _
  gaussian_regularization s t hst := by
    have hs : (s : ℝ) = a := s.property
    have ht : (t : ℝ) = a := t.property
    exact absurd (Subtype.ext (hs.trans ht.symm)) hst.ne

/-- Non-vacuity of dropping completeness: some pre-metric flow has an incomplete slice. -/
theorem exists_not_completeSpace_slice :
    ∃ Y : PreMetricFlow.{0} ({0} : Set ℝ), ¬ CompleteSpace (Y.Slice ⟨0, rfl⟩) := by
  refine ⟨singleTime (Ioo (0 : ℝ) 1) 0, fun h => ?_⟩
  have hc : IsComplete (Ioo (0 : ℝ) 1) := completeSpace_coe_iff_isComplete.mp h
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  rw [hc.isClosed.closure_eq] at h1
  exact lt_irrefl _ h1.2

end PreMetricFlow

end Bamler
