/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PreMetricFlow
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Probability.Kernel.WeakContinuityComp
import RicciFlow.MeasureTheory.WassersteinOne.Space
import RicciFlow.MeasureTheory.WassersteinOne.Duality
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import RicciFlow.Topology.MetricSpace.RealExtension
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Slice-wise metric completion of a pre-metric flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023
(arXiv 2008.09298v2), the paragraph before Theorem 3.37 (`Thm_sing_flow_to_met_flow`): for a
branch of a singular Ricci flow, "for fixed `0 ≤ s ≤ t` the map `x ↦ ν_{x;s}` into
`(P(X_s), W₁)` can be extended uniquely to a continuous map" on the completion `X_t`, and the
resulting time slices "equal the metric completions of the time-slices of `𝓜'`".

This file proves that abstract step for an arbitrary `PreMetricFlow` (journal Definition 3.1
without completeness of the slices). Let `X_t` be the metric completion of the slice `Y_t`.
* By `PreMetricFlow.wassersteinOne_map_kernel_le_edist` and Kantorovich duality on the complete
  separable `X_s`, `y ↦ ι_* ν_{y;s}` is `1`-Lipschitz into the complete extended space
  `WassersteinOne X_s`; it extends uniquely to `X_t` (`completionTransport`). Forgetting to the
  weak topology gives a weakly continuous family of rows and a Markov kernel
  (`completionKernel`).
* The equal-time law, the reproduction law and the positive-parameter Gaussian law hold on the
  dense embedded points and pass to the completion by weak continuity. The full Gaussian law,
  including measurable data at zero parameter, then follows from journal Lemma 3.3
  (`RestrictedGaussianLaw.full`).

Headlines:
* `PreMetricFlow.completion : MetricFlow I`, whose slices are definitionally the completions;
* (a) `isometry_toCompletion`, `denseRange_toCompletion`;
* (b) `completion_kernel_toCompletion`: on embedded points the kernels are pushforwards;
* (c) `IsHConcentrated.completion`: `H`-concentration (Definition 3.23) passes to completions;
* (d) `eq_completionKernelProbability_of_continuous` and `kernel_eq_map_completionKernel`:
  the extension is the unique weakly continuous one, and every metric flow receiving continuous
  maps from the completed slices compatibly with the original kernels has exactly these kernels;
* `exists_isHConcentrated_metricFlow_completion`: the abstract reduction of clause (i) of
  Theorem 3.37 ("clause (i)" is our numbering of the first sentence of that theorem);
* `exists_flowIsometry_completion`: the completion is unique up to flow isometry (journal
  Definition 3.7): every metric flow receiving dense isometric embeddings of the original slices
  compatibly with all backward kernels is flow isometric to `Y.completion`, by a flow isometry
  extending the embeddings.

The journal writes the extension as a map `X_t → P(M'_s)`, so the extended rows stay
concentrated on the original slice. That support statement is not formalized: in this abstract
setting it fails at `s = t`, where a point added by completion has a point mass outside the
original slice.

This is an ABSTRACT step: no singular Ricci flow is constructed and Theorem 3.37 is not proved.
Its inputs, the Gaussian law and `H₃`-concentration on the incomplete branch slices, are
hypotheses (the fields of `PreMetricFlow` and `IsHConcentrated`).
-/

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace Filter Metric UniformSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u v

namespace Bamler.PreMetricFlow

variable {I : Set ℝ} (Y : PreMetricFlow.{u} I)

/-- The metric completion of a time slice. -/
abbrev CompletedSlice (t : I) : Type u := Completion (Y.Slice t)

/-- Completed slices carry their Borel structure. -/
noncomputable instance instMeasurableSpaceCompletedSlice (t : I) :
    MeasurableSpace (Y.CompletedSlice t) :=
  borel _

instance instBorelSpaceCompletedSlice (t : I) : BorelSpace (Y.CompletedSlice t) :=
  ⟨rfl⟩

/-- The canonical embedding of a slice into its completion. -/
def toCompletion (t : I) : Y.Slice t → Y.CompletedSlice t :=
  (↑)

@[simp] theorem toCompletion_apply (t : I) (y : Y.Slice t) :
    Y.toCompletion t y = (y : Completion (Y.Slice t)) :=
  rfl

/-- (a) Each slice embeds isometrically into its completion. -/
theorem isometry_toCompletion (t : I) : Isometry (Y.toCompletion t) :=
  Completion.coe_isometry

/-- (a) Each slice is dense in its completion. -/
theorem denseRange_toCompletion (t : I) : DenseRange (Y.toCompletion t) :=
  Completion.denseRange_coe

theorem continuous_toCompletion (t : I) : Continuous (Y.toCompletion t) :=
  (Y.isometry_toCompletion t).continuous

theorem measurable_toCompletion (t : I) : Measurable (Y.toCompletion t) :=
  (Y.continuous_toCompletion t).measurable

/-- Every point of a completed slice is a limit of embedded points. -/
private theorem exists_seq_tendsto_toCompletion {t : I} (x : Y.CompletedSlice t) :
    ∃ a : ℕ → Y.Slice t, Tendsto (fun n => Y.toCompletion t (a n)) atTop (𝓝 x) := by
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (Y.denseRange_toCompletion t x)
  choose a ha using hz
  refine ⟨a, ?_⟩
  simpa only [ha] using hlim

/-- An original row pushed into the completed earlier slice, as a point of the extended
Wasserstein space. -/
noncomputable def pushedTransport (s t : I) (hst : s ≤ t) (y : Y.Slice t) :
    WassersteinOne (Y.CompletedSlice s) :=
  WassersteinOne.ofProbabilityMeasure ((Y.kernelProbability s t hst y).map (Y.toCompletion s))

/-- The pushed rows are `1`-Lipschitz for the primal Wasserstein distance. -/
private theorem lipschitzWith_pushedTransport (s t : I) (hst : s ≤ t) :
    LipschitzWith 1 (Y.pushedTransport s t hst) := by
  intro x y
  rw [ENNReal.coe_one, one_mul, WassersteinOne.edist_eq]
  exact (ProbabilityMeasure.wassersteinOnePrimal_le_wassersteinOne _ _).trans
    (Y.wassersteinOne_map_kernel_le_edist s t hst (Y.isometry_toCompletion s).lipschitzWith
      (Y.measurable_toCompletion s) x y)

/-- The unique continuous extension of the pushed rows to the completed later slice. -/
noncomputable def completionTransport (s t : I) (hst : s ≤ t) :
    Y.CompletedSlice t → WassersteinOne (Y.CompletedSlice s) :=
  Completion.extension (Y.pushedTransport s t hst)

theorem continuous_completionTransport (s t : I) (hst : s ≤ t) :
    Continuous (Y.completionTransport s t hst) :=
  Completion.continuous_extension

private theorem completionTransport_toCompletion (s t : I) (hst : s ≤ t) (y : Y.Slice t) :
    Y.completionTransport s t hst (Y.toCompletion t y) = Y.pushedTransport s t hst y :=
  Completion.extension_coe (Y.lipschitzWith_pushedTransport s t hst).uniformContinuous y

/-- The extended rows as probability measures with the weak topology. -/
noncomputable def completionKernelProbability (s t : I) (hst : s ≤ t)
    (x : Y.CompletedSlice t) : ProbabilityMeasure (Y.CompletedSlice s) :=
  (Y.completionTransport s t hst x).toProbabilityMeasure

theorem continuous_completionKernelProbability (s t : I) (hst : s ≤ t) :
    Continuous (Y.completionKernelProbability s t hst) :=
  WassersteinOne.continuous_toProbabilityMeasure.comp (Y.continuous_completionTransport s t hst)

theorem completionKernelProbability_toCompletion (s t : I) (hst : s ≤ t) (y : Y.Slice t) :
    Y.completionKernelProbability s t hst (Y.toCompletion t y) =
      (Y.kernelProbability s t hst y).map (Y.toCompletion s) := by
  rw [completionKernelProbability, completionTransport_toCompletion]
  rfl

/-- (d) The extended rows are the unique weakly continuous family agreeing with the pushed
original rows on the embedded points. -/
theorem eq_completionKernelProbability_of_continuous (s t : I) (hst : s ≤ t)
    {μ : Y.CompletedSlice t → ProbabilityMeasure (Y.CompletedSlice s)} (hμ : Continuous μ)
    (h : ∀ y, μ (Y.toCompletion t y) = (Y.kernelProbability s t hst y).map (Y.toCompletion s)) :
    μ = Y.completionKernelProbability s t hst :=
  Completion.ext hμ (Y.continuous_completionKernelProbability s t hst) fun y =>
    (h y).trans (Y.completionKernelProbability_toCompletion s t hst y).symm

/-- The extended backward kernel between completed slices. -/
noncomputable def completionKernel (s t : I) (hst : s ≤ t) :
    Kernel (Y.CompletedSlice t) (Y.CompletedSlice s) :=
  Kernel.ofContinuousProbability (Y.completionKernelProbability s t hst)
    (Y.continuous_completionKernelProbability s t hst)

instance instIsMarkovKernelCompletionKernel (s t : I) (hst : s ≤ t) :
    IsMarkovKernel (Y.completionKernel s t hst) := by
  unfold completionKernel
  infer_instance

theorem completionKernel_apply (s t : I) (hst : s ≤ t) (x : Y.CompletedSlice t) :
    Y.completionKernel s t hst x = Y.completionKernelProbability s t hst x :=
  rfl

/-- (b) At an embedded point the extended kernel is the pushforward of the original row. -/
theorem completionKernel_toCompletion (s t : I) (hst : s ≤ t) (y : Y.Slice t) :
    Y.completionKernel s t hst (Y.toCompletion t y) =
      (Y.kernel s t hst y).map (Y.toCompletion s) := by
  rw [completionKernel_apply, completionKernelProbability_toCompletion]
  rfl

private theorem comap_completionKernel (s t : I) (hst : s ≤ t) :
    (Y.completionKernel s t hst).comap (Y.toCompletion t) (Y.measurable_toCompletion t) =
      (Y.kernel s t hst).map (Y.toCompletion s) := by
  ext1 y
  rw [Kernel.comap_apply, Kernel.map_apply _ (Y.measurable_toCompletion s),
    completionKernel_toCompletion]

/-- The equal-time extended kernel is the identity. -/
theorem completionKernel_refl (t : I) : Y.completionKernel t t le_rfl = Kernel.id := by
  have h := Y.eq_completionKernelProbability_of_continuous t t le_rfl
    continuous_diracProba (fun y => ?_)
  · ext1 x
    rw [Kernel.id_apply, completionKernel_apply, ← h]
    rfl
  · apply ProbabilityMeasure.toMeasure_injective
    change Measure.dirac (Y.toCompletion t y) = (Y.kernel t t le_rfl y).map (Y.toCompletion t)
    rw [Y.kernel_refl, Kernel.id_apply, Measure.map_dirac' (Y.measurable_toCompletion t)]

/-- The extended kernels reproduce by composition. -/
theorem completionKernel_comp (r s t : I) (hrs : r ≤ s) (hst : s ≤ t) :
    Y.completionKernel r s hrs ∘ₖ Y.completionKernel s t hst =
      Y.completionKernel r t (hrs.trans hst) := by
  have hc := Kernel.continuous_comp_toProbabilityMeasure (Y.completionKernel r s hrs)
    (Y.completionKernel s t hst) (Y.continuous_completionKernelProbability r s hrs)
    (Y.continuous_completionKernelProbability s t hst)
  have h := Y.eq_completionKernelProbability_of_continuous r t (hrs.trans hst) hc (fun y => ?_)
  · ext1 x
    rw [completionKernel_apply, ← h]
    rfl
  · apply ProbabilityMeasure.toMeasure_injective
    change (Y.completionKernel r s hrs ∘ₖ Y.completionKernel s t hst) (Y.toCompletion t y) =
      (Y.kernel r t (hrs.trans hst) y).map (Y.toCompletion r)
    have hm := Y.measurable_toCompletion
    calc
      (Y.completionKernel r s hrs ∘ₖ Y.completionKernel s t hst) (Y.toCompletion t y) =
          (Y.completionKernel r s hrs ∘ₖ (Y.kernel s t hst).map (Y.toCompletion s)) y := by
        rw [Kernel.comp_apply, Kernel.comp_apply, completionKernel_toCompletion,
          Kernel.map_apply _ (hm s)]
      _ = (((Y.kernel r s hrs).map (Y.toCompletion r)) ∘ₖ Y.kernel s t hst) y := by
        rw [Kernel.comp_map _ _ (hm s), comap_completionKernel]
      _ = (Y.kernel r t (hrs.trans hst) y).map (Y.toCompletion r) := by
        rw [← Kernel.map_comp, Y.kernel_comp, Kernel.map_apply _ (hm r)]

/-- The positive-parameter Gaussian law of journal Lemma 3.3 holds for the extended kernels.
The data `Φ ∘ f` are bounded continuous, so weak continuity and density suffice. -/
theorem completion_restrictedGaussianLaw :
    RestrictedGaussianLaw (Slice := Y.CompletedSlice) Y.completionKernel := by
  intro s t hst T hT f hf
  have hfι : LipschitzWith (NNReal.sqrt T)⁻¹ (fun z => f (Y.toCompletion s z)) := by
    have h := hf.comp (Y.isometry_toCompletion s).lipschitzWith
    rw [mul_one] at h
    exact h
  obtain ⟨g₀, hg₀, hg₀eq⟩ := Y.restrictedGaussianLaw s t hst T hT _ hfι
  obtain ⟨g, hg, hgι⟩ :=
    hg₀.exists_extension_along_isometry (Y.toCompletion t) (Y.isometry_toCompletion t)
  refine ⟨g, hg, fun x => ?_⟩
  let φ : Y.CompletedSlice s →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => gaussianProfile (f z), continuous_gaussianProfile.comp hf.continuous⟩ 1 (by
      intro a b
      have ha := gaussianProfile_mem_Ioo (f a)
      have hb := gaussianProfile_mem_Ioo (f b)
      change dist (gaussianProfile (f a)) (gaussianProfile (f b)) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])
  have hL : Continuous fun x => ∫ z, gaussianProfile (f z) ∂Y.completionKernel s t hst.le x :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp
      (Y.continuous_completionKernelProbability s t hst.le)
  have hR : Continuous fun x => gaussianProfile (g x) :=
    continuous_gaussianProfile.comp hg.continuous
  refine Completion.ext' hL hR (fun y => ?_) x
  change (∫ z, gaussianProfile (f z) ∂Y.completionKernel s t hst.le (Y.toCompletion t y)) =
    gaussianProfile (g (Y.toCompletion t y))
  have hφm : Measurable fun z => gaussianProfile (f z) :=
    (continuous_gaussianProfile.comp hf.continuous).measurable
  rw [completionKernel_toCompletion, integral_map (Y.measurable_toCompletion s).aemeasurable
    hφm.aestronglyMeasurable, hgι, ← hg₀eq]

/-- The slice-wise metric completion of a pre-metric flow: the completed slices with the
extended kernels form a metric flow over the same set of times. -/
noncomputable def completion : MetricFlow.{u} I :=
  MetricFlow.ofRestrictedGaussianLaw Y.CompletedSlice Y.completionKernel
    Y.completionKernel_refl Y.completionKernel_comp Y.completion_restrictedGaussianLaw

/-- The slices of the completion are the completed slices. This is an equality of types, so it
is not a `simp` lemma. -/
theorem completion_slice (t : I) : Y.completion.Slice t = Completion (Y.Slice t) :=
  rfl

/-- The kernels of the completion are the extended kernels. The two sides carry the measurable
structures of `Y.completion` and of `CompletedSlice`, which agree only after unfolding the
non-reducible `MetricFlow.ofRestrictedGaussianLaw`, so this is not a `simp` lemma. -/
theorem completion_kernel (s t : I) (hst : s ≤ t) :
    Y.completion.kernel s t hst = Y.completionKernel s t hst :=
  rfl

/-- (a) The original slices embed isometrically into the slices of the completion. -/
theorem completion_isometry (t : I) :
    Isometry (Y.toCompletion t : Y.Slice t → Y.completion.Slice t) :=
  Y.isometry_toCompletion t

/-- (a) The original slices are dense in the slices of the completion. -/
theorem completion_denseRange (t : I) :
    DenseRange (Y.toCompletion t : Y.Slice t → Y.completion.Slice t) :=
  Y.denseRange_toCompletion t

/-- (b) The kernels of the completion at embedded points are the pushforwards of the original
rows. -/
theorem completion_kernel_toCompletion (s t : I) (hst : s ≤ t) (y : Y.Slice t) :
    Y.completion.kernel s t hst (Y.toCompletion t y) =
      (Y.kernel s t hst y).map (Y.toCompletion s) :=
  Y.completionKernel_toCompletion s t hst y

/-- (c) `H`-concentration (journal Definition 3.23) passes from a pre-metric flow to its
slice-wise completion: variances are lower semicontinuous along weakly convergent rows and
invariant under the isometric embeddings. -/
theorem IsHConcentrated.completion {Y : PreMetricFlow.{u} I} {H : ℝ≥0}
    (hY : Y.IsHConcentrated H) : Y.completion.IsHConcentrated H := by
  intro s t hst x₁ x₂
  change metricVariance (Y.completionKernelProbability s t hst x₁ : Measure (Y.CompletedSlice s))
      (Y.completionKernelProbability s t hst x₂ : Measure (Y.CompletedSlice s)) ≤
    edist x₁ x₂ ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))
  obtain ⟨a, ha⟩ := Y.exists_seq_tendsto_toCompletion x₁
  obtain ⟨b, hb⟩ := Y.exists_seq_tendsto_toCompletion x₂
  have hc := Y.continuous_completionKernelProbability s t hst
  refine (metricVariance_le_liminf_of_tendsto ((hc.tendsto x₁).comp ha)
    ((hc.tendsto x₂).comp hb)).trans ?_
  have hbound (n : ℕ) :
      metricVariance
          ((Y.completionKernelProbability s t hst (Y.toCompletion t (a n)) :
            Measure (Y.CompletedSlice s)))
          ((Y.completionKernelProbability s t hst (Y.toCompletion t (b n)) :
            Measure (Y.CompletedSlice s))) ≤
        edist (Y.toCompletion t (a n)) (Y.toCompletion t (b n)) ^ 2 +
          ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
    rw [completionKernelProbability_toCompletion, completionKernelProbability_toCompletion,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      metricVariance_map_isometry _ _ (Y.isometry_toCompletion s),
      (Y.isometry_toCompletion t).edist_eq]
    exact hY s t hst (a n) (b n)
  have hlim : Tendsto (fun n => edist (Y.toCompletion t (a n)) (Y.toCompletion t (b n)) ^ 2 +
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) atTop
      (𝓝 (edist x₁ x₂ ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))))) := by
    have he : Tendsto (fun n => edist (Y.toCompletion t (a n)) (Y.toCompletion t (b n)))
        atTop (𝓝 (edist x₁ x₂)) :=
      (continuous_edist.tendsto (x₁, x₂)).comp (ha.prodMk_nhds hb)
    exact ((ENNReal.continuous_pow 2).tendsto _ |>.comp he).add tendsto_const_nhds
  calc
    _ ≤ atTop.liminf (fun n => edist (Y.toCompletion t (a n)) (Y.toCompletion t (b n)) ^ 2 +
          ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) :=
      liminf_le_liminf (Eventually.of_forall hbound)
    _ = _ := hlim.liminf_eq

/-- (d) Uniqueness of the completion kernels: if a metric flow `G` receives continuous maps
`e t` from the completed slices which, on the embedded original points, carry the original rows
to the rows of `G`, then on all of the completed slices `G` has exactly the pushed completion
kernels. -/
theorem kernel_eq_map_completionKernel (G : MetricFlow.{v} I)
    (e : ∀ t, Y.CompletedSlice t → G.Slice t) (he : ∀ t, Continuous (e t))
    (hG : ∀ (s t : I) (hst : s ≤ t) (y : Y.Slice t),
      G.kernel s t hst (e t (Y.toCompletion t y)) =
        (Y.kernel s t hst y).map (fun z => e s (Y.toCompletion s z)))
    (s t : I) (hst : s ≤ t) (x : Y.CompletedSlice t) :
    G.kernel s t hst (e t x) = (Y.completionKernel s t hst x).map (e s) := by
  have hL : Continuous fun x => G.kernelProbability s t hst (e t x) :=
    (G.continuous_kernelProbability s t hst).comp (he t)
  have hR : Continuous fun x => (Y.completionKernelProbability s t hst x).map (e s) :=
    (ProbabilityMeasure.continuous_map (he s)).comp
      (Y.continuous_completionKernelProbability s t hst)
  have h := Completion.ext' hL hR (fun y => ?_) x
  · exact congrArg (fun p : ProbabilityMeasure (G.Slice s) => (p : Measure (G.Slice s))) h
  · apply ProbabilityMeasure.toMeasure_injective
    change G.kernel s t hst (e t (Y.toCompletion t y)) =
      ((Y.completionKernelProbability s t hst (Y.toCompletion t y) :
        Measure (Y.CompletedSlice s))).map (e s)
    rw [hG, completionKernelProbability_toCompletion, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (he s).measurable (Y.measurable_toCompletion s)]
    rfl

/-- The abstract reduction of clause (i) of journal Theorem 3.37. An `H`-concentrated
pre-metric flow (for a singular Ricci flow branch: `H = H₃`, with the Gaussian law and
`H₃`-concentration on the incomplete slices as inputs) has an `H`-concentrated metric flow over
the same times whose slices contain the original slices as dense isometrically embedded subsets,
compatibly with all backward kernels. Thus these slices are the metric completions of the
original ones. Theorem 3.37 itself is not proved here: no singular Ricci flow is constructed. -/
theorem exists_isHConcentrated_metricFlow_completion (Y : PreMetricFlow.{u} I) {H : ℝ≥0}
    (hY : Y.IsHConcentrated H) :
    ∃ (X : MetricFlow.{u} I) (j : ∀ t, Y.Slice t → X.Slice t),
      (∀ t, Isometry (j t)) ∧ (∀ t, DenseRange (j t)) ∧
      (∀ (s t : I) (hst : s ≤ t) (y : Y.Slice t),
        X.kernel s t hst (j t y) = (Y.kernel s t hst y).map (j s)) ∧
      X.IsHConcentrated H :=
  ⟨Y.completion, Y.toCompletion, Y.completion_isometry, Y.completion_denseRange,
    Y.completion_kernel_toCompletion, hY.completion⟩

/-- Uniqueness of the completion up to flow isometry (journal Definition 3.7). If a metric flow
`X` receives isometric embeddings `j t` of the original slices with dense range, and these carry
every original backward row to the corresponding row of `X`, then `X` is flow isometric to the
slice-wise completion by a flow isometry extending the embeddings. Hence the conclusion of
`exists_isHConcentrated_metricFlow_completion` determines `X` and `j` up to flow isometry. -/
theorem exists_flowIsometry_completion (X : MetricFlow.{u} I) (j : ∀ t, Y.Slice t → X.Slice t)
    (hj : ∀ t, Isometry (j t)) (hd : ∀ t, DenseRange (j t))
    (hk : ∀ (s t : I) (hst : s ≤ t) (y : Y.Slice t),
      X.kernel s t hst (j t y) = (Y.kernel s t hst y).map (j s)) :
    ∃ φ : MetricFlow.FlowIsometry Y.completion X,
      ∀ t y, φ.slice t (Y.toCompletion t y) = j t y := by
  let e : ∀ t, Y.CompletedSlice t → X.Slice t := fun t => Completion.extension (j t)
  have he_coe (t : I) (y : Y.Slice t) : e t (Y.toCompletion t y) = j t y :=
    Completion.extension_coe (hj t).uniformContinuous y
  have he_iso (t : I) : Isometry (e t) := (hj t).completion_extension
  have he_surj (t : I) : Surjective (e t) := by
    have hsub : range (j t) ⊆ range (e t) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨Y.toCompletion t y, he_coe t y⟩
    intro z
    exact closure_minimal hsub (he_iso t).isUniformInducing.isComplete_range.isClosed
      ((hd t).closure_range ▸ mem_univ z)
  let φ : ∀ t, Y.completion.Slice t ≃ᵢ X.Slice t := fun t =>
    { toEquiv := Equiv.ofBijective (e t) ⟨(he_iso t).injective, he_surj t⟩
      isometry_toFun := he_iso t }
  have hG (s t : I) (hst : s ≤ t) (y : Y.Slice t) :
      X.kernel s t hst (e t (Y.toCompletion t y)) =
        (Y.kernel s t hst y).map (fun z => e s (Y.toCompletion s z)) := by
    rw [he_coe, show (fun z => e s (Y.toCompletion s z)) = j s from funext (he_coe s)]
    exact hk s t hst y
  refine ⟨⟨φ, fun s t hst x => ?_⟩, he_coe⟩
  exact (Y.kernel_eq_map_completionKernel X e (fun _ => Completion.continuous_extension) hG
    s t hst x).symm

end Bamler.PreMetricFlow
