/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SingularPastFreeze
import RicciFlow.Bamler.MetricFlow.CorrespondenceTerminalRetentionCounterexample
import RicciFlow.Bamler.MetricFlow.TwoPointFlowMoments
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.NonHausdorffExample
import RicciFlow.Bamler.MetricFlow.PastKernelCriterion
import RicciFlow.MeasureTheory.MetricMeanDistance.TwoPoint
import RicciFlow.MeasureTheory.Measure.SupportSingleton

/-!
# An abstract analogue of the neckpinch continuity example

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 4.13
(arXiv 2008.09298v2, `Ex_neckpinch_continuity`), with Definition 4.7 and Theorem 4.9.

**This is an abstract analogue, not the journal's geometric example.** The journal's flow comes
from a singular Ricci flow on `S² × S¹` with a non-degenerate neckpinch at time `t₀`, through
Theorem 3.37; neither singular Ricci flows nor neckpinches exist in the repository. What is
modelled is the mechanism of the example: at time `t₀` the conjugate heat kernels of distinct
points of the time-`t₀` slice become indistinguishable as `t ↗ t₀`, while the flow evolves
continuously after `t₀`. Here this happens in its extreme form: every slice before `t₀ = 0` is
a single point.

The model, over all real times, with `t₀ = 0` and the `100`-concentrated two-point flow
`X_{100,2}` of journal Example 3.50 as the smooth future (`collapseFlow` of
`SingularPastFreeze`):
* `neckFlow` (the journal's `𝒳`): the two-point slice at every time `t ≥ 0`, one point before.
* `neckFlow'` (the journal's `𝒳'`): the two-point slice at every time `t > 0`, one point at
  `t ≤ 0`; its time-zero slice is the metric identification of `(𝒳₀, d'₀)` with
  `d'₀(x₁, x₂) = lim_{t ↗ 0} d_{W₁}(ν_{x₁;t}, ν_{x₂;t}) = 0`.

Proved, in the journal's order:
* `neckFlow_isFutureContinuousAt`: `𝒳` is future continuous at `t₀`, verified as in the
  journal through Theorem 4.9(b) with an explicit full-support stationary conjugate heat flow.
* `neckFlow_pastCriterion_fails`: two points `x₁, x₂` of `𝒳₀` at distance `2` violate the
  criterion `lim_{t ↗ t₀} d_{W₁}(ν_{x₁;t}, ν_{x₂;t}) = d_{t₀}(x₁, x₂)` of Theorem 4.9: the
  `W₁`-distance is zero at every earlier time.
* `neckFlow_not_isPastContinuousAt`: `𝒳` is not past continuous at `t₀`, derived as in the
  journal from the failed criterion through the corrected (4.22) criterion
  `isPastContinuousAt_iff_tendsto_kernelDistance_left`.
* `neckFlow'_isPastContinuousAt`, `neckFlow'_not_isFutureContinuousAt`: `𝒳'` is past continuous
  but not future continuous at `t₀`.
* `neckFlowIsometry`: `𝒳_{≠t₀}` and `𝒳'_{≠t₀}` are flow isometric (Definition 3.7).
* `neckFlow'_edist_eq_wassersteinOne`: the distance of `𝒳'₀` is `d'₀`.
* `neckFlow_isHConcentrated`, `neckFlow'_isHConcentrated`: both flows are `100`-concentrated.

Not modelled: the partial pinch of the journal (there `d'_{t₀}` collapses only one cross-sectional
sphere, here `d'₀ ≡ 0`), the topology of the slices, and any Ricci flow.

**Relation to journal Examples 3.49 and 4.12.** On the times `t ≤ 0`, `𝒳` is flow isometric to
the non-Hausdorff flow `nonHausdorffFlow` of Example 3.49 with `X*` the two-point slice and
`x* = plus` (`neckFlowPastIsometry`): one point before `0`, the two-point slice at `0`, and
point-mass kernels into the past. So the failure of past continuity at `t₀` is the total-collapse
mechanism of Example 4.12, not the journal's partial pinch described above. What is specific to
Example 4.13 here is the diffusive future, future continuity at `t₀`, the failure of `𝒳'` and the
flow isometry off `t₀`.

The branch condition of `SingularBranch` is discharged trivially: in `collapseFlow` it holds by
construction (`freezeFlow_isBackwardInvariant`), so it is not exercised non-trivially here.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology

noncomputable section

namespace Bamler.MetricFlow.NeckpinchAnalogue

open Bamler Bamler.MetricFlow Bamler.TwoPointFlow

/-- The two-point slice `{-1, 1}` at distance two. -/
abbrev Y := TwoPointFlow.Slice (2 : ℝ)

/-- The smooth future: the `100`-concentrated two-point flow `X_{100,2}` over all real times. -/
abbrev G : MetricFlow.{0} (univ : Set ℝ) :=
  MetricFlow.twoPoint 100 2 constantCondition_hundred (by norm_num : (0 : ℝ) < 2) univ

/-- The base point `plus` of every slice, onto which the past collapses. -/
def base (t : (univ : Set ℝ)) : G.Slice t := plus 2

/-- The pinch time `t₀ = 0`. -/
def t₀ : (univ : Set ℝ) := ⟨0, mem_univ 0⟩

/-- **The journal's `𝒳` (abstract analogue).** The two-point slice at every time `t ≥ 0` and a
single point at every time `t < 0`. -/
abbrev neckFlow : MetricFlow.{0} (univ : Set ℝ) := G.collapseFlow base (isUpperSet_Ici (0 : ℝ))

/-- **The journal's `𝒳'` (abstract analogue).** The two-point slice at every time `t > 0` and a
single point at every time `t ≤ 0`. -/
abbrev neckFlow' : MetricFlow.{0} (univ : Set ℝ) := G.collapseFlow base (isUpperSet_Ioi (0 : ℝ))

/-! ### The stationary conjugate heat flow -/

section Stationary

variable {A : Set ℝ} (hA : IsUpperSet A)

/-- A point of the full two-point slice at a time of `A`. -/
private def liftPoint {t : (univ : Set ℝ)} (ht : (t : ℝ) ∈ A) (y : Y) :
    (G.collapseFlow base hA).Slice t :=
  ⟨y, Or.inl ht⟩

open Classical in
/-- The stationary probabilities: uniform on the two-point slices, the point mass on the
one-point slices. -/
def stationaryProbability (t : (univ : Set ℝ)) :
    ProbabilityMeasure ((G.collapseFlow base hA).Slice t) :=
  if h : (t : ℝ) ∈ A then uniformPair (liftPoint hA h (plus 2)) (liftPoint hA h (minus 2))
  else (Measure.dirac (collapseBase hA t)).toProbabilityMeasure

private theorem stationaryProbability_of_mem {t : (univ : Set ℝ)} (ht : (t : ℝ) ∈ A) :
    stationaryProbability hA t =
      uniformPair (liftPoint hA ht (plus 2)) (liftPoint hA ht (minus 2)) := by
  unfold stationaryProbability
  split_ifs
  rfl

private theorem stationaryProbability_of_notMem {t : (univ : Set ℝ)} (ht : (t : ℝ) ∉ A) :
    (stationaryProbability hA t : Measure ((G.collapseFlow base hA).Slice t)) =
      Measure.dirac (collapseBase hA t) := by
  unfold stationaryProbability
  split_ifs
  exact Measure.coe_toProbabilityMeasure _

/-- Inclusion maps the stationary probability at a time of `A` to the uniform probability. -/
private theorem map_stationaryProbability {t : (univ : Set ℝ)} (ht : (t : ℝ) ∈ A) :
    (stationaryProbability hA t : Measure ((G.collapseFlow base hA).Slice t)).map Subtype.val =
      (TerminalRetentionCounterexample.m : Measure Y) := by
  have hm := ((G.freezeFlow base hA).branchFlow_measurableEmbedding _
    (isClosed_pointedSliceSet (F := G.freezeFlow base hA) base A)
    (freezeFlow_isBackwardInvariant hA) t).measurable
  rw [stationaryProbability_of_mem hA ht, coe_uniformPair]
  exact (Measure.map_add _ _ hm).trans (congrArg₂ (· + ·)
    ((Measure.map_smul _ hm.aemeasurable).trans (congrArg _ (Measure.map_dirac' hm _)))
    ((Measure.map_smul _ hm.aemeasurable).trans (congrArg _ (Measure.map_dirac' hm _))))

/-- The stationary probabilities form a conjugate heat flow. -/
private theorem stationary_reproduction (s t : (univ : Set ℝ)) (hst : s ≤ t) :
    (stationaryProbability hA s : Measure ((G.collapseFlow base hA).Slice s)) =
      (G.collapseFlow base hA).kernel s t hst ∘ₘ
        (stationaryProbability hA t : Measure ((G.collapseFlow base hA).Slice t)) := by
  by_cases hs : (s : ℝ) ∈ A
  · have ht : (t : ℝ) ∈ A := hA (show (s : ℝ) ≤ t from hst) hs
    apply (MeasurableEmbedding.subtype_coe
      (isClosed_pointedSliceSet (F := G) base A s).measurableSet).map_injective
    refine (map_stationaryProbability hA hs).trans ?_
    refine Eq.trans ?_ ((G.freezeFlow base hA).branchFlow_map_comp _ _ _ s t hst _).symm
    rw [freezeFlow_kernel, freezeKernel_of_mem_or_eq hst (Or.inl hs)]
    refine (TerminalRetentionCounterexample.kernel_uniform _ (sub_nonneg.mpr hst)).symm.trans
      (congrArg (fun ν => G.kernel s t hst ∘ₘ ν) ?_)
    exact (map_stationaryProbability hA ht).symm
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [(G.collapseFlow base hA).kernel_refl, Measure.id_comp]
    · rw [collapseFlow_comp_of_notMem hA hlt hs, stationaryProbability_of_notMem hA hs]

/-- **The stationary conjugate heat flow** of the past-collapsed two-point flow. -/
def stationaryFlow : (G.collapseFlow base hA).ConjugateHeatFlow where
  probability := stationaryProbability hA
  reproduction := stationary_reproduction hA

/-- The two points of a two-point slice are at distance two. -/
private theorem edist_liftPoint {t : (univ : Set ℝ)} (ht : (t : ℝ) ∈ A) :
    edist (liftPoint hA ht (plus 2)) (liftPoint hA ht (minus 2)) = ENNReal.ofReal 2 :=
  edist_swap (by norm_num) (plus 2)

/-- Independent mean distance of the stationary flow at a time of `A`. -/
private theorem stationary_meanDistance_of_mem {t : (univ : Set ℝ)} (ht : (t : ℝ) ∈ A) :
    (metricMeanDistance (stationaryProbability hA t : Measure ((G.collapseFlow base hA).Slice t))
      (stationaryProbability hA t)).toReal = 1 := by
  rw [stationaryProbability_of_mem hA ht, metricMeanDistance_uniformPair, edist_liftPoint,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Independent mean distance of the stationary flow at a time outside `A`. -/
private theorem stationary_meanDistance_of_notMem {t : (univ : Set ℝ)} (ht : (t : ℝ) ∉ A) :
    (metricMeanDistance (stationaryProbability hA t : Measure ((G.collapseFlow base hA).Slice t))
      (stationaryProbability hA t)).toReal = 0 := by
  rw [stationaryProbability_of_notMem hA ht, metricMeanDistance_dirac_self]
  rfl

/-- The stationary flow has finite variance at every time. -/
private theorem stationary_variance_ne_top (t : (univ : Set ℝ)) :
    metricVariance (stationaryProbability hA t : Measure ((G.collapseFlow base hA).Slice t))
      (stationaryProbability hA t) ≠ ∞ := by
  by_cases ht : (t : ℝ) ∈ A
  · rw [stationaryProbability_of_mem hA ht]
    exact metricVariance_uniformPair_ne_top _ _
  · rw [stationaryProbability_of_notMem hA ht, metricVariance_dirac_dirac, edist_self]
    simp

/-- The stationary probability has full support at every time of `A`. -/
private theorem stationary_support {t : (univ : Set ℝ)} (ht : (t : ℝ) ∈ A) :
    (stationaryProbability hA t : Measure ((G.collapseFlow base hA).Slice t)).support = univ := by
  rw [stationaryProbability_of_mem hA ht]
  apply Measure.support_eq_univ_of_singleton_pos
  intro x
  have hx : x ∈ ({x} : Set ((G.collapseFlow base hA).Slice t)) := mem_singleton x
  rw [coe_uniformPair, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  rcases eq_or_eq_swap (plus 2) x.val with h | h
  · have hxe : x = liftPoint hA ht (plus 2) := Subtype.ext h
    rw [← hxe, Measure.dirac_apply_of_mem hx]
    simp only [smul_eq_mul, mul_one]
    exact (show (0 : ℝ≥0∞) < 1 / 2 by norm_num).trans_le (le_add_right le_rfl)
  · rw [swap_plus] at h
    have hxe : x = liftPoint hA ht (minus 2) := Subtype.ext h
    rw [← hxe, Measure.dirac_apply_of_mem hx]
    simp only [smul_eq_mul, mul_one]
    exact (show (0 : ℝ≥0∞) < 1 / 2 by norm_num).trans_le (le_add_left le_rfl)

end Stationary

/-! ### Concentration -/

/-- The two-point future is `100`-concentrated. -/
private theorem G_isHConcentrated : G.IsHConcentrated 100 :=
  twoPoint_isHConcentrated_of_le (by norm_num)

/-- `𝒳` is `100`-concentrated. -/
theorem neckFlow_isHConcentrated : neckFlow.IsHConcentrated 100 :=
  G_isHConcentrated.collapseFlow _

/-- `𝒳'` is `100`-concentrated. -/
theorem neckFlow'_isHConcentrated : neckFlow'.IsHConcentrated 100 :=
  G_isHConcentrated.collapseFlow _

/-! ### The journal's `𝒳`: future but not past continuous -/

/-- **Journal Example 4.13, first claim (abstract analogue).** `𝒳` is future continuous at the
pinch time, verified as in the journal through Theorem 4.9(b): the stationary flow has full
support at `t₀`, finite variance and constant mean distance on the future of `t₀`. -/
theorem neckFlow_isFutureContinuousAt : neckFlow.IsFutureContinuousAt t₀ := by
  have hsub : (univ : Set ℝ) ∩ Ici ((t₀ : (univ : Set ℝ)) : ℝ) ⊆ univ := inter_subset_left
  have hmem (t : ((univ : Set ℝ) ∩ Ici ((t₀ : (univ : Set ℝ)) : ℝ) : Set ℝ)) :
      ((⟨t, hsub t.2⟩ : (univ : Set ℝ)) : ℝ) ∈ Ici (0 : ℝ) := t.2.2
  apply (neckFlow.restrict hsub).isTimeContinuousAt_of_fullSupport_conjugateHeatFlow
    (neckFlow_isHConcentrated.restrict neckFlow hsub)
    ((stationaryFlow (isUpperSet_Ici (0 : ℝ))).restrict neckFlow hsub)
  · exact fun T => stationary_variance_ne_top _ _
  · exact stationary_support _ (mem_Ici.mpr le_rfl)
  · have hconst : (fun t : ((univ : Set ℝ) ∩ Ici ((t₀ : (univ : Set ℝ)) : ℝ) : Set ℝ) =>
        (metricMeanDistance
          ((((stationaryFlow (isUpperSet_Ici (0 : ℝ))).restrict neckFlow hsub).probability t :
            Measure ((neckFlow.restrict hsub).Slice t)))
          (((stationaryFlow (isUpperSet_Ici (0 : ℝ))).restrict neckFlow hsub).probability t)
          ).toReal) = fun _ => 1 :=
      funext fun t => stationary_meanDistance_of_mem _ (hmem t)
    rw [hconst]
    exact continuousAt_const

/-- Strictly before the pinch, every conjugate heat kernel of `𝒳` is the point mass at the base
point. -/
private theorem neckFlow_kernel_past (t : (univ : Set ℝ)) (ht : (t : ℝ) < 0)
    (x : neckFlow.Slice t₀) :
    neckFlow.kernel t t₀ ht.le x = Measure.dirac (collapseBase _ t) :=
  collapseFlow_kernel_of_notMem _ (s := t) (t := t₀) ht (not_le.mpr ht) x

/-- **The violated criterion of journal Theorem 4.9.** Two points of `𝒳₀` at distance `2` have
conjugate heat kernels at `W₁`-distance zero at every earlier time, so
`lim_{t ↗ t₀} d_{W₁}(ν_{x₁;t}, ν_{x₂;t}) = 0 ≠ 2 = d_{t₀}(x₁, x₂)`. -/
theorem neckFlow_pastCriterion_fails :
    ∃ x₁ x₂ : neckFlow.Slice t₀, edist x₁ x₂ = ENNReal.ofReal 2 ∧
      ∀ (t : (univ : Set ℝ)) (ht : (t : ℝ) < 0),
        wassersteinOnePrimal (neckFlow.kernelProbability t t₀ ht.le x₁)
          (neckFlow.kernelProbability t t₀ ht.le x₂) = 0 := by
  have h0 : ((t₀ : (univ : Set ℝ)) : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  refine ⟨liftPoint _ h0 (plus 2), liftPoint _ h0 (minus 2), edist_liftPoint _ h0, ?_⟩
  intro t ht
  have he : neckFlow.kernelProbability t t₀ ht.le (liftPoint _ h0 (plus 2)) =
      neckFlow.kernelProbability t t₀ ht.le (liftPoint _ h0 (minus 2)) := by
    apply Subtype.ext
    change neckFlow.kernel t t₀ ht.le _ = neckFlow.kernel t t₀ ht.le _
    rw [neckFlow_kernel_past t ht, neckFlow_kernel_past t ht]
  rw [he, wassersteinOnePrimal_self]

/-- **Journal Example 4.13, second claim (abstract analogue).** `𝒳` is not past continuous at
the pinch time. As in the journal, this follows from the failed criterion
`neckFlow_pastCriterion_fails` through the corrected (4.22) criterion
`isPastContinuousAt_iff_tendsto_kernelDistance_left` of Theorem 4.9: past continuity would force
`d_{W₁}(ν_{x₁;t}, ν_{x₂;t}) → d_{t₀}(x₁, x₂) = 2` as `t ↗ t₀`, but the `W₁`-distance is `0`. -/
theorem neckFlow_not_isPastContinuousAt : ¬ neckFlow.IsPastContinuousAt t₀ := by
  intro hc
  obtain ⟨x₁, x₂, hd, hW⟩ := neckFlow_pastCriterion_fails
  have h := (neckFlow.isPastContinuousAt_iff_tendsto_kernelDistance_left
    neckFlow_isHConcentrated t₀).mp hc x₁ x₂
  have hdist : dist x₁ x₂ = 2 := by
    rw [dist_edist, hd, ENNReal.toReal_ofReal (by norm_num)]
  rw [hdist] at h
  have hzero : ∀ᶠ s : ↥((univ : Set ℝ) ∩ Iic (0 : ℝ)) in
      comap (fun s : ↥((univ : Set ℝ) ∩ Iic (0 : ℝ)) => (s : ℝ)) (𝓝[<] (0 : ℝ)),
      (wassersteinOnePrimal
        (neckFlow.kernelProbability ⟨(s : ℝ), s.property.1⟩ t₀ s.property.2 x₁)
        (neckFlow.kernelProbability ⟨(s : ℝ), s.property.1⟩ t₀ s.property.2 x₂)).toReal = 0 := by
    have hmem : {s : ↥((univ : Set ℝ) ∩ Iic (0 : ℝ)) | (s : ℝ) < 0} ∈
        comap (fun s : ↥((univ : Set ℝ) ∩ Iic (0 : ℝ)) => (s : ℝ)) (𝓝[<] (0 : ℝ)) :=
      ⟨Iio 0, self_mem_nhdsWithin, fun s hs => hs⟩
    filter_upwards [hmem] with s hs
    rw [hW ⟨(s : ℝ), s.property.1⟩ hs]
    rfl
  have : (comap (fun s : ↥((univ : Set ℝ) ∩ Iic (0 : ℝ)) => (s : ℝ))
      (𝓝[<] (0 : ℝ))).NeBot := by
    apply comap_neBot
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨⟨-(ε / 2), mem_univ _, by
      change -(ε / 2) ≤ 0
      linarith⟩, hball ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
      linarith
    · change -(ε / 2) < 0
      linarith
  have h0 := tendsto_nhds_unique (h.congr' (hzero.mono fun _ h => h)) tendsto_const_nhds
  norm_num at h0

/-! ### The journal's `𝒳'`: past but not future continuous -/

/-- **Journal Example 4.13, third claim (abstract analogue).** `𝒳'` is past continuous at the
pinch time: all its slices up to `t₀` are single points. -/
theorem neckFlow'_isPastContinuousAt : neckFlow'.IsPastContinuousAt t₀ := by
  unfold IsPastContinuousAt
  refine isTimeContinuous_of_subsingleton _ (fun t => ?_) _
  have ht : (t : ℝ) ≤ 0 := t.2.2
  exact subsingleton_collapseFlow_slice (isUpperSet_Ioi (0 : ℝ))
    (show ((⟨t, mem_univ _⟩ : (univ : Set ℝ)) : ℝ) ∉ Ioi (0 : ℝ) from not_lt.mpr ht)

/-- **Journal Example 4.13, fourth claim (abstract analogue).** `𝒳'` is not future continuous at
the pinch time: the stationary flow has mean distance `0` at `t₀` and `1` at every later time. -/
theorem neckFlow'_not_isFutureContinuousAt : ¬ neckFlow'.IsFutureContinuousAt t₀ := by
  intro h
  have hsub : (univ : Set ℝ) ∩ Ici ((t₀ : (univ : Set ℝ)) : ℝ) ⊆ univ := inter_subset_left
  have hJI : (univ : Set ℝ) ∩ Ici ((t₀ : (univ : Set ℝ)) : ℝ) ⊆
      (univ : Set ℝ) ∩ Ici ((t₀ : (univ : Set ℝ)) : ℝ) := subset_rfl
  have h₀ : ((t₀ : (univ : Set ℝ)) : ℝ) ∈ (univ : Set ℝ) ∩ Ici ((t₀ : (univ : Set ℝ)) : ℝ) :=
    ⟨mem_univ _, mem_Ici.mpr le_rfl⟩
  let μ := ((stationaryFlow (isUpperSet_Ioi (0 : ℝ))).restrict neckFlow' hsub).restrict
    (neckFlow'.restrict hsub) hJI
  have hc := h _ hJI h₀ μ (fun T => stationary_variance_ne_top _ _)
  refine absurd (tendsto_nhds_unique_of_frequently_eq hc (tendsto_const_nhds (x := (1 : ℝ)))
    (Metric.nhds_basis_ball.frequently_iff.mpr fun ε hε => ?near)) ?jump
  case jump =>
    change (metricMeanDistance (stationaryProbability (isUpperSet_Ioi (0 : ℝ)) t₀ :
        Measure ((neckFlow').Slice t₀)) (stationaryProbability (isUpperSet_Ioi (0 : ℝ)) t₀)).toReal
      ≠ 1
    rw [stationary_meanDistance_of_notMem (isUpperSet_Ioi (0 : ℝ))
      (show ((t₀ : (univ : Set ℝ)) : ℝ) ∉ Ioi (0 : ℝ) from
        fun h => lt_irrefl (0 : ℝ) (mem_Ioi.mp h))]
    exact zero_ne_one
  case near =>
    refine ⟨⟨ε / 2, mem_univ _, mem_Ici.mpr (by change (0 : ℝ) ≤ ε / 2; linarith)⟩, ?_, ?_⟩
    · change dist (ε / 2) (0 : ℝ) < ε
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    · exact stationary_meanDistance_of_mem _ (show (0 : ℝ) < ε / 2 by linarith)

/-- The time-`t₀` slice of `𝒳'` is a single point. -/
theorem neckFlow'_subsingleton_slice : Subsingleton (neckFlow'.Slice t₀) :=
  subsingleton_collapseFlow_slice _ (show ¬ (0 : ℝ) < 0 from lt_irrefl 0)

/-- **The distance of `𝒳'₀` is the journal's `d'_{t₀}`.** For all points `y₁, y₂` of `𝒳'₀` and
all points `x₁, x₂` of `𝒳₀`, at every earlier time `t`,
`d'_{t₀}(y₁, y₂) = d_{W₁}(ν_{x₁;t}, ν_{x₂;t})`, so `d'_{t₀}` is the limit as `t ↗ t₀`. -/
theorem neckFlow'_edist_eq_wassersteinOne (y₁ y₂ : neckFlow'.Slice t₀)
    (x₁ x₂ : neckFlow.Slice t₀) (t : (univ : Set ℝ)) (ht : (t : ℝ) < 0) :
    edist y₁ y₂ = wassersteinOnePrimal (neckFlow.kernelProbability t t₀ ht.le x₁)
      (neckFlow.kernelProbability t t₀ ht.le x₂) := by
  have hy : y₁ = y₂ := neckFlow'_subsingleton_slice.elim y₁ y₂
  have he : neckFlow.kernelProbability t t₀ ht.le x₁ =
      neckFlow.kernelProbability t t₀ ht.le x₂ := by
    apply Subtype.ext
    change neckFlow.kernel t t₀ ht.le _ = neckFlow.kernel t t₀ ht.le _
    rw [neckFlow_kernel_past t ht, neckFlow_kernel_past t ht]
  rw [hy, he, edist_self, wassersteinOnePrimal_self]

/-! ### `𝒳_{≠t₀}` and `𝒳'_{≠t₀}` are flow isometric -/

/-- The times other than the pinch time. -/
def offPinch : Set ℝ := {t | t ≠ 0}

/-- Away from the pinch time the slices of `𝒳` and `𝒳'` are the same set. -/
private def offPinchSlice (t : offPinch) :
    (neckFlow.restrict (subset_univ offPinch)).Slice t ≃ᵢ
      (neckFlow'.restrict (subset_univ offPinch)).Slice t where
  toFun x := ⟨x.val, x.property.imp_left fun h =>
    mem_Ioi.mpr (lt_of_le_of_ne (mem_Ici.mp h) (Ne.symm (show (t : ℝ) ≠ 0 from t.2)))⟩
  invFun y := ⟨y.val, y.property.imp_left fun h => mem_Ici.mpr (le_of_lt (mem_Ioi.mp h))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-- **Journal Example 4.13: `𝒳_{≠t₀}` and `𝒳'_{≠t₀}` are flow isometric** (abstract analogue),
by slice maps that are the identity on points. -/
def neckFlowIsometry :
    FlowIsometry (neckFlow.restrict (subset_univ offPinch))
      (neckFlow'.restrict (subset_univ offPinch)) where
  slice := offPinchSlice
  map_kernel s t hst x := by
    have hs : ((s : ℝ) ∈ Ici (0 : ℝ)) ↔ ((s : ℝ) ∈ Ioi (0 : ℝ)) :=
      ⟨fun h => mem_Ioi.mpr (lt_of_le_of_ne (mem_Ici.mp h) (Ne.symm (show (s : ℝ) ≠ 0 from s.2))),
        fun h => mem_Ici.mpr (le_of_lt (mem_Ioi.mp h))⟩
    apply (MeasurableEmbedding.subtype_coe (isClosed_pointedSliceSet (F := G) base (Ioi (0 : ℝ))
      ⟨s, mem_univ _⟩).measurableSet).map_injective
    exact (Measure.map_map measurable_subtype_coe (offPinchSlice s).continuous.measurable).trans
      ((collapseFlow_map_kernel (isUpperSet_Ici (0 : ℝ)) ⟨s, mem_univ _⟩ ⟨t, mem_univ _⟩
        hst x).trans ((DFunLike.congr_fun (freezeKernel_congr (F := G) (b := base)
          (s := ⟨s, mem_univ _⟩) (t := ⟨t, mem_univ _⟩) hst hs) x.val).trans
        (collapseFlow_map_kernel (isUpperSet_Ioi (0 : ℝ)) ⟨s, mem_univ _⟩ ⟨t, mem_univ _⟩ hst
          (offPinchSlice t x)).symm))

/-! ### `𝒳` up to the pinch time is the flow of journal Examples 3.49 and 4.12 -/

/-- Up to time zero, a point lies in the pointed slice of `𝒳` exactly when it lies in the slice
of journal Example 3.49 with `X*` the two-point slice and `x* = plus`. -/
private theorem mem_pastSlice_iff {t : ℝ} (ht : t ≤ 0) (y : Y) :
    (0 ≤ t ∨ y = plus 2) ↔ y ∈ nonHausdorffSliceSet Y (plus 2) t := by
  rw [mem_nonHausdorffSliceSet_iff ht]
  exact or_congr_left ⟨fun h => le_antisymm ht h, fun h => h.ge⟩

/-- Up to time zero the slices of `𝒳` are the slices of journal Example 3.49. -/
private def pastSlice (t : Iic (0 : ℝ)) :
    (neckFlow.restrict (subset_univ (Iic (0 : ℝ)))).Slice t ≃ᵢ
      (nonHausdorffFlow Y (plus 2)).Slice t where
  toFun x := ⟨x.val, (mem_pastSlice_iff t.2 x.val).mp x.property⟩
  invFun y := ⟨y.val, (mem_pastSlice_iff t.2 y.val).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-- **`𝒳` up to the pinch time is the non-Hausdorff flow of journal Examples 3.49 and 4.12**,
with `X*` the two-point slice and `x* = plus`, by slice maps that are the identity on points.
So the failure of past continuity of `𝒳` at `t₀` is the mechanism of Example 4.12. -/
def neckFlowPastIsometry :
    FlowIsometry (neckFlow.restrict (subset_univ (Iic (0 : ℝ))))
      (nonHausdorffFlow Y (plus 2)) where
  slice := pastSlice
  map_kernel s t hst x := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [(neckFlow.restrict _).kernel_refl, (nonHausdorffFlow Y (plus 2)).kernel_refl,
        Kernel.id_apply, Kernel.id_apply]
      exact Measure.map_dirac' (pastSlice s).continuous.measurable x
    · have hs : (s : ℝ) < 0 := lt_of_lt_of_le hlt t.2
      rw [nonHausdorffFlow_kernel_of_lt s t hlt]
      refine (congrArg (fun m => m.map (pastSlice s))
        (collapseFlow_kernel_of_notMem (isUpperSet_Ici (0 : ℝ)) (s := ⟨s, mem_univ _⟩)
          (t := ⟨t, mem_univ _⟩) hlt (not_le.mpr hs) x)).trans ?_
      exact (Measure.map_dirac' (pastSlice s).continuous.measurable _).trans rfl

end Bamler.MetricFlow.NeckpinchAnalogue
