/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.BackwardCoupling
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
/-! # Canonical coupling with arbitrary time order
The given time order determines the product coordinates. Chronological backward
couplings are swapped when necessary. Ambient orientation preserves their cost.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The canonical backward coupling, ordered by the two supplied times rather
than chronologically. -/
noncomputable def ConjugateHeatFlow.couplingBetween
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) :
    Measure (F.Slice s × F.Slice t) :=
  if h : s ≤ t then μ.backwardCoupling F s t h
  else (μ.backwardCoupling F t s (le_of_not_ge h)).map Prod.swap

/-- The two-time canonical measure has the prescribed probability marginals. -/
theorem ConjugateHeatFlow.couplingBetween_isCoupling
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) :
    (μ.couplingBetween F s t).IsCoupling
      (μ.probability s : Measure (F.Slice s)) (μ.probability t : Measure (F.Slice t)) := by
  unfold couplingBetween
  split_ifs with h
  · exact μ.backwardCoupling_isCoupling F s t h
  · exact (μ.backwardCoupling_isCoupling F t s (le_of_not_ge h)).swap

/-- The canonical measure between any two times is a probability. -/
instance ConjugateHeatFlow.couplingBetween_isProbabilityMeasure
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I) :
    IsProbabilityMeasure (μ.couplingBetween F s t) :=
  (μ.couplingBetween_isCoupling F s t).isProbabilityMeasure

end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Orient a chronological common embedding according to the supplied time order. -/
noncomputable def orientCommonEmbedding (F : MetricFlow.{u} I) (s t : I)
    (a : Metric.CommonEmbedding (F.Slice (min s t)) (F.Slice (max s t))) :
    Metric.CommonEmbedding (F.Slice s) (F.Slice t) where
  Space := a.Space
  metric := a.metric
  complete := a.complete
  separable := a.separable
  measurableSpace := a.measurableSpace
  borelSpace := a.borelSpace
  left x := if h : s ≤ t then a.left (F.sliceCongr (min_eq_left h).symm x)
    else a.right (F.sliceCongr (max_eq_left (le_of_not_ge h)).symm x)
  right y := if h : s ≤ t then a.right (F.sliceCongr (max_eq_right h).symm y)
    else a.left (F.sliceCongr (min_eq_right (le_of_not_ge h)).symm y)
  isometry_left := by
    by_cases h : s ≤ t
    · simp only [dite_eq_left h]
      exact a.isometry_left.comp (F.sliceCongr _).isometry
    · simp only [dite_eq_right h]
      exact a.isometry_right.comp (F.sliceCongr _).isometry
  isometry_right := by
    by_cases h : s ≤ t
    · simp only [dite_eq_left h]
      exact a.isometry_right.comp (F.sliceCongr _).isometry
    · simp only [dite_eq_right h]
      exact a.isometry_left.comp (F.sliceCongr _).isometry

/-- Relabelling equal times preserves every nonnegative canonical-coupling integral. -/
theorem ConjugateHeatFlow.lintegral_backwardCoupling_congr
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    {s t s' t' : I} (hs : s' = s) (ht : t' = t) (hst : s ≤ t) (hst' : s' ≤ t')
    (f : F.Slice s' × F.Slice t' → ℝ≥0∞) :
    (∫⁻ p, f (F.sliceCongr hs.symm p.1, F.sliceCongr ht.symm p.2)
      ∂μ.backwardCoupling F s t hst) =
      ∫⁻ p, f p ∂μ.backwardCoupling F s' t' hst' := by
  subst s'
  subst t'
  rfl
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Reordering the embeddings and the canonical coupling preserves the cost. -/
theorem ConjugateHeatFlow.lintegral_orientCommonEmbedding
    (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (s t : I)
    (a : Metric.CommonEmbedding (F.Slice (min s t)) (F.Slice (max s t))) :
    (∫⁻ p, edist ((F.orientCommonEmbedding s t a).left p.1)
      ((F.orientCommonEmbedding s t a).right p.2) ∂μ.couplingBetween F s t) =
    ∫⁻ p, edist (a.left p.1) (a.right p.2)
      ∂μ.backwardCoupling F (min s t) (max s t) min_le_max := by
  change (∫⁻ p, edist (show a.Space from (F.orientCommonEmbedding s t a).left p.1)
    (show a.Space from (F.orientCommonEmbedding s t a).right p.2)
    ∂μ.couplingBetween F s t) = _
  by_cases h : s ≤ t
  · have hh := μ.lintegral_backwardCoupling_congr F (min_eq_left h) (max_eq_right h)
      h min_le_max (fun p => edist (a.left p.1) (a.right p.2))
    simpa only [orientCommonEmbedding, couplingBetween, dite_eq_left h] using hh
  · have ht : t ≤ s := le_of_not_ge h
    have hh := μ.lintegral_backwardCoupling_congr F (min_eq_right ht) (max_eq_left ht)
      ht min_le_max (fun p => edist (a.left p.1) (a.right p.2))
    simp only [orientCommonEmbedding, couplingBetween, dite_eq_right h]
    have hm : Measurable (fun p : F.Slice s × F.Slice t =>
        edist (a.right (F.sliceCongr (max_eq_left ht).symm p.1))
          (a.left (F.sliceCongr (min_eq_right ht).symm p.2))) :=
      measurable_edist.comp
        (((a.isometry_right.comp (F.sliceCongr _).isometry).continuous.measurable.comp
          measurable_fst).prodMk
        ((a.isometry_left.comp (F.sliceCongr _).isometry).continuous.measurable.comp
          measurable_snd))
    rw [lintegral_map hm measurable_swap]
    exact (lintegral_congr (fun p => edist_comm _ _)).trans hh
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Relabelling slices commutes with restricting the time domain. -/
theorem sliceCongr_restrict_apply (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I)
    {s t : J} (h : s = t) (x : (F.restrict hJI).Slice s) :
    (F.restrict hJI).sliceCongr h x =
      F.sliceCongr (congrArg (Set.inclusion hJI) h) x := by
  subst t
  rfl

/-- Oriented cross-distances are unchanged by restricting the time domain. -/
theorem orientCommonEmbedding_restrict_edist (F : MetricFlow.{u} I) {J : Set ℝ}
    (hJI : J ⊆ I) (s t : J)
    (a : Metric.CommonEmbedding ((F.restrict hJI).Slice (min s t))
      ((F.restrict hJI).Slice (max s t)))
    (x : (F.restrict hJI).Slice s) (y : (F.restrict hJI).Slice t) :
    edist (((F.restrict hJI).orientCommonEmbedding s t a).left x)
      (((F.restrict hJI).orientCommonEmbedding s t a).right y) =
    edist ((F.orientCommonEmbedding (Set.inclusion hJI s) (Set.inclusion hJI t) a).left x)
      ((F.orientCommonEmbedding (Set.inclusion hJI s) (Set.inclusion hJI t) a).right y) := by
  change edist (show a.Space from ((F.restrict hJI).orientCommonEmbedding s t a).left x)
    (show a.Space from ((F.restrict hJI).orientCommonEmbedding s t a).right y) =
    edist (show a.Space from
      (F.orientCommonEmbedding (Set.inclusion hJI s) (Set.inclusion hJI t) a).left x)
    (show a.Space from
      (F.orientCommonEmbedding (Set.inclusion hJI s) (Set.inclusion hJI t) a).right y)
  by_cases h : s ≤ t
  · have hI : Set.inclusion hJI s ≤ Set.inclusion hJI t := h
    simp only [orientCommonEmbedding, dite_eq_left h, dite_eq_left hI,
      sliceCongr_restrict_apply]
  · have hI : ¬ Set.inclusion hJI s ≤ Set.inclusion hJI t := h
    simp only [orientCommonEmbedding, dite_eq_right h, dite_eq_right hI,
      sliceCongr_restrict_apply]
end Bamler.MetricFlow
