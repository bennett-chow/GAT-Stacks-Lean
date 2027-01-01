/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted), Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ClosedSliceRestriction
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.MeasureTheory.MetricVariance.Isometry

/-!
# Variance, concentration, conjugate-flow transport and time continuity for slice restriction

The transfers are proved once, for the restriction engine `restrictCarriedSlices` of
`ClosedSliceRestriction`, and specialized to `restrictClosedSlices`. `branchFlow`
(`SingularBranch`) and `ConjugateHeatFlow.restrictSupport` (`ConjugateSupportPair`) use the same
transfers.
-/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal NNReal Topology

universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)
variable (S : ∀ t : I, Set (F.Slice t)) (hS : ∀ t, IsClosed (S t))

/-! ### Closed slices carrying the backward rows -/

section Carried

variable (hAE : ∀ (s t : I) (hst : s < t) (x : S t), ∀ᵐ y ∂F.kernel s t hst.le x.val, y ∈ S s)

/-- The restriction preserves the extended variance of every pair of backward rows. -/
theorem restrictCarriedSlices_metricVariance (s t : I) (hst : s ≤ t)
    (x y : (F.restrictCarriedSlices S hS hAE).Slice t) :
    metricVariance ((F.restrictCarriedSlices S hS hAE).kernel s t hst x)
        ((F.restrictCarriedSlices S hS hAE).kernel s t hst y) =
      metricVariance (F.kernel s t hst x.val) (F.kernel s t hst y.val) :=
  (metricVariance_map_isometry (X := (F.restrictCarriedSlices S hS hAE).Slice s)
    (Y := F.Slice s) _ _ (f := Subtype.val) isometry_subtype_coe).symm.trans
    (congrArg₂ metricVariance (F.restrictCarriedSlices_map_kernel S hS hAE s t hst x)
      (F.restrictCarriedSlices_map_kernel S hS hAE s t hst y))

variable {F} in
/-- `H`-concentration passes to the restriction with the same `H`. -/
theorem IsHConcentrated.restrictCarriedSlices {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    (F.restrictCarriedSlices S hS hAE).IsHConcentrated H := by
  intro s t hst x y
  rw [F.restrictCarriedSlices_metricVariance S hS hAE s t hst x y]
  exact hF s t hst x.val y.val

/-- Inclusion transports conjugate heat flows on any common time subdomain.
No claim that intrinsic support commutes with time restriction is used. -/
noncomputable def restrictCarriedSlicesMapConjugateHeatFlow
    {J : Set ℝ} (hJI : J ⊆ I)
    (μ : ((F.restrictCarriedSlices S hS hAE).restrict hJI).ConjugateHeatFlow) :
    (F.restrict hJI).ConjugateHeatFlow where
  probability t := (μ.probability t).map Subtype.val
  reproduction s t hst := by
    change (μ.probability s).toMeasure.map Subtype.val =
      F.kernel ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst ∘ₘ
        (μ.probability t).toMeasure.map Subtype.val
    rw [μ.reproduction s t hst]
    exact F.restrictCarriedSlices_map_comp S hS hAE
      ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst (μ.probability t).toMeasure

/-- The transported probabilities are the exact subtype pushforwards. -/
theorem restrictCarriedSlicesMapConjugateHeatFlow_probability
    {J : Set ℝ} (hJI : J ⊆ I)
    (μ : ((F.restrictCarriedSlices S hS hAE).restrict hJI).ConjugateHeatFlow) (t : J) :
    (F.restrictCarriedSlicesMapConjugateHeatFlow S hS hAE hJI μ).probability t =
      (μ.probability t).map Subtype.val := rfl

/-- Time continuity on any smaller time domain is preserved. This restricts the
already constructed flow and does not identify its slices with the supports of
the time-restricted ambient flow. -/
theorem IsTimeContinuousAt.restrictCarriedSlices_restrict {J : Set ℝ} (hJI : J ⊆ I)
    (t₀ : J) (hF : (F.restrict hJI).IsTimeContinuousAt t₀) :
    ((F.restrictCarriedSlices S hS hAE).restrict hJI).IsTimeContinuousAt t₀ := by
  intro K hKJ h₀ μ hfin
  let ν := F.restrictCarriedSlicesMapConjugateHeatFlow S hS hAE (hKJ.trans hJI) μ
  have hv (t : K) : metricVariance (ν.probability t).toMeasure (ν.probability t).toMeasure =
      metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure := by
    exact metricVariance_map_isometry (μ.probability t).toMeasure (μ.probability t).toMeasure
      isometry_subtype_coe
  have hm (t : K) : metricMeanDistance (ν.probability t).toMeasure (ν.probability t).toMeasure =
      metricMeanDistance (μ.probability t).toMeasure (μ.probability t).toMeasure := by
    exact metricMeanDistance_map_isometry (μ.probability t).toMeasure (μ.probability t).toMeasure
      isometry_subtype_coe
  have hc := hF K hKJ h₀ ν (fun t => (hv t).trans_ne (hfin t))
  have hfun :
      (fun t : K => (metricMeanDistance (ν.probability t).toMeasure
        (ν.probability t).toMeasure).toReal) =
      (fun t : K => (metricMeanDistance (μ.probability t).toMeasure
        (μ.probability t).toMeasure).toReal) :=
    funext fun t => congrArg ENNReal.toReal (hm t)
  exact hfun ▸ hc

/-- Universal time continuity passes to the restriction. -/
theorem IsTimeContinuousAt.restrictCarriedSlices (t₀ : I) (hF : F.IsTimeContinuousAt t₀) :
    (F.restrictCarriedSlices S hS hAE).IsTimeContinuousAt t₀ :=
  IsTimeContinuousAt.restrictCarriedSlices_restrict F S hS hAE Subset.rfl t₀ hF

/-- One-sided past continuity passes to the restriction. -/
theorem IsPastContinuousAt.restrictCarriedSlices (t₀ : I) (hF : F.IsPastContinuousAt t₀) :
    (F.restrictCarriedSlices S hS hAE).IsPastContinuousAt t₀ :=
  IsTimeContinuousAt.restrictCarriedSlices_restrict F S hS hAE
    (show I ∩ Iic (t₀ : ℝ) ⊆ I from inter_subset_left)
    ⟨t₀, t₀.property, show (t₀ : ℝ) ≤ (t₀ : ℝ) from le_rfl⟩ hF

/-- One-sided future continuity passes to the restriction, without a commutation claim about
intrinsic supports and time restriction. -/
theorem IsFutureContinuousAt.restrictCarriedSlices (t₀ : I)
    (hF : F.IsFutureContinuousAt t₀) :
    (F.restrictCarriedSlices S hS hAE).IsFutureContinuousAt t₀ :=
  IsTimeContinuousAt.restrictCarriedSlices_restrict F S hS hAE
    (show I ∩ Ici (t₀ : ℝ) ⊆ I from inter_subset_left)
    ⟨t₀, t₀.property, show (t₀ : ℝ) ≤ (t₀ : ℝ) from le_rfl⟩ hF

end Carried

/-! ### Closed slices containing the intrinsic supports -/

variable (hSupport : ∀ t, F.sliceSupport t ⊆ S t)

/-- Inclusion transports conjugate heat flows on any common time subdomain.
No claim that intrinsic support commutes with time restriction is used. -/
noncomputable def restrictClosedSlicesMapConjugateHeatFlow
    {J : Set ℝ} (hJI : J ⊆ I)
    (μ : ((F.restrictClosedSlices S hS hSupport).restrict hJI).ConjugateHeatFlow) :
    (F.restrict hJI).ConjugateHeatFlow :=
  F.restrictCarriedSlicesMapConjugateHeatFlow S hS _ hJI μ

/-- The transported probabilities are the exact subtype pushforwards. -/
theorem restrictClosedSlicesMapConjugateHeatFlow_probability
    {J : Set ℝ} (hJI : J ⊆ I)
    (μ : ((F.restrictClosedSlices S hS hSupport).restrict hJI).ConjugateHeatFlow) (t : J) :
    (F.restrictClosedSlicesMapConjugateHeatFlow S hS hSupport hJI μ).probability t =
      (μ.probability t).map Subtype.val := rfl

/-- Time continuity on any smaller time domain is preserved. This restricts the
already constructed flow and does not identify its slices with the supports of
the time-restricted ambient flow. -/
theorem IsTimeContinuousAt.restrictClosedSlices_restrict {J : Set ℝ} (hJI : J ⊆ I)
    (t₀ : J) (hF : (F.restrict hJI).IsTimeContinuousAt t₀) :
    ((F.restrictClosedSlices S hS hSupport).restrict hJI).IsTimeContinuousAt t₀ :=
  IsTimeContinuousAt.restrictCarriedSlices_restrict F S hS _ hJI t₀ hF

/-- Universal time continuity passes to closed-slice restriction. -/
theorem IsTimeContinuousAt.restrictClosedSlices (t₀ : I) (hF : F.IsTimeContinuousAt t₀) :
    (F.restrictClosedSlices S hS hSupport).IsTimeContinuousAt t₀ :=
  IsTimeContinuousAt.restrictCarriedSlices F S hS _ t₀ hF

/-- One-sided past continuity passes to closed-slice restriction. -/
theorem IsPastContinuousAt.restrictClosedSlices (t₀ : I) (hF : F.IsPastContinuousAt t₀) :
    (F.restrictClosedSlices S hS hSupport).IsPastContinuousAt t₀ :=
  IsPastContinuousAt.restrictCarriedSlices F S hS _ t₀ hF

/-- One-sided future continuity passes to closed-slice restriction, without a
commutation claim about intrinsic supports and time restriction. -/
theorem IsFutureContinuousAt.restrictClosedSlices (t₀ : I)
    (hF : F.IsFutureContinuousAt t₀) :
    (F.restrictClosedSlices S hS hSupport).IsFutureContinuousAt t₀ :=
  IsFutureContinuousAt.restrictCarriedSlices F S hS _ t₀ hF

end Bamler.MetricFlow
