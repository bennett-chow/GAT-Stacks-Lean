/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationSpatialSeries

/-! # Spatial Fubini and Tonelli for the retained-time FTC

The gap bounds are spatial L¹ bounds for the true endpoint increments. No
pointwise common gap-cost function is an input.
-/
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- Spatial L¹ control supplies the pointwise summability needed for temporal
FTC almost everywhere. The retained derivative is handled by product Fubini. -/
theorem timeGap_ae_FTC_of_spatial_L1
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {S : Set ℝ} (hS : IsCompact S) {F d : ℝ → X → ℝ} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hsub : S ⊆ Icc a b)
    (hreg : ∀ᵐ x ∂μ, ContinuousOn (fun t => F t x) S ∧
      ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) →
        HasDerivWithinAt (fun u => F u x) (d t x) S t)
    (hd : Integrable (fun z : ℝ × X => d z.1 z.2) ((volume.restrict S).prod μ))
    (hinc : ∀ p : timeGapEndpointPairs S, Integrable (fun x => F p.1.2 x - F p.1.1 x) μ)
    (hsum : Summable (fun p : timeGapEndpointPairs S => ∫ x, ‖F p.1.2 x - F p.1.1 x‖ ∂μ)) :
    ∀ᵐ x ∂μ,
      IntervalIntegrable (timeGapInterpolateDerivative S (fun t => F t x) (fun t => d t x))
        volume a b ∧
      (∫ t in a..b, timeGapInterpolateDerivative S (fun u => F u x) (fun u => d u x) t) =
        F b x - F a x ∧
      (∫ t in S, d t x) + ∑' p : timeGapEndpointPairs S, (F p.1.2 x - F p.1.1 x) =
        F b x - F a x := by
  have : Countable (timeGapEndpointPairs S) := (timeGapEndpointPairs_countable hS).to_subtype
  have hpoint := timeGap_ae_summable_of_spatial_L1 hinc hsum
  filter_upwards [hreg, hd.prod_left_ae, hpoint] with x hx hdx hsumx
  have hsumx' : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 x - F p.1.1 x|) := by
    simpa only [Real.norm_eq_abs] using hsumx
  exact ⟨timeGapInterpolateDerivative_intervalIntegrable hS ha hb hab hsub hdx hsumx',
    timeGapInterpolate_integral_eq_sub_of_summable_increments hS ha hb hab hsub hx.1 hx.2
      hdx hsumx',
    timeGap_retained_integral_add_gap_increments hS ha hb hab hsub hx.1 hx.2 hdx hsumx'⟩

/-- The spatially integrated temporal identity on retained times includes the
sum of the true signed good-gap endpoint contributions. Endpoint integrability
is a conclusion, derived from retained L¹ control and the gap L¹ sum. -/
theorem timeGap_integrated_retained_identity_of_spatial_L1
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {S : Set ℝ} (hS : IsCompact S) {F d : ℝ → X → ℝ} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hsub : S ⊆ Icc a b)
    (hreg : ∀ᵐ x ∂μ, ContinuousOn (fun t => F t x) S ∧
      ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) →
        HasDerivWithinAt (fun u => F u x) (d t x) S t)
    (hd : Integrable (fun z : ℝ × X => d z.1 z.2) ((volume.restrict S).prod μ))
    (hinc : ∀ p : timeGapEndpointPairs S, Integrable (fun x => F p.1.2 x - F p.1.1 x) μ)
    (hsum : Summable (fun p : timeGapEndpointPairs S => ∫ x, ‖F p.1.2 x - F p.1.1 x‖ ∂μ)) :
    Integrable (fun x => F b x - F a x) μ ∧
      (∫ t in S, ∫ x, d t x ∂μ) +
        ∑' p : timeGapEndpointPairs S, (∫ x, F p.1.2 x - F p.1.1 x ∂μ) =
        ∫ x, F b x - F a x ∂μ := by
  have : Countable (timeGapEndpointPairs S) := (timeGapEndpointPairs_countable hS).to_subtype
  have hae := timeGap_ae_FTC_of_spatial_L1 hS ha hb hab hsub hreg hd hinc hsum
  have heq : (fun x => (∫ t in S, d t x) +
      ∑' p : timeGapEndpointPairs S, (F p.1.2 x - F p.1.1 x)) =ᵐ[μ]
      (fun x => F b x - F a x) := hae.mono (fun _ hx => hx.2.2)
  have hr : Integrable (fun x => ∫ t in S, d t x) μ := hd.integral_prod_right
  have hg := timeGap_integrable_spatial_tsum hinc hsum
  refine ⟨(hr.add hg).congr heq, ?_⟩
  calc
    _ = (∫ x, (∫ t in S, d t x) ∂μ) +
        ∫ x, ∑' p : timeGapEndpointPairs S, (F p.1.2 x - F p.1.1 x) ∂μ := by
      rw [integral_integral_swap hd, integral_tsum_of_summable_integral_norm hinc hsum]
    _ = ∫ x, (∫ t in S, d t x) +
        ∑' p : timeGapEndpointPairs S, (F p.1.2 x - F p.1.1 x) ∂μ := (integral_add hr hg).symm
    _ = _ := integral_congr_ae heq

/-- Bounds in spatial L¹ by a summable scalar gap budget suffice. These are
integrated increment bounds and require no common per-point cost. -/
theorem timeGap_integrated_retained_identity_of_spatial_gap_budget
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {S : Set ℝ} (hS : IsCompact S) {F d : ℝ → X → ℝ} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hsub : S ⊆ Icc a b)
    (hreg : ∀ᵐ x ∂μ, ContinuousOn (fun t => F t x) S ∧
      ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) →
        HasDerivWithinAt (fun u => F u x) (d t x) S t)
    (hd : Integrable (fun z : ℝ × X => d z.1 z.2) ((volume.restrict S).prod μ))
    (hinc : ∀ p : timeGapEndpointPairs S, Integrable (fun x => F p.1.2 x - F p.1.1 x) μ)
    {c : timeGapEndpointPairs S → ℝ} (hc : Summable c)
    (hcost : ∀ p : timeGapEndpointPairs S, (∫ x, ‖F p.1.2 x - F p.1.1 x‖ ∂μ) ≤ c p) :
    Integrable (fun x => F b x - F a x) μ ∧
      (∫ t in S, ∫ x, d t x ∂μ) +
        ∑' p : timeGapEndpointPairs S, (∫ x, F p.1.2 x - F p.1.1 x ∂μ) =
        ∫ x, F b x - F a x ∂μ :=
  timeGap_integrated_retained_identity_of_spatial_L1 hS ha hb hab hsub hreg hd hinc
    (Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hcost hc)

end RicciFlow.VolumeDichotomy
