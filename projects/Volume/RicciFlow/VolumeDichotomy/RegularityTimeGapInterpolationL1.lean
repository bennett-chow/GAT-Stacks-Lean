/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationAlmostEverywhere
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationDecomposition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Summable endpoint increments control the gap derivative in L¹ -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

theorem timeGapInteriorSlope_on_gap {S : Set ℝ} (hS : IsCompact S) {F : ℝ → ℝ}
    {l r t : ℝ} (hl : l ∈ S) (hr : r ∈ S) (hgap : Disjoint S (Ioo l r))
    (ht : t ∈ Ioo l r) : timeGapInteriorSlope S F t = (F r - F l) / (r - l) := by
  obtain ⟨hleft, hright⟩ := timeGap_endpoints_on_gap hS hl hr hgap ht
  simp only [timeGapInteriorSlope, hleft, hright]

/-- A single actual gap slope is integrable on its open gap. -/
theorem timeGapInteriorSlope_integrableOn_gap {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ} {l r : ℝ} (hl : l ∈ S) (hr : r ∈ S)
    (hgap : Disjoint S (Ioo l r)) :
    IntegrableOn (timeGapInteriorSlope S F) (Ioo l r) volume := by
  have hc : IntegrableOn (fun _ : ℝ => (F r - F l) / (r - l)) (Ioo l r) volume :=
    integrableOn_const (ne_of_lt measure_Ioo_lt_top)
  exact hc.congr_fun (fun t ht => (timeGapInteriorSlope_on_gap hS hl hr hgap ht).symm)
    measurableSet_Ioo

/-- The L¹ cost of a gap slope is exactly the absolute endpoint increment. -/
theorem timeGapInteriorSlope_integral_norm_gap {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ} {l r : ℝ} (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hgap : Disjoint S (Ioo l r)) :
    ∫ t in Ioo l r, ‖timeGapInteriorSlope S F t‖ = |F r - F l| := by
  rw [setIntegral_congr_fun measurableSet_Ioo
    (fun t ht => congrArg norm (timeGapInteriorSlope_on_gap hS hl hr hgap ht))]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hlr.le, smul_eq_mul,
    Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.mpr hlr)]
  have hden : r - l ≠ 0 := ne_of_gt (sub_pos.mpr hlr)
  field_simp

/-- Summability of actual gap endpoint increments proves integrability on the
full union of gaps. The interval family and its countability were constructed. -/
theorem timeGapInteriorSlope_integrableOn_gapUnion {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ}
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    IntegrableOn (timeGapInteriorSlope S F)
      (⋃ p ∈ timeGapEndpointPairs S, Ioo p.1 p.2) volume := by
  have : Countable (timeGapEndpointPairs S) :=
    (timeGapEndpointPairs_countable hS).to_subtype
  have hi (p : timeGapEndpointPairs S) :
      IntegrableOn (timeGapInteriorSlope S F) (Ioo p.1.1 p.1.2) volume :=
    timeGapInteriorSlope_integrableOn_gap hS p.2.1 p.2.2.1 p.2.2.2.2
  have heq (p : timeGapEndpointPairs S) :
      (∫ t in Ioo p.1.1 p.1.2, ‖timeGapInteriorSlope S F t‖) = |F p.1.2 - F p.1.1| :=
    timeGapInteriorSlope_integral_norm_gap hS p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hint : Summable (fun p : timeGapEndpointPairs S =>
      ∫ t in Ioo p.1.1 p.1.2, ‖timeGapInteriorSlope S F t‖) := by
    simpa only [heq] using hsum
  simpa only [iUnion_subtype] using integrableOn_iUnion_of_summable_integral_norm hi hint

/-- The L¹ cost on all complementary intervals is the sum of their absolute
endpoint increments. -/
theorem timeGapInteriorSlope_integral_norm_gapUnion {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ}
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    ∫ t in ⋃ p ∈ timeGapEndpointPairs S, Ioo p.1 p.2, ‖timeGapInteriorSlope S F t‖ =
      ∑' p : timeGapEndpointPairs S, |F p.1.2 - F p.1.1| := by
  have : Countable (timeGapEndpointPairs S) :=
    (timeGapEndpointPairs_countable hS).to_subtype
  have hdisj : Pairwise (fun p q : timeGapEndpointPairs S =>
      Disjoint (Ioo p.1.1 p.1.2) (Ioo q.1.1 q.1.2)) :=
    (timeGapEndpointPairs_pairwiseDisjoint hS).subtype _ _
  have hint := (timeGapInteriorSlope_integrableOn_gapUnion hS hsum).norm
  have hUnion : (⋃ p : timeGapEndpointPairs S, Ioo p.1.1 p.1.2) =
      ⋃ p ∈ timeGapEndpointPairs S, Ioo p.1 p.2 := iUnion_subtype _ _
  rw [← hUnion] at hint ⊢
  rw [integral_iUnion (fun _ => measurableSet_Ioo) hdisj hint]
  apply tsum_congr
  intro p
  exact timeGapInteriorSlope_integral_norm_gap hS p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

/-- The countable retained gap endpoints have no effect on the retained part
of the derivative's integral. -/
theorem timeGapInterpolateDerivative_ae_restrict_retained {S : Set ℝ} (hS : IsCompact S)
    (F d : ℝ → ℝ) :
    timeGapInterpolateDerivative S F d =ᵐ[volume.restrict S] d := by
  filter_upwards [ae_restrict_of_ae (timeGapInterpolateDerivative_ae_eq_on_retained S F d),
    ae_restrict_mem hS.isClosed.measurableSet] with t ht htS
  exact ht htS

theorem timeGapInterpolateDerivative_integrableOn_retained {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} (hd : IntegrableOn d S volume) :
    IntegrableOn (timeGapInterpolateDerivative S F d) S volume :=
  hd.congr_fun_ae (timeGapInterpolateDerivative_ae_restrict_retained hS F d).symm

/-- Summable gap increments give integrability of the actual derivative on all
missing times of the selected interval. -/
theorem timeGapInterpolateDerivative_integrableOn_complement {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hsub : S ⊆ Icc a b)
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    IntegrableOn (timeGapInterpolateDerivative S F d) (Icc a b \ S) volume := by
  have hg := timeGapInteriorSlope_integrableOn_gapUnion hS hsum
  rw [← timeGapEndpointPairs_cover_of_subset hS ha hb hsub] at hg
  exact hg.congr_fun (fun t ht => (timeGapInterpolateDerivative_of_not_mem hS ht.2).symm)
    (measurableSet_Icc.diff hS.isClosed.measurableSet)

/-- The original retained derivative and the sum of absolute gap endpoint
increments discharge the integrability premise of the interpolation FTC. -/
theorem timeGapInterpolateDerivative_intervalIntegrable {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (hsub : S ⊆ Icc a b) (hd : IntegrableOn d S volume)
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    IntervalIntegrable (timeGapInterpolateDerivative S F d) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  have hr := timeGapInterpolateDerivative_integrableOn_retained hS (F := F) hd
  have hg := timeGapInterpolateDerivative_integrableOn_complement hS (d := d) ha hb hsub hsum
  simpa only [union_sdiff_cancel hsub] using hr.union hg

/-- Exact L¹ accounting: retained derivative cost plus the sum of absolute
gap endpoint increments. In particular there is no loss from long gaps. -/
theorem timeGapInterpolateDerivative_integral_norm {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hsub : S ⊆ Icc a b) (hd : IntegrableOn d S volume)
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    (∫ t in Icc a b, ‖timeGapInterpolateDerivative S F d t‖) =
      (∫ t in S, ‖d t‖) + ∑' p : timeGapEndpointPairs S, |F p.1.2 - F p.1.1| := by
  have hr := timeGapInterpolateDerivative_integrableOn_retained hS (F := F) hd
  have hg := timeGapInterpolateDerivative_integrableOn_complement hS (d := d) ha hb hsub hsum
  have hret : (∫ t in S, ‖timeGapInterpolateDerivative S F d t‖) = ∫ t in S, ‖d t‖ := by
    apply integral_congr_ae
    filter_upwards [timeGapInterpolateDerivative_ae_restrict_retained hS F d] with t ht
    rw [ht]
  have hgap : (∫ t in Icc a b \ S, ‖timeGapInterpolateDerivative S F d t‖) =
      ∑' p : timeGapEndpointPairs S, |F p.1.2 - F p.1.1| := by
    calc
      _ = ∫ t in Icc a b \ S, ‖timeGapInteriorSlope S F t‖ := by
        apply setIntegral_congr_fun (measurableSet_Icc.diff hS.isClosed.measurableSet)
        intro t ht
        exact congrArg norm (timeGapInterpolateDerivative_of_not_mem hS ht.2)
      _ = _ := by
        rw [timeGapEndpointPairs_cover_of_subset hS ha hb hsub]
        exact timeGapInteriorSlope_integral_norm_gapUnion hS hsum
  calc
    _ = ∫ t in S ∪ (Icc a b \ S), ‖timeGapInterpolateDerivative S F d t‖ := by
      rw [union_sdiff_cancel hsub]
    _ = _ := by
      rw [setIntegral_union disjoint_sdiff_right
        (measurableSet_Icc.diff hS.isClosed.measurableSet) hr.norm hg.norm, hret, hgap]

/-- FTC with its derivative integrability proved from retained L¹ control and
summable actual gap increments. -/
theorem timeGapInterpolate_integral_eq_sub_of_summable_increments
    {S : Set ℝ} (hS : IsCompact S) {F d : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hsub : S ⊆ Icc a b)
    (hF : ContinuousOn F S)
    (hd : ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) → HasDerivWithinAt F (d t) S t)
    (hdint : IntegrableOn d S volume)
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    ∫ t in a..b, timeGapInterpolateDerivative S F d t = F b - F a :=
  timeGapInterpolate_integral_canonical_derivative hS ha hb hab hF hd
    (timeGapInterpolateDerivative_intervalIntegrable hS ha hb hab hsub hdint hsum)

end RicciFlow.VolumeDichotomy
