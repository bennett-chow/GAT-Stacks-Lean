/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationCost

/-! # Signed endpoint accounting for interpolation across time gaps -/
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.VolumeDichotomy

theorem timeGapInteriorSlope_integral_gap {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ} {l r : ℝ} (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hgap : Disjoint S (Ioo l r)) :
    ∫ t in Ioo l r, timeGapInteriorSlope S F t = F r - F l := by
  rw [setIntegral_congr_fun measurableSet_Ioo
    (fun t ht => timeGapInteriorSlope_on_gap hS hl hr hgap ht)]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hlr.le, smul_eq_mul]
  have hden : r - l ≠ 0 := ne_of_gt (sub_pos.mpr hlr)
  field_simp

/-- Summing the true signed endpoint increments gives the integral of all
affine gap derivatives. -/
theorem timeGapInteriorSlope_integral_gapUnion {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ}
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    ∫ t in ⋃ p ∈ timeGapEndpointPairs S, Ioo p.1 p.2, timeGapInteriorSlope S F t =
      ∑' p : timeGapEndpointPairs S, (F p.1.2 - F p.1.1) := by
  have : Countable (timeGapEndpointPairs S) := (timeGapEndpointPairs_countable hS).to_subtype
  have hdisj : Pairwise (fun p q : timeGapEndpointPairs S =>
      Disjoint (Ioo p.1.1 p.1.2) (Ioo q.1.1 q.1.2)) :=
    (timeGapEndpointPairs_pairwiseDisjoint hS).subtype _ _
  have hint := timeGapInteriorSlope_integrableOn_gapUnion hS hsum
  have hUnion : (⋃ p : timeGapEndpointPairs S, Ioo p.1.1 p.1.2) =
      ⋃ p ∈ timeGapEndpointPairs S, Ioo p.1 p.2 := iUnion_subtype _ _
  rw [← hUnion] at hint ⊢
  rw [integral_iUnion (fun _ => measurableSet_Ioo) hdisj hint]
  exact tsum_congr (fun p =>
    timeGapInteriorSlope_integral_gap hS p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

/-- The actual canonical derivative splits into the retained derivative and
the signed sum of true gap endpoint increments. -/
theorem timeGapInterpolateDerivative_integral_signed {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hsub : S ⊆ Icc a b) (hd : IntegrableOn d S volume)
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    (∫ t in Icc a b, timeGapInterpolateDerivative S F d t) =
      (∫ t in S, d t) + ∑' p : timeGapEndpointPairs S, (F p.1.2 - F p.1.1) := by
  have hr := timeGapInterpolateDerivative_integrableOn_retained hS (F := F) hd
  have hg := timeGapInterpolateDerivative_integrableOn_complement hS (d := d) ha hb hsub hsum
  have hret : (∫ t in S, timeGapInterpolateDerivative S F d t) = ∫ t in S, d t :=
    integral_congr_ae (timeGapInterpolateDerivative_ae_restrict_retained hS F d)
  have hgap : (∫ t in Icc a b \ S, timeGapInterpolateDerivative S F d t) =
      ∑' p : timeGapEndpointPairs S, (F p.1.2 - F p.1.1) := by
    calc
      _ = ∫ t in Icc a b \ S, timeGapInteriorSlope S F t := by
        exact setIntegral_congr_fun (measurableSet_Icc.diff hS.isClosed.measurableSet)
          (fun _ ht => timeGapInterpolateDerivative_of_not_mem hS ht.2)
      _ = _ := by
        rw [timeGapEndpointPairs_cover_of_subset hS ha hb hsub]
        exact timeGapInteriorSlope_integral_gapUnion hS hsum
  calc
    _ = ∫ t in S ∪ (Icc a b \ S), timeGapInterpolateDerivative S F d t := by
      rw [union_sdiff_cancel hsub]
    _ = _ := by
      rw [setIntegral_union disjoint_sdiff_right
        (measurableSet_Icc.diff hS.isClosed.measurableSet) hr hg, hret, hgap]

/-- Temporal FTC in the form needed by the weak heat argument: the retained
integral and all true good-gap endpoint contributions recover the endpoints. -/
theorem timeGap_retained_integral_add_gap_increments {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (hsub : S ⊆ Icc a b) (hF : ContinuousOn F S)
    (hd : ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) → HasDerivWithinAt F (d t) S t)
    (hdint : IntegrableOn d S volume)
    (hsum : Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|)) :
    (∫ t in S, d t) + ∑' p : timeGapEndpointPairs S, (F p.1.2 - F p.1.1) = F b - F a := by
  rw [← timeGapInterpolateDerivative_integral_signed hS ha hb hsub hdint hsum,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact timeGapInterpolate_integral_eq_sub_of_summable_increments hS ha hb hab hsub hF hd
    hdint hsum

end RicciFlow.VolumeDichotomy
