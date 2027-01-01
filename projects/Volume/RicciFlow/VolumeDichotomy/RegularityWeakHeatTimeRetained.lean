/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTimeFTC

/-! # From the retained identity and the genuine good gaps to ordinary FTC -/
noncomputable section
open Set MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- If the integrated retained-time identity holds and each genuine good gap
has the correct endpoint integral, then their exact union yields ordinary FTC.
The gap family, countability and disjointness come from the compact retained
set, and no summability assumption on the signed gap integrals is added. -/
theorem weakHeatTime_FTC_of_retained_identity
    {S : Set ℝ} (hS : IsCompact S) {U q : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hsub : S ⊆ Icc a b)
    (hq : IntervalIntegrable q volume a b)
    (hret : (∫ t in S, q t) +
      ∑' p : timeGapEndpointPairs S, (U p.1.2 - U p.1.1) = U b - U a)
    (hgap : ∀ p : timeGapEndpointPairs S,
      U p.1.2 - U p.1.1 = ∫ t in Ioo p.1.1 p.1.2, q t) :
    (∫ t in a..b, q t) = U b - U a := by
  have : Countable (timeGapEndpointPairs S) := (timeGapEndpointPairs_countable hS).to_subtype
  have hqcc : IntegrableOn q (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hq
  have hqret := hqcc.mono_set hsub
  have hqgap := hqcc.mono_set (show Icc a b \ S ⊆ Icc a b from sdiff_subset)
  have hUnion : (⋃ p : timeGapEndpointPairs S, Ioo p.1.1 p.1.2) = Icc a b \ S := by
    rw [iUnion_subtype, ← timeGapEndpointPairs_cover_of_subset hS ha hb hsub]
  have hdisj : Pairwise (fun p r : timeGapEndpointPairs S =>
      Disjoint (Ioo p.1.1 p.1.2) (Ioo r.1.1 r.1.2)) :=
    (timeGapEndpointPairs_pairwiseDisjoint hS).subtype _ _
  have hsum : (∫ t in Icc a b \ S, q t) =
      ∑' p : timeGapEndpointPairs S, (U p.1.2 - U p.1.1) := by
    rw [← hUnion] at hqgap ⊢
    rw [integral_iUnion (fun _ => measurableSet_Ioo) hdisj hqgap]
    exact tsum_congr (fun p => (hgap p).symm)
  have hpartition : (∫ t in Icc a b, q t) =
      (∫ t in S, q t) + ∫ t in Icc a b \ S, q t := by
    calc
      _ = ∫ t in S ∪ (Icc a b \ S), q t := by rw [union_sdiff_cancel hsub]
      _ = _ := setIntegral_union disjoint_sdiff_right
        (measurableSet_Icc.diff hS.isClosed.measurableSet) hqret hqgap
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    hpartition, hsum]
  exact hret

end RicciFlow.VolumeDichotomy
