/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! A uniformly separated subset of a compact metric set is finite. -/

noncomputable section
open Set Metric
open scoped ENNReal NNReal
namespace Set

/-- A non-strict positive distance separation inside a compact set gives
finiteness, without assuming the separated subset itself is closed. -/
theorem finite_of_subset_compact_of_dist_separation {X : Type*} [MetricSpace X]
    {S K : Set X} (hK : IsCompact K) (hsub : S ⊆ K) {r : ℝ} (hr : 0 < r)
    (hsep : S.Pairwise fun x y => r ≤ dist x y) : S.Finite := by
  let ε : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hε : ε ≠ 0 := by
    intro he
    have ht := congrArg (fun t : ℝ≥0 => (t : ℝ)) he
    change r / 2 = 0 at ht
    linarith
  have hseparated : IsSeparated ε S := by
    intro x hx y hy hxy
    have hd : r / 2 < dist x y := by linarith [hsep hx hy hxy]
    have he : (ε : ℝ≥0∞) = ENNReal.ofReal (r / 2) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ r / 2)).symm
    rw [he, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hd
  obtain ⟨T, _, hTfin, hTcover⟩ := exists_finite_isCover_of_isCompact
    (ε := ε / 2) (div_ne_zero hε (by norm_num)) hK
  have hpack : packingNumber ε K ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hTfin)
    have hh := (packingNumber_two_mul_le_externalCoveringNumber (ε / 2) K).trans
      hTcover.externalCoveringNumber_le_encard
    have he : (2 : ℝ≥0) * (ε / 2) = ε := by ring
    simpa only [he] using hh
  exact Set.encard_ne_top_iff.mp
    (ne_top_of_le_ne_top hpack (hseparated.encard_le_packingNumber hsub))

end Set
