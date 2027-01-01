/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationL1
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Finite gap variation bounds suffice for interpolation FTC -/
noncomputable section
open Set MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- Bounds for finite collections of actual gap endpoint increments imply
summability of the countable gap family. -/
theorem timeGapEndpointPairs_summable_of_finite_bound {S : Set ℝ} {F : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ P : Finset (timeGapEndpointPairs S), ∑ p ∈ P, |F p.1.2 - F p.1.1| ≤ C) :
    Summable (fun p : timeGapEndpointPairs S => |F p.1.2 - F p.1.1|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) hbound

/-- A finite gap variation bound controls the whole L¹ norm of the actual
canonical derivative, including the retained-time contribution. -/
theorem timeGapInterpolateDerivative_integral_norm_le_of_finite_gap_bound
    {S : Set ℝ} (hS : IsCompact S) {F d : ℝ → ℝ} {a b C : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hsub : S ⊆ Icc a b) (hd : IntegrableOn d S volume)
    (hbound : ∀ P : Finset (timeGapEndpointPairs S), ∑ p ∈ P, |F p.1.2 - F p.1.1| ≤ C) :
    (∫ t in Icc a b, ‖timeGapInterpolateDerivative S F d t‖) ≤ (∫ t in S, ‖d t‖) + C := by
  rw [timeGapInterpolateDerivative_integral_norm hS ha hb hsub hd
    (timeGapEndpointPairs_summable_of_finite_bound hbound)]
  exact add_le_add le_rfl (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hbound)

/-- FTC from a retained derivative in L¹ and a uniform bound for finite
collections of gap endpoint increments. No derivative integrability is assumed. -/
theorem timeGapInterpolate_integral_eq_sub_of_finite_gap_bound
    {S : Set ℝ} (hS : IsCompact S) {F d : ℝ → ℝ} {a b C : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hsub : S ⊆ Icc a b)
    (hF : ContinuousOn F S)
    (hd : ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) → HasDerivWithinAt F (d t) S t)
    (hdint : IntegrableOn d S volume)
    (hbound : ∀ P : Finset (timeGapEndpointPairs S), ∑ p ∈ P, |F p.1.2 - F p.1.1| ≤ C) :
    ∫ t in a..b, timeGapInterpolateDerivative S F d t = F b - F a :=
  timeGapInterpolate_integral_eq_sub_of_summable_increments hS ha hb hab hsub hF hd hdint
    (timeGapEndpointPairs_summable_of_finite_bound hbound)

end RicciFlow.VolumeDichotomy
