/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.KummerStabilization
public import Smoothability.Topology.IntersectionClassification
public import Smoothability.Topology.IntersectionInertiaComparison

/-! # Even smooth pairing realization from a Kummer Wu-vanishing input

The actual geometric witnesses, their rank/signature computations and the integral lattice
classification are proved. The later `Matching` module supplies the now-proved input
`surfaceWuTwo = 0`. Divisibility by sixteen stays explicit until the intrinsic KS bridge is proved.
This theorem supplies no homeomorphism or smoothing of its input manifold.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- An even indefinite actual intersection form satisfying the numerical conditions has an
actual smooth pairing realization, conditional on the single Kummer Wu-vanishing obligation. -/
theorem exists_closed_smooth_matching_even_indefinite_of_kummer_wu_zero
    (hK : Kummer.surfaceWuTwo = 0)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hI : ¬IsDefinite (intersectionForm u))
    (hE : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (h16 : (16 : ℤ) ∣ intersectionSignature u hu)
    (hbound : 11 * |intersectionSignature u hu| ≤ 8 * (Module.finrank ℤ (IntegralH2 M) : ℤ)) :
    ∃ (N : Type) (t : TopologicalSpace N), letI := t;
      ∃ cs : ChartedSpace Model4 N, letI := cs;
        CompactSpace N ∧ T2Space N ∧ SimplyConnectedSpace N ∧ IsManifold (𝓡 4) ∞ N ∧
        ∃ v : integralSingularHomology 4 N, IsFundamentalClass4 v ∧
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) := by
  obtain ⟨n, r, hn, hr⟩ := (intersection_eleven_eighths_iff_exists_counts u hu h16).mp hbound
  have ha : |intersectionSignature u hu| = 16 * (n : ℤ) := by
    rw [← Int.natCast_natAbs, hn]
    rfl
  have hsign : ∃ ε : ℤ, IsUnit ε ∧ intersectionSignature u hu = ε * (16 * n) := by
    by_cases h : 0 ≤ intersectionSignature u hu
    · refine ⟨1, isUnit_one, ?_⟩
      rw [one_mul, ← ha, abs_of_nonneg h]
    · refine ⟨-1, isUnit_neg_one, ?_⟩
      rw [neg_one_mul, ← ha, abs_of_neg (lt_of_not_ge h), neg_neg]
  obtain ⟨ε, hε, hs⟩ := hsign
  obtain ⟨N, t, cs, hC, hT, hSC, hS, v, hv, hNr, hNs, hNE⟩ :=
    exists_closed_smooth_signed_kummer_stabilized ε hε n r
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  have hr' := hr.trans hNr.symm
  have hs' := hs.trans hNs.symm
  have hNI := (intersection_indefinite_iff_of_rank_signature u hu v hv hr' hs').mp hI
  refine ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ?_⟩
  exact (intersectionForm_isometry_iff_of_indefinite u hu v hv hI hNI).mpr
    ⟨hr', hs', iff_of_true hE (hNE.mpr (Or.inr hK))⟩

end Smoothability.Realization
