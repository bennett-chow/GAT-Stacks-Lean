/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.EvenMatching
public import Smoothability.Realization.OddMatching

/-! # Conditional assembly of actual smooth pairing realizations

This internal assembly theorem keeps Kummer Wu vanishing and signature divisibility explicit.
The later `Matching` module supplies the proved Kummer input. Intrinsic Kirby--Siebenmann
theory and the external theorem bridges remain necessary for the smoothability classification.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- Every numerical branch has an actual smooth pairing realization once the explicitly
Kummer parity input and even-signature divisibility have been supplied.
The conclusion is a full integral isometry, not a homeomorphism of the original manifold. -/
theorem exists_closed_smooth_matching_of_kummer_wu_zero
    (hK : Kummer.surfaceWuTwo = 0)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hdef : IsDefinite (intersectionForm u) → IsSignedStandard (intersectionForm u))
    (h16 : (∀ a : IntegralH2 M, Even (intersectionForm u a a)) →
      (16 : ℤ) ∣ intersectionSignature u hu)
    (hbound : (∀ a : IntegralH2 M, Even (intersectionForm u a a)) →
      11 * |intersectionSignature u hu| ≤ 8 * (Module.finrank ℤ (IntegralH2 M) : ℤ)) :
    ∃ (N : Type) (t : TopologicalSpace N), letI := t;
      ∃ cs : ChartedSpace Model4 N, letI := cs;
        CompactSpace N ∧ T2Space N ∧ SimplyConnectedSpace N ∧ IsManifold (𝓡 4) ∞ N ∧
        ∃ v : integralSingularHomology 4 N, IsFundamentalClass4 v ∧
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) := by
  by_cases hD : IsDefinite (intersectionForm u)
  · obtain ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ⟨e⟩⟩ :=
      exists_closed_smooth_realizing_signedStandard (intersectionForm u) (hdef hD)
    let := t
    let := cs
    exact ⟨N, t, cs, hC, hT, hSC, hS, v, hv, ⟨e.symm⟩⟩
  · by_cases hE : ∀ a : IntegralH2 M, Even (intersectionForm u a a)
    · exact exists_closed_smooth_matching_even_indefinite_of_kummer_wu_zero
        hK u hu hD hE (h16 hE) (hbound hE)
    · exact exists_closed_smooth_matching_odd_indefinite u hu hD hE

end Smoothability.Realization
