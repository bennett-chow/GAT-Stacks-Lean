/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Realization.ConditionalMatching
public import Smoothability.Kummer.SpinWuComparison
/-! # Actual smooth pairing realization with Kummer parity proved.

The only remaining numerical divisibility input is explicit. These are full integral
pairing realizations on genuine smooth closed simply connected manifolds; the original
input manifold still requires the Kirby–Siebenmann and Freedman bridges for smoothability.
-/
public section
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace Smoothability.Realization
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- Every even indefinite original form with the required divisibility and inequality
has an actual smooth integral pairing realization. -/
theorem exists_closed_smooth_matching_even_indefinite
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
    (hI : ¬IsDefinite (intersectionForm u))
    (hE : ∀ a : IntegralH2 M, Even (intersectionForm u a a))
    (h16 : (16 : ℤ) ∣ intersectionSignature u hu)
    (hbound : 11 * |intersectionSignature u hu| ≤ 8 * (Module.finrank ℤ (IntegralH2 M) : ℤ)) :
    ∃ (N : Type) (t : TopologicalSpace N), letI := t;
      ∃ cs : ChartedSpace Model4 N, letI := cs;
        CompactSpace N ∧ T2Space N ∧ SimplyConnectedSpace N ∧ IsManifold (𝓡 4) ∞ N ∧
        ∃ v : integralSingularHomology 4 N, IsFundamentalClass4 v ∧
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) :=
  exists_closed_smooth_matching_even_indefinite_of_kummer_wu_zero
    Kummer.surfaceWuTwo_eq_zero u hu hI hE h16 hbound

/-- All signed-standard and indefinite numerical branches have actual smooth integral
pairing realizations, with no remaining Kummer premise. -/
theorem exists_closed_smooth_matching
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
          Nonempty ((intersectionForm u).IsometryEquiv (intersectionForm v)) :=
  exists_closed_smooth_matching_of_kummer_wu_zero
    Kummer.surfaceWuTwo_eq_zero u hu hdef h16 hbound
end Smoothability.Realization
