/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Realization.KummerStabilization
public import Smoothability.Kummer.SpinWuComparison
/-! # Actual even Kummer and sphere-product families with both signature signs. -/
public section
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace Smoothability.Realization

/-- The original geometric family has the stated rank and signature and is even. -/
theorem exists_closed_smooth_even_kummer_stabilized (n r : ℕ) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        ∃ hC : CompactSpace X, letI := hC;
          ∃ hT : T2Space X, letI := hT;
            ∃ hSC : SimplyConnectedSpace X, letI := hSC;
              IsManifold (𝓡 4) ∞ X ∧
                ∃ (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u),
                  Module.finrank ℤ (IntegralH2 X) = 22 * n + 2 * r ∧
                  intersectionSignature u hu = -16 * n ∧
                  (∀ a : IntegralH2 X, Even (intersectionForm u a a)) := by
  obtain ⟨X, t, cs, hC, hT, hSC, hS, u, hu, hr, hs, he⟩ :=
    exists_closed_smooth_kummer_stabilized n r
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  exact ⟨X, t, cs, hC, hT, hSC, hS, u, hu, hr, hs,
    he.mpr (Or.inr Kummer.surfaceWuTwo_eq_zero)⟩

/-- The original geometric family has the stated rank and signature and is even. -/
theorem exists_closed_smooth_signed_even_kummer_stabilized (ε : ℤ) (hε : IsUnit ε) (n r : ℕ) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        ∃ hC : CompactSpace X, letI := hC;
          ∃ hT : T2Space X, letI := hT;
            ∃ hSC : SimplyConnectedSpace X, letI := hSC;
              IsManifold (𝓡 4) ∞ X ∧
                ∃ (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u),
                  Module.finrank ℤ (IntegralH2 X) = 22 * n + 2 * r ∧
                  intersectionSignature u hu = ε * (16 * n) ∧
                  (∀ a : IntegralH2 X, Even (intersectionForm u a a)) := by
  obtain ⟨X, t, cs, hC, hT, hSC, hS, u, hu, hr, hs, he⟩ :=
    exists_closed_smooth_signed_kummer_stabilized ε hε n r
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  exact ⟨X, t, cs, hC, hT, hSC, hS, u, hu, hr, hs,
    he.mpr (Or.inr Kummer.surfaceWuTwo_eq_zero)⟩
end Smoothability.Realization
