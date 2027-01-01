/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.KummerSums

/-! # Actual Kummer and sphere-product families at the eleven-eighths counts -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- The actual connected sum of `n` Kummer surfaces and `r` sphere products has the required
rank and signature. Its parity statement records the exact single-surface Wu condition.
The later `KummerEvenFamilies` module proves unconditional evenness. -/
theorem exists_closed_smooth_kummer_stabilized (n r : ℕ) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        ∃ hC : CompactSpace X, letI := hC;
          ∃ hT : T2Space X, letI := hT;
            ∃ hSC : SimplyConnectedSpace X, letI := hSC;
              IsManifold (𝓡 4) ∞ X ∧
                ∃ (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u),
                  Module.finrank ℤ (IntegralH2 X) = 22 * n + 2 * r ∧
                  intersectionSignature u hu = -16 * n ∧
                  ((∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
                    n = 0 ∨ Kummer.surfaceWuTwo = 0) := by
  induction r with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero] using exists_closed_smooth_kummer_sum n
  | succ r ih =>
    obtain ⟨N, tN, csN, hCN, hTN, hSCN, hSN, v, hv, hr, hs, he⟩ := ih
    let := tN
    let := csN
    let := hCN
    let := hTN
    let := hSCN
    let := hSN
    obtain ⟨w, hw⟩ := exists_fundamentalClass4 SphereProduct
    obtain ⟨X, tX, csX, hCX, hTX, hSCX, hSX, u, hu, ⟨e⟩⟩ :=
      exists_closed_smooth_orthogonalSum w hw v hv
    let := tX
    let := csX
    let := hCX
    let := hTX
    let := hSCX
    let : Module ℤ (IntegralH2 SphereProduct × IntegralH2 N) := Prod.instModule
    refine ⟨X, tX, csX, hCX, hTX, hSCX, hSX, u, hu, ?_, ?_, ?_⟩
    · rw [integralH2_finrank_orthogonalSum u w hw v hv e,
        sphereProduct_integralH2_finrank, hr]
      omega
    · rw [intersectionSignature_orthogonalSum u hu w hw v hv e,
        sphereProduct_intersectionSignature, hs, zero_add]
    · rw [intersection_even_orthogonalSum_iff u w v e, he]
      exact and_iff_right (sphereProduct_intersectionForm_even w hw)

/-- Either prescribed sign of signature is realized on actual smooth manifolds, with the
same exact parity criterion and no orientation compatibility premise. -/
theorem exists_closed_smooth_signed_kummer_stabilized (ε : ℤ) (hε : IsUnit ε) (n r : ℕ) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        ∃ hC : CompactSpace X, letI := hC;
          ∃ hT : T2Space X, letI := hT;
            ∃ hSC : SimplyConnectedSpace X, letI := hSC;
              IsManifold (𝓡 4) ∞ X ∧
                ∃ (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u),
                  Module.finrank ℤ (IntegralH2 X) = 22 * n + 2 * r ∧
                  intersectionSignature u hu = ε * (16 * n) ∧
                  ((∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
                    n = 0 ∨ Kummer.surfaceWuTwo = 0) := by
  obtain ⟨X, t, cs, hC, hT, hSC, hS, u, hu, hr, hs, he⟩ :=
    exists_closed_smooth_kummer_stabilized n r
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  rcases Int.isUnit_iff.mp hε with rfl | rfl
  · refine ⟨X, t, cs, hC, hT, hSC, hS, -u, isFundamentalClass4_neg u hu, hr, ?_, ?_⟩
    · rw [intersectionSignature_neg u hu, hs]
      ring
    · simpa only [intersectionForm_neg, LinearMap.neg_apply, even_neg] using he
  · refine ⟨X, t, cs, hC, hT, hSC, hS, u, hu, hr, ?_, he⟩
    rw [hs]
    ring

end Smoothability.Realization
