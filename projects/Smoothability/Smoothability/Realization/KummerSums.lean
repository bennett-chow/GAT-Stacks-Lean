/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.FiniteOriented
public import Smoothability.Realization.SphereProduct
public import Smoothability.Topology.IntersectionOrthogonalSum
public import Smoothability.Kummer.WuClassCore

/-! # Actual finite Kummer connected sums with computed rank, signature and parity

The witnesses are constructed using the original smooth Kummer surface and actual oriented
connected sums. Rank and signature are unconditional. Their whole-lattice evenness is exactly
controlled by Wu-class vanishing on one Kummer summand. The later `KummerEvenFamilies`
module uses the proved Spin/Wu comparison to discharge that condition.
-/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- The signature of every actual fundamental class on the four-sphere is zero. -/
theorem sphere4_intersectionSignature (u : integralSingularHomology 4 Sphere4)
    (hu : IsFundamentalClass4 u) : intersectionSignature u hu = 0 := by
  have h := sphere4_absoluteIntersectionSignature
  rw [absoluteIntersectionSignature_eq u hu, Int.natAbs_eq_zero] at h
  exact h

/-- A finite sum of actual Kummer surfaces has rank `22n`, signature `-16n`, and is even
exactly when the sum is empty or the actual Kummer Wu class vanishes. -/
theorem exists_closed_smooth_kummer_sum (n : ℕ) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        ∃ hC : CompactSpace X, letI := hC;
          ∃ hT : T2Space X, letI := hT;
            ∃ hSC : SimplyConnectedSpace X, letI := hSC;
              IsManifold (𝓡 4) ∞ X ∧
                ∃ (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u),
                  Module.finrank ℤ (IntegralH2 X) = 22 * n ∧
                  intersectionSignature u hu = -16 * n ∧
                  ((∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
                    n = 0 ∨ Kummer.surfaceWuTwo = 0) := by
  induction n with
  | zero =>
    obtain ⟨u, hu⟩ := exists_fundamentalClass4 Sphere4
    refine ⟨Sphere4, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, u, hu, ?_, ?_, ?_⟩
    · simpa only [Nat.mul_zero] using sphere4_integralH2_finrank
    · simpa only [Nat.cast_zero, mul_zero] using sphere4_intersectionSignature u hu
    · simp only [true_or, iff_true]
      intro a
      rw [sphere4_intersectionForm]
      exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨N, tN, csN, hCN, hTN, hSCN, hSN, v, hv, hr, hs, he⟩ := ih
    let := tN
    let := csN
    let := hCN
    let := hTN
    let := hSCN
    let := hSN
    let w := Kummer.negativeExceptionalFundamentalClass
    have hw := Kummer.negativeExceptionalFundamentalClass_isFundamental
    obtain ⟨X, tX, csX, hCX, hTX, hSCX, hSX, u, hu, ⟨e⟩⟩ :=
      exists_closed_smooth_orthogonalSum w hw v hv
    let := tX
    let := csX
    let := hCX
    let := hTX
    let := hSCX
    let : Module ℤ (IntegralH2 Kummer.Surface × IntegralH2 N) := Prod.instModule
    refine ⟨X, tX, csX, hCX, hTX, hSCX, hSX, u, hu, ?_, ?_, ?_⟩
    · rw [integralH2_finrank_orthogonalSum u w hw v hv e,
        Kummer.surface_integralH2_finrank_twentyTwo, hr]
      omega
    · rw [intersectionSignature_orthogonalSum u hu w hw v hv e,
        Kummer.surface_negativeExceptional_signature, hs, Nat.cast_succ]
      ring
    · rw [intersection_even_orthogonalSum_iff u w v e,
        integralIntersection_even_iff_cohomologicalWuTwo_zero w hw, he]
      change (Kummer.surfaceWuTwo = 0 ∧ (n = 0 ∨ Kummer.surfaceWuTwo = 0)) ↔
        n + 1 = 0 ∨ Kummer.surfaceWuTwo = 0
      constructor
      · intro h
        exact Or.inr h.1
      · intro h
        have hK := h.resolve_left (by omega)
        exact ⟨hK, Or.inr hK⟩

end Smoothability.Realization
