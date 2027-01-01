/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeHomologySigma
public import Smoothability.Topology.RelativeIntegerCoefficients

/-! # Integer coefficient change preserves the original disjoint-union components -/

public section
noncomputable section

namespace Smoothability

variable (k : Type) [CommRing k] (n : ℕ) {ι : Type} [Fintype ι] (P : ι → TopPair.{0})

/-- Coefficient change commutes with the sum of the actual component inclusions. -/
theorem relativeModuleHomologySigmaSum_integerCast
    (c : ∀ i, relativeModuleHomology ℤ (P i) n) :
    relativeHomologyIntegerCast k (TopPair.sigma P) n
        (relativeModuleHomologySigmaSum ℤ n P c) =
      relativeModuleHomologySigmaSum k n P
        (fun i => relativeHomologyIntegerCast k (P i) n (c i)) := by
  rw [relativeModuleHomologySigmaSum_apply, map_sum, relativeModuleHomologySigmaSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact relativeHomologyIntegerCast_naturality k (P i) (TopPair.sigmaι P i) n (c i)

/-- The original component projection commutes with integer coefficient change. -/
theorem relativeModuleHomologySigmaProjection_integerCast
    (c : relativeModuleHomology ℤ (TopPair.sigma P) n) (i : ι) :
    relativeModuleHomologySigmaProjection k n P
        (relativeHomologyIntegerCast k (TopPair.sigma P) n c) i =
      relativeHomologyIntegerCast k (P i) n
        (relativeModuleHomologySigmaProjection ℤ n P c i) := by
  have h := relativeModuleHomologySigmaSum_integerCast k n P
    (relativeModuleHomologySigmaProjection ℤ n P c)
  rw [relativeModuleHomologySigmaSum_projection] at h
  rw [h, relativeModuleHomologySigmaProjection_sum]

end Smoothability
