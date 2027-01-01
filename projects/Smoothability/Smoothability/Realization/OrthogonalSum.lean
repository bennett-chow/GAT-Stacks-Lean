/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Oriented

/-! # Geometric closure of oriented smooth realizations under orthogonal sums -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N]

/-- The orthogonal sum of the actual integral pairings of two independently
oriented smooth closed simply connected four-manifolds has an actual smooth
closed simply connected realization, constructed by their connected sum. -/
theorem exists_closed_smooth_orthogonalSum
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM)
    (uN : integralSingularHomology 4 N) (hN : IsFundamentalClass4 uN) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        CompactSpace X ∧ T2Space X ∧ SimplyConnectedSpace X ∧ IsManifold (𝓡 4) ∞ X ∧
        ∃ u : integralSingularHomology 4 X, IsFundamentalClass4 u ∧
          Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
            (IntegralH2 X) (IntegralH2 M × IntegralH2 N)
            _ _ _ _ Prod.instModule (intersectionForm u)
            (prod (intersectionForm uM) (intersectionForm uN))) := by
  obtain ⟨f, hf, g, hg, hs, u, hu, e⟩ :=
    ChartConnectedSum.exists_oriented_smooth_connectedSum uM hM uN hN
  let := hs
  exact ⟨ChartConnectedSum f hf g hg, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, u, hu, e⟩

end Smoothability.Realization
