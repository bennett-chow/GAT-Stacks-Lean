/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.DoubleIntersection
public import Smoothability.ConnectedSum.Smooth

/-! # Smooth geometric realization of a pairing together with its negative -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M] [IsManifold (𝓡 4) ∞ M]

/-- The actual smooth double realizes the orthogonal sum of a prescribed
intersection pairing and its negative. No lattice classification is used. -/
theorem exists_closed_smooth_double
    (v : integralSingularHomology 4 M) (hv : IsFundamentalClass4 v) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        CompactSpace X ∧ T2Space X ∧ SimplyConnectedSpace X ∧ IsManifold (𝓡 4) ∞ X ∧
        ∃ u : integralSingularHomology 4 X, IsFundamentalClass4 u ∧
          Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
            (IntegralH2 X) (IntegralH2 M × IntegralH2 M)
            _ _ _ _ Prod.instModule (intersectionForm u)
            (LinearMap.BilinForm.prod (intersectionForm v) (intersectionForm (-v)))) := by
  obtain ⟨f, hf, _, hs⟩ := ChartConnectedSum.exists_isManifold_double_at
    (E := Model4) (Classical.arbitrary M)
  let := hs
  obtain ⟨u, hu, he⟩ :=
    ChartConnectedSum.exists_double_intersectionForm_isometry_with_orientation f hf v hv
  exact ⟨ChartConnectedSum f hf f hf, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, u, hu, he⟩

end Smoothability.Realization
