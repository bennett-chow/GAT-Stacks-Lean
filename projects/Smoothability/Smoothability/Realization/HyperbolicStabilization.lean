/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.HyperbolicSums

/-! # Smooth geometric realization of hyperbolic stabilization -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm
open scoped Manifold ContDiff

namespace Smoothability.Realization

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M] [IsManifold (𝓡 4) ∞ M]

/-- Any actual smooth closed simply connected four-manifold can be stabilized by
any finite hyperbolic sum, retaining the prescribed orientation on its pairing.
The witness is the actual smooth chosen sum with the hyperbolic realization. -/
theorem exists_closed_smooth_hyperbolic_stabilization
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM) (n : ℕ) :
    ∃ (X : Type) (t : TopologicalSpace X), letI := t;
      ∃ cs : ChartedSpace Model4 X, letI := cs;
        CompactSpace X ∧ T2Space X ∧ SimplyConnectedSpace X ∧ IsManifold (𝓡 4) ∞ X ∧
        ∃ u : integralSingularHomology 4 X, IsFundamentalClass4 u ∧
          Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
            (IntegralH2 X) (IntegralH2 M × (Fin n → ℤ × ℤ))
            _ _ _ _ Prod.instModule (intersectionForm u)
            (prod (intersectionForm uM) (integralHyperbolic n))) := by
  obtain ⟨N, t, cs, hC, hT, hSC, hS, hForm⟩ := exists_closed_smooth_hyperbolic n
  let := t
  let := cs
  let := hC
  let := hT
  let := hSC
  let := hS
  obtain ⟨f, hf, g, hg, _, _, hSum⟩ := ChartConnectedSum.exists_isManifold_at
    (E := Model4) (Classical.arbitrary M) (Classical.arbitrary N)
  let := hSum
  obtain ⟨u, uN, hu, huN, ⟨e⟩⟩ :=
    ChartConnectedSum.exists_intersectionForm_isometry_with_left f hf g hg uM hM
  obtain ⟨eN⟩ := hForm uN huN
  let : Module ℤ (IntegralH2 M × IntegralH2 N) := Prod.instModule
  let : Module ℤ (IntegralH2 M × (Fin n → ℤ × ℤ)) := Prod.instModule
  exact ⟨ChartConnectedSum f hf g hg, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, u, hu,
    ⟨e.trans ((LinearMap.BilinForm.IsometryEquiv.refl _).prodCongr eN)⟩⟩

end Smoothability.Realization
