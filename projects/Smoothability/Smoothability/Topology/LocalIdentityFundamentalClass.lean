/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalHomologyIdentity

/-! # A local identity action detects preservation of the actual global fundamental class -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- On the actual connected compact TOP four-manifold, identity on local homology at one
fixed point forces preservation of the given global fundamental class. -/
theorem integralFundamentalClass_map_eq_of_local_identity
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [SimplyConnectedSpace M]
    (e : M ≃ₜ M) (x : M) (hx : e x = x)
    (hlocal : ∀ z, localHomologyHomeomorphMap 4 e x hx z = z)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    integralSingularHomologyMap 4 (ContinuousMap.ofClass e) u = u := by
  apply (integralAbsoluteToRelative_bijective_of_local_generators
    (E := Model4) 4 (by simp [Model4]) u hu x).injective
  have hm : MapsTo (ContinuousMap.ofClass e) ({x}ᶜ : Set M) ({x}ᶜ : Set M) :=
    fun _ hz h => hz (e.injective (h.trans hx.symm))
  have hn := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 4 (ContinuousMap.ofClass e) hm) u
  exact hn.trans (hlocal (integralAbsoluteToRelative 4 ({x}ᶜ : Set M) u))

end Smoothability
