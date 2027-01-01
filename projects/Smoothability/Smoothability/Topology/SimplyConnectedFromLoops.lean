/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Simple connectivity from an actual trivial surjection on fundamental groups -/

public section
noncomputable section

namespace Smoothability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path-connected target is simply connected if one induced fundamental-group map
is both surjective and trivial. Basepoint transport is through actual paths in the target. -/
theorem simplyConnectedSpace_of_trivial_surjective_fundamentalGroup_map
    [PathConnectedSpace Y] (f : C(X, Y)) (x : X)
    (hs : Function.Surjective (FundamentalGroup.map f x))
    (ht : (FundamentalGroup.map f x).range = ⊥) : SimplyConnectedSpace Y := by
  have hz : ∀ g : FundamentalGroup Y (f x), g = 1 := by
    intro g
    obtain ⟨a, rfl⟩ := hs g
    have h := MonoidHom.range_eq_bot_iff.mp ht
    exact DFunLike.congr_fun h a
  let : Subsingleton (FundamentalGroup Y (f x)) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun y γ => ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (f x) y)
  let : Subsingleton (FundamentalGroup Y y) := e.symm.injective.subsingleton
  exact Quotient.eq.mp (congrArg CategoryTheory.End.asHom (Subsingleton.elim
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y)))))

end Smoothability
