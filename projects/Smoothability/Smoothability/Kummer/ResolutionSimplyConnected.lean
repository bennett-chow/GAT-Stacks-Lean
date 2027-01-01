/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionCharts
public import Smoothability.Topology.OpenGluingSimplyConnected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Convex.Contractible

/-! # Simple connectivity of the actual quadratic-cone resolution -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- The overlap retains its actual product coordinates: a complex fibre and a
nonzero complex base coordinate. -/
def resolutionOverlapHomeomorph : resolutionOverlap ≃ₜ ℂ × {z : ℂ // z ≠ 0} where
  toFun z := (z.1.1, ⟨z.1.2, z.property⟩)
  invFun z := ⟨(z.1, z.2.1), z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

instance resolutionOverlap_pathConnectedSpace : PathConnectedSpace resolutionOverlap := by
  let e := unitsHomeomorphNeZero (G₀ := ℂ)
  let : PathConnectedSpace {z : ℂ // z ≠ 0} :=
    e.surjective.pathConnectedSpace e.continuous
  exact resolutionOverlapHomeomorph.symm.surjective.pathConnectedSpace
    resolutionOverlapHomeomorph.symm.continuous

/-- The two contractible complex charts and their path-connected overlap prove
simple connectivity of the resolution itself. -/
instance resolution_simplyConnectedSpace : SimplyConnectedSpace Resolution :=
  inferInstanceAs (SimplyConnectedSpace (OpenGluing resolutionTransition))

end Smoothability.Kummer
