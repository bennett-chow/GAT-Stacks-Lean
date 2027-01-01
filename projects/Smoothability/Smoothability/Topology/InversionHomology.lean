/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PuncturedChart
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
public import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-! # Radial inversion acts trivially on punctured-space singular homology -/

public section
noncomputable section

open Set ContinuousMap DifferentialGeometry.Topology EuclideanGeometry

namespace Smoothability

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection onto the unit sphere is unchanged by unit inversion. -/
theorem radialProjection_comp_puncturedInversion :
    (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun.comp
      (ContinuousMap.ofClass (puncturedInversionHomeomorph (E := E))) =
        (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun := by
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    TauCeti.coe_complSingletonHomotopyEquivSphere_apply, sub_zero,
    coe_puncturedInversionHomeomorph]
  have hnorm : ‖inversion (0 : E) 1 (x : E)‖ = 1 / ‖(x : E)‖ :=
    norm_puncturedInversionHomeomorph x
  rw [hnorm, inversion_def]
  simp only [dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, smul_smul,
    one_div, inv_inv]
  congr 1
  have hx : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  field_simp

/-- On actual integral singular homology in every degree, punctured radial
inversion induces the identity. This concerns the punctured overlap, not the
local orientation character of inversion at a point on the unit sphere. -/
theorem integralHomologyMap_puncturedInversion (n : ℕ) :
    integralSingularHomologyMap n
      (ContinuousMap.ofClass (puncturedInversionHomeomorph (E := E))) = LinearMap.id := by
  let e := TauCeti.complSingletonHomotopyEquivSphere (0 : E)
  apply LinearMap.ext
  intro a
  apply (integralSingularHomologyHomotopyEquiv n e).injective
  change integralSingularHomologyMap n e.toFun
      (integralSingularHomologyMap n (ContinuousMap.ofClass puncturedInversionHomeomorph) a) =
    integralSingularHomologyMap n e.toFun a
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
  exact LinearMap.congr_fun (congrArg (integralSingularHomologyMap n)
    radialProjection_comp_puncturedInversion) a

end Smoothability
