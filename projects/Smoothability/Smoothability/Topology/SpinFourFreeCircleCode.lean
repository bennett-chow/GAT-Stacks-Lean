/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.SpinFourCircleCode
public import Smoothability.Topology.CocycleDiskSections
/-! # Comparing unnormalized SO(4) clutching maps by their Spin monodromy. -/
public section
noncomputable section
open TauCeti CliffordAlgebra
namespace Smoothability
local notation "SO₄" => QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
local notation "Spin₄" => spinGroup (realCliffordForm 4 0)

/-- Normalize an actual circle map by a constant left translation. -/
@[expose] def spinFourCircleNormalize (f : C(Sphere1, SO₄)) : C(Sphere1, SO₄) :=
  ContinuousMap.const Sphere1 (f Sphere1.east)⁻¹ * f

theorem spinFourCircleNormalize_east (f : C(Sphere1, SO₄)) :
    spinFourCircleNormalize f Sphere1.east = 1 := by
  simp [spinFourCircleNormalize]

/-- Normalization changes an SO(4) circle map by an actual free homotopy. -/
theorem spinFourCircle_homotopic_normalize (f : C(Sphere1, SO₄)) :
    f.Homotopic (spinFourCircleNormalize f) := by
  let : SimplyConnectedSpace Spin₄ :=
    simplyConnectedSpace_realCliffordSpinGroupZero 4 (by decide)
  let : PathConnectedSpace SO₄ :=
    (realCliffordSpinDoubleCoverZero 4).rightHom_surjective.pathConnectedSpace
      (continuous_realCliffordSpinDoubleCoverZero_rightHom 4)
  let γ := PathConnectedSpace.somePath (1 : SO₄) (f Sphere1.east)⁻¹
  exact ⟨{
    toFun := fun p => γ p.1 * f p.2
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp [spinFourCircleNormalize] }⟩

/-- The two-element monodromy code of an arbitrary equatorial transition map. -/
def spinFourFreeCircleCode (f : C(Sphere1, SO₄)) : Multiplicative (ZMod 2) :=
  spinFourCircleCode (spinFourCircleNormalize f) (spinFourCircleNormalize_east f)

/-- Equal codes produce a homotopy of the original, unnormalized transition maps. -/
theorem spinFourFreeCircleCode_eq_imp_homotopic (f g : C(Sphere1, SO₄))
    (h : spinFourFreeCircleCode f = spinFourFreeCircleCode g) : f.Homotopic g :=
  (spinFourCircle_homotopic_normalize f).trans
    ((spinFourCircleCode_eq_imp_homotopic _ _ _ _ h).trans
      (spinFourCircle_homotopic_normalize g).symm)

/-- The original coordinate change extends over a disk whenever its codes agree. -/
theorem spinFourFreeCircleCode_eq_diskExtension (f g : C(Sphere1, SO₄))
    (h : spinFourFreeCircleCode f = spinFourFreeCircleCode g) :
    ∃ u : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, SO₄), ∀ z : Sphere1,
      u ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = g z * (f z)⁻¹ :=
  exists_diskExtension_mul_inv_of_homotopic f g
    (spinFourFreeCircleCode_eq_imp_homotopic f g h)

end Smoothability
