/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.ProjectivePlane
public import Smoothability.LinearAlgebra.BilinearForm.FiniteSums

/-! # Either oriented unit line on the actual complex projective plane -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson LinearMap.BilinForm

namespace Smoothability.Realization

/-- Choosing one of the two actual fundamental classes of CP² realizes either
integral unit line, with an integral isometry on singular cohomology. -/
theorem projectivePlane_realizes_integralLine (a : ℤ) (ha : IsUnit a) :
    ∃ u : integralSingularHomology 4 ProjectivePlane, IsFundamentalClass4 u ∧
      Nonempty ((intersectionForm u).IsometryEquiv (integralLine a)) := by
  obtain ⟨u, hu, e, he⟩ := projectivePlane_realizes_positive_unit
  let E := e.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  have hE (x : IntegralH2 ProjectivePlane) : E x = e x 0 := rfl
  have hpair (x y : IntegralH2 ProjectivePlane) : intersectionForm u x y = E x * E y := by
    simpa only [standardForm_apply, Fin.sum_univ_one, hE] using he x y
  rcases Int.isUnit_iff.mp ha with rfl | rfl
  · refine ⟨u, hu, ⟨{ toLinearEquiv := E, map_app' := ?_ }⟩⟩
    intro x y
    change integralLine 1 (E x) (E y) = intersectionForm u x y
    simpa only [integralLine_apply, one_mul] using (hpair x y).symm
  · refine ⟨-u, isFundamentalClass4_neg u hu,
      ⟨{ toLinearEquiv := E, map_app' := ?_ }⟩⟩
    intro x y
    change integralLine (-1) (E x) (E y) = intersectionForm (-u) x y
    simp only [intersectionForm_neg, LinearMap.neg_apply, integralLine_apply, neg_one_mul]
    exact congrArg Neg.neg (hpair x y).symm

end Smoothability.Realization
