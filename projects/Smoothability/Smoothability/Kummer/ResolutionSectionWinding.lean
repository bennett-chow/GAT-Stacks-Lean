/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionSection
public import TauCeti.Topology.Circle.Degree

/-! # Boundary winding of the actual resolution section

The unit-circle restriction of the right fibre coordinate is one quarter times inverse square.
Its winding multiplies loop degree by minus two. Comparison with singular local homology and
Euler evaluation remains a separate obligation.
-/

public section
noncomputable section

namespace Smoothability.Kummer

/-- The direction of the original right-chart section on its unit-circle boundary. -/
@[expose] def resolutionSectionBoundaryDirection : C(Circle, Circle) :=
  ⟨fun z => z⁻¹ ^ 2, by fun_prop⟩

/-- The boundary direction is tied to the actual fibre expression, with its positive scale. -/
theorem resolutionSectionRightFiber_circle (z : Circle) :
    resolutionSectionRightFiber z = (1 / 4 : ℂ) * (resolutionSectionBoundaryDirection z : ℂ) := by
  simp only [resolutionSectionRightFiber, resolutionSectionLeftFiber, Circle.normSq_coe,
    resolutionSectionBoundaryDirection, ContinuousMap.coe_mk, Circle.coe_pow,
    Circle.coe_inv_eq_conj]
  norm_num
  ring

/-- Winding of the actual boundary direction is minus twice the original loop degree. -/
theorem resolutionSectionBoundaryDirection_degree {x : Circle} (γ : Path x x) :
    Circle.degree (γ.map resolutionSectionBoundaryDirection.continuous) =
      -2 * Circle.degree γ := by
  calc
    _ = Circle.degree (γ.inv.map (continuous_pow 2)) :=
      Circle.degree_congr _ _ (fun _ => rfl)
    _ = (2 : ℤ) * (-Circle.degree γ) := by
      rw [Circle.degree_map_pow, Circle.degree_inv]
      norm_num
    _ = _ := by ring

end Smoothability.Kummer
