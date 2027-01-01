/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RoundQuotientDistance
import RoundQuotientBalls

/-! # Ambient distance inside a projected ball -/

noncomputable section
set_option autoImplicit false
open InnerProductGeometry Metric
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.RoundSphereQuotient

local notation "A" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : A) 1

private local instance : Fact (Module.finrank ℝ A = 3 + 1) := ⟨by simp⟩

/-- If all nonidentity copies of the center are at least four radii away,
every pair of points of the open angular ball retains its ambient Riemannian
distance under projection. -/
theorem edist_proj_eq_on_quarter_ball (D : RoundSphereQuotient A 3) (x : S) (r : ℝ)
    (hsep : ∀ γ : D.Γ, γ ≠ 1 → 4 * r ≤ angle x.val (γ • x : S).val)
    (u v : S) (hu : angle x.val u.val < r) (hv : angle x.val v.val < r) :
    riemannianEDistOf D.gQuot (D.proj u) (D.proj v) =
      riemannianEDistOf (roundMetric (E := A) (n := 3)) u v := by
  apply (D.edist_proj_eq_iff_closest_lift u v).mpr
  intro γ
  by_cases hγ : γ = 1
  · simp [hγ]
  rw [riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide),
    riemannianEDistOf_roundMetric_eq_angle (n := 3) (by decide)]
  exact ENNReal.ofReal_le_ofReal (D.closest_lift_on_quarter_ball x r hsep u v hu hv γ hγ).le
-- End of edist_proj_eq_on_quarter_ball

end DifferentialGeometry.Geometry.RoundSphereQuotient
