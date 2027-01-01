/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with a prescribed rational top form.
-/
import TopFrame
import RationalRank
import FrameOrder
import FrameChange

/-! # The order depends only on the rational top form -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

/-- On both models, bases with the same wedge give identical minor
coefficients and therefore the same canonical order. -/
theorem frame_order_of_wedge {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]
    [IsLocallyNoetherian M] [Algebra ℂ X.functionField] {n : ℕ}
    (e : X.functionField ≃+* M.functionField)
    (Q R : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
    (h : exteriorPower.ιMulti X.functionField n Q = exteriorPower.ιMulti X.functionField n R)
    (y : M) : frameOrder e Q y = frameOrder e R y := by
  have hdet : Q.det R = 1 := by
    rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← h,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Q.det_self]
  unfold frameOrder
  rw [frame_minor_change_map Q R e y, hdet]
  simp only [map_one, inv_one, one_mul]

end MMPCheck.Projective
end
