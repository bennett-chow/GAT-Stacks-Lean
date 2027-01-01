/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Algebraic.Form

/-! # Quantitative reconstruction of algebraic curvature from sectional values -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Curvature
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Diagonal values on the radius-two ball control all unit-vector evaluations
of an algebraic curvature form, in every dimension. -/
theorem algebraic_curvature_bound_of_diagonal_bound
    {B : V → V → V → V → ℝ} (hB : IsAlgCurvForm B) {K : ℝ}
    (hd : ∀ x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → |B x y x y| ≤ K)
    {x y z w : V} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : |B x y z w| ≤ (9 / 2 : ℝ) * K := by
  have hthree (a b c : V) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 2) (hc : ‖c‖ ≤ 1) :
      |B a b c b| ≤ (3 / 2 : ℝ) * K := by
    have hac : ‖a + c‖ ≤ 2 := (norm_add_le a c).trans (by linarith)
    have hsum := abs_le.mp (hd (a + c) b hac hb)
    have h1 := abs_le.mp (hd a b (by linarith) hb)
    have h2 := abs_le.mp (hd c b (by linarith) hb)
    have he : B (a + c) b (a + c) b = B a b a b + 2 * B a b c b + B c b c b := by
      rw [hB.add_left, hB.add_three, hB.add_three, hB.pair_swap c b a b]
      ring
    rw [he] at hsum
    exact abs_le.mpr ⟨by linarith [hsum.1, h1.2, h2.2],
      by linarith [hsum.2, h1.1, h2.1]⟩
  have hcyc (a b c d : V) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
      (hc : ‖c‖ ≤ 1) (hd' : ‖d‖ ≤ 1) :
      |B a b c d - B b c a d| ≤ (9 / 2 : ℝ) * K := by
    have hbd : ‖b + d‖ ≤ 2 := (norm_add_le b d).trans (by linarith)
    have hs := abs_le.mp (hthree a (b + d) c ha hbd hc)
    have h1 := abs_le.mp (hthree a b c ha (by linarith) hc)
    have h2 := abs_le.mp (hthree a d c ha (by linarith) hc)
    have he : B a (b + d) c (b + d) =
        B a b c b + (B a b c d - B b c a d) + B a d c d := by
      rw [hB.add_two, hB.add_four, hB.add_four,
        hB.pair_swap a d c b, hB.anti_first c b a d]
      ring
    rw [he] at hs
    exact abs_le.mpr ⟨by linarith [hs.1, h1.2, h2.2],
      by linarith [hs.2, h1.1, h2.1]⟩
  have h1 := abs_le.mp (hcyc x y z w hx hy hz hw)
  have h2 := abs_le.mp (hcyc y z x w hy hz hx hw)
  have h3 := hB.bianchi x y z w
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

end RicciFlow.Geometry.Curvature
