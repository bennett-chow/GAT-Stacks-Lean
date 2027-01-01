/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-! # Scalar algebra at a good point in the separation argument

Here qi,qj stand for the actual squared gradient norms. The geometric
consumer must produce the scaled-gradient comparison from its small
gradient difference. This lemma isolates the scale-independent potential
bound used in Bamler III, `Cl_nabzizj_geq_la2`.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- Small scalar defects and a controlled scaled gradient comparison
bound the second potential independently of the small scale. Only the
first potential needs an upper bound at the point. -/
theorem potential_le_of_scalar_defects_and_scaled_gradient_bound
    {ρ τi τj R qi qj fi fj Wi Wj Y Z : ℝ}
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) (hτj : ρ ≤ τj) (horder : τj ≤ τi)
    (hτi : τi ≤ 2 * ρ) (hR : -1 ≤ R) (hqi : 0 ≤ qi) (hqj : 0 ≤ qj)
    (hWi : -Y ≤ Wi) (hWj : Wj ≤ 0) (hfi : fi ≤ Z)
    (hei : |fi - Wi - τi * (qi + R)| ≤ 1)
    (hej : |fj - Wj - τj * (qj + R)| ≤ 1)
    (hgrad : τj ^ 2 * qj ≤ 2 * (τi ^ 2 * qi) + 6 * ρ) :
    fj ≤ 22 * (1 + |Y| + |Z|) := by
  let A := 1 + |Y| + |Z|
  have hA : 1 ≤ A := by
    dsimp only [A]
    linarith only [abs_nonneg Y, abs_nonneg Z]
  have hYA : Y + Z + 1 ≤ A := by
    dsimp only [A]
    linarith only [le_abs_self Y, le_abs_self Z]
  have hτj0 : 0 ≤ τj := hρ.1.le.trans hτj
  have hτi0 : 0 ≤ τi := hτj0.trans horder
  have hτi2 : τi ≤ 2 := hτi.trans (by linarith only [hρ.2])
  have hsoli : τi * (qi + R) ≤ A := by
    linarith only [(abs_le.mp hei).1, hfi, hWi, hYA]
  have hRi : -τi ≤ τi * R := by
    have hh := mul_le_mul_of_nonneg_left hR hτi0
    nlinarith only [hh]
  have henergyi : τi * qi ≤ 3 * A := by
    nlinarith only [hsoli, hRi, hτi2, hA]
  have hscaled : τi ^ 2 * qi ≤ 6 * A * ρ := by
    have h1 := mul_le_mul_of_nonneg_left henergyi hτi0
    have h2 := mul_le_mul_of_nonneg_right hτi (by linarith only [hA] : 0 ≤ 3 * A)
    nlinarith only [h1, h2]
  have hscaledj : τj ^ 2 * qj ≤ 18 * A * ρ := by
    have hh := mul_le_mul_of_nonneg_right hA hρ.1.le
    nlinarith only [hgrad, hscaled, hh]
  have henergyj : τj * qj ≤ 18 * A := by
    have hm := mul_le_mul_of_nonneg_right hτj (mul_nonneg hτj0 hqj)
    have hh : ρ * (τj * qj) ≤ ρ * (18 * A) := by
      nlinarith only [hm, hscaledj]
    exact (mul_le_mul_iff_of_pos_left hρ.1).mp hh
  have hscalarj : τj * R ≤ 3 * A := by
    have hnonneg := mul_nonneg hτi0 hqi
    have hgap := mul_nonneg (sub_nonneg.mpr horder) (by linarith only [hR] : 0 ≤ R + 1)
    nlinarith only [hsoli, hnonneg, hgap, hτi2, hτj0, hA]
  nlinarith only [(abs_le.mp hej).2, hWj, henergyj, hscalarj, hA]

end RicciFlow.Bamler.Structure
