import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two scalar estimates for the displayed comparison metrics in Figures 5.6 and 5.7. -/

open Filter Topology

namespace RicciFlow.PointedModels

/-- At a fixed radius in the comparison plane, the conformal coefficient is within
`A²/L²` of one throughout the disk of radius `A`. -/
theorem cigar_tip_error {L A r : ℝ} (hL : 0 < L) (hr : 0 ≤ r) (hrA : r ≤ A) :
    |L ^ 2 / (L ^ 2 + r ^ 2) - 1| ≤ A ^ 2 / L ^ 2 := by
  have hD : 0 < L ^ 2 + r ^ 2 := by positivity
  have he : 1 - L ^ 2 / (L ^ 2 + r ^ 2) = r ^ 2 / (L ^ 2 + r ^ 2) := by
    field_simp
    ring
  rw [abs_sub_comm, abs_of_nonneg (he.symm ▸ div_nonneg (sq_nonneg r) hD.le), he]
  calc
    r ^ 2 / (L ^ 2 + r ^ 2) ≤ r ^ 2 / L ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos hL) (by linarith [sq_nonneg r])
    _ ≤ A ^ 2 / L ^ 2 := by gcongr

/-- The cigar tip coefficients converge uniformly to one on every fixed disk. -/
theorem cigar_tip_uniform (A : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ r ∈ Set.Icc 0 A, |L ^ 2 / (L ^ 2 + r ^ 2) - 1| < ε := by
  have hlim : Tendsto (fun L : ℝ => A ^ 2 / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually_lt_const hε] with L hL hbound
  intro r hr
  exact (cigar_tip_error hL hr.1 hr.2).trans_lt hbound

/-- The King–Rosenau coefficient in the chart with angular period `4π`. -/
noncomputable def rosenauCoefficient (x t : ℝ) : ℝ :=
  Real.sinh (-t) / (Real.cosh x + Real.cosh t)

/-- Quantitative error on a strip, at original flow time `t ≤ 0`. -/
theorem rosenau_strip_error {x t A : ℝ} (hx : |x| ≤ A) (ht : t ≤ 0) :
    |rosenauCoefficient x t - 1| ≤ 2 * (Real.cosh A + 1) * Real.exp t := by
  let D := Real.cosh x + Real.cosh t
  have hD : 0 < D := add_pos (Real.cosh_pos x) (Real.cosh_pos t)
  have he : 1 - rosenauCoefficient x t = (Real.cosh x + Real.exp t) / D := by
    unfold rosenauCoefficient D
    rw [Real.sinh_neg]
    field_simp
    linarith [Real.cosh_add_sinh t]
  have hcosh : Real.cosh x ≤ Real.cosh A :=
    Real.cosh_le_cosh.mpr (hx.trans (le_abs_self A))
  have hprod : 1 ≤ Real.exp t * (2 * D) := by
    have hlower : (Real.exp t)⁻¹ ≤ 2 * D := by
      dsimp [D]
      rw [Real.cosh_eq t, Real.exp_neg]
      linarith [Real.exp_pos t, Real.cosh_pos x]
    calc
      1 = Real.exp t * (Real.exp t)⁻¹ := (mul_inv_cancel₀ (Real.exp_pos t).ne').symm
      _ ≤ Real.exp t * (2 * D) := mul_le_mul_of_nonneg_left hlower (Real.exp_pos t).le
  rw [abs_sub_comm, abs_of_nonneg (he.symm ▸ div_nonneg
    (add_nonneg (Real.cosh_pos x).le (Real.exp_pos t).le) hD.le), he]
  calc
    (Real.cosh x + Real.exp t) / D ≤ (Real.cosh A + 1) / D :=
      div_le_div_of_nonneg_right (add_le_add hcosh (Real.exp_le_one_iff.mpr ht)) hD.le
    _ ≤ (Real.cosh A + 1) * (2 * Real.exp t) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [one_div, mul_assoc, mul_left_comm, mul_comm] using
        (div_le_iff₀ hD).mpr (show 1 ≤ 2 * Real.exp t * D by linarith only [hprod])
    _ = _ := by ring

/-- Uniformity in both space and recentered time. The same chart is used on the
entire rectangle `|x| ≤ A, |s| ≤ B`; the original flow time is `s - T`. -/
theorem rosenau_window_uniform (A B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ x s : ℝ, |x| ≤ A → |s| ≤ B →
      |rosenauCoefficient x (s - T) - 1| < ε := by
  have hlim : Tendsto (fun T : ℝ => (2 * (Real.cosh A + 1) * Real.exp B) * Real.exp (-T))
      atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * (Real.cosh A + 1) * Real.exp B)
  filter_upwards [eventually_ge_atTop B, hlim.eventually_lt_const hε] with T hT hbound
  intro x s hx hs
  have hsB : s ≤ B := (le_abs_self s).trans hs
  calc
    |rosenauCoefficient x (s - T) - 1| ≤ 2 * (Real.cosh A + 1) * Real.exp (s - T) :=
      rosenau_strip_error hx (sub_nonpos.mpr (hsB.trans hT))
    _ ≤ 2 * (Real.cosh A + 1) * Real.exp (B - T) := by gcongr
    _ = (2 * (Real.cosh A + 1) * Real.exp B) * Real.exp (-T) := by
      rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    _ < ε := hbound

end RicciFlow.PointedModels

#print axioms RicciFlow.PointedModels.cigar_tip_error
#print axioms RicciFlow.PointedModels.cigar_tip_uniform
#print axioms RicciFlow.PointedModels.rosenau_strip_error
#print axioms RicciFlow.PointedModels.rosenau_window_uniform
