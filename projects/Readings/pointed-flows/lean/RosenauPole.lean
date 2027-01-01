import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conformal coefficient at the right pole of the King–Rosenau sphere,
in the comparison coordinate of Figure 5.7 at observation time `-T`. -/

open Filter Topology

namespace RicciFlow.PointedModels

/-- At time `-T`, take `q = exp (-(2*T))` and radial coordinate `r` about the pole. -/
noncomputable def rosenauPolarCoefficient (q r : ℝ) : ℝ :=
  4 * (1 - q) / ((1 + r ^ 2) * (1 + q * r ^ 2))

/-- Exact difference from the coefficient of four times Hamilton's cigar metric. -/
theorem rosenau_pole_error {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    4 / (1 + r ^ 2) - rosenauPolarCoefficient q r = 4 * q / (1 + q * r ^ 2) := by
  have h₁ : 0 < 1 + r ^ 2 := by positivity
  have h₂ : 0 < 1 + q * r ^ 2 := by positivity
  unfold rosenauPolarCoefficient
  field_simp
  ring

/-- As the observation time moves into the past, one threshold works for every
radius in the polar chart, in particular on every fixed coordinate disk. -/
theorem rosenau_pole_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ r : ℝ,
      |rosenauPolarCoefficient (Real.exp (-(2 * T))) r - 4 / (1 + r ^ 2)| < ε := by
  have htime : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun T : ℝ => 4 * Real.exp (-(2 * T))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp htime).const_mul 4
  filter_upwards [hlim.eventually_lt_const hε] with T hT
  intro r
  let q := Real.exp (-(2 * T))
  have hq : 0 < q := Real.exp_pos _
  have hden : 1 ≤ 1 + q * r ^ 2 := le_add_of_nonneg_right (by positivity)
  change |rosenauPolarCoefficient q r - 4 / (1 + r ^ 2)| < ε
  rw [abs_sub_comm, rosenau_pole_error hq.le, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) hden).trans_lt hT

end RicciFlow.PointedModels

#print axioms RicciFlow.PointedModels.rosenau_pole_error
#print axioms RicciFlow.PointedModels.rosenau_pole_uniform
