/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarConnection

/-! # Ricci contraction from the differentiated polar Christoffel symbols -/

noncomputable section

namespace DifferentialGeometry.Schwarzschild.Polar

/-- Trace of the connection at a fixed first lower index. -/
def traceGamma (m : ℝ) (i : Fin 5) (r z : ℝ) : ℝ := ∑ k, gamma m k i k r z

theorem traceGamma_eq (m : ℝ) (i : Fin 5) :
    traceGamma m i = fun r _ => if i = 0 then 2 / r else 0 := by
  funext r z
  fin_cases i <;> norm_num [traceGamma, sum_coordinates,gamma] <;> ring

/-- The coordinate Ricci tensor from the connection coefficients, including
the differentiated connection and both quadratic connection terms. -/
def ricciCoeff (m : ℝ) (i j : Fin 5) (r z : ℝ) : ℝ :=
  (∑ k, coordDeriv k (gamma m k i j) r z) - coordDeriv j (traceGamma m i) r z +
    ∑ k, ∑ l, (gamma m k k l r z * gamma m l i j r z - gamma m k j l r z * gamma m l i k r z)

/-- The four nonzero diagonal terms in the divergence of the connection. -/
def divDiagonal (m : ℝ) (i : Fin 5) (r z : ℝ) : ℝ :=
  ![m * (2 * r - m) / (2 * r ^ 2 * (r - m) ^ 2),
    m * (2 * r - 3 * m) / (2 * r ^ 4),
    -1 / (1 - z ^ 2) + (1 + z ^ 2) / (1 - z ^ 2) ^ 2,
    -(1 - z ^ 2) + (1 - 3 * z ^ 2), 0] i

set_option maxHeartbeats 1000000 in
-- The coordinate proof reduces 25 entries before differentiating the seven nonconstant terms.
theorem divGamma_eq {m r z : ℝ} (hm : 0 < m) (hr : m < r) (hz : 0 < 1 - z ^ 2)
    (i j : Fin 5) : (∑ k, coordDeriv k (gamma m k i j) r z) =
      if i = j then divDiagonal m i r z else 0 := by
  have hr₀ : r ≠ 0 := (hm.trans hr).ne'
  have hm₀ : r - m ≠ 0 := (sub_pos.mpr hr).ne'
  have hzm := hz.ne'
  fin_cases i <;> fin_cases j <;> norm_num [sum_coordinates,coordDeriv,gamma,divDiagonal]
  all_goals try simp (disch := first | assumption | positivity | fun_prop (disch := positivity))
    [deriv_fun_div,deriv_fun_mul,deriv_fun_sub,deriv_fun_pow',Finset.sum_range_succ]
  all_goals field_simp [hr₀,hm₀,hzm]; ring

set_option maxHeartbeats 2400000 in
-- The contraction covers 25 entries with two five-dimensional dummy indices.
theorem ricciCoeff_eq_zero {m r z : ℝ} (hm : 0 < m) (hr : m < r) (hz : 0 < 1 - z ^ 2)
    (i j : Fin 5) : ricciCoeff m i j r z = 0 := by
  have hr₀ : r ≠ 0 := (hm.trans hr).ne'
  have hm₀ : r - m ≠ 0 := (sub_pos.mpr hr).ne'
  have hzm := hz.ne'
  rw [ricciCoeff,divGamma_eq hm hr hz,traceGamma_eq]
  fin_cases i <;> fin_cases j <;> norm_num [sum_coordinates,coordDeriv,gamma,divDiagonal]
  all_goals field_simp [hr₀,hm₀,hzm]; ring

end DifferentialGeometry.Schwarzschild.Polar
