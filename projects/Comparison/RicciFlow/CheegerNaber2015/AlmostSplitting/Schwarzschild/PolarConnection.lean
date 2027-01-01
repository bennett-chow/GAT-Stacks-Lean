/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Radial
import Mathlib.Data.Fin.VecNotation

/-! # The Levi-Civita coefficient calculation off the Schwarzschild bolt

Use indices (r, τ, z, φ, t), where z is the spherical height coordinate.
The periodic coordinate and longitude need only be local. All displayed
coefficient derivatives below use the ordinary real derivative.
-/

noncomputable section

namespace DifferentialGeometry.Schwarzschild.Polar

abbrev Field := ℝ → ℝ → ℝ

theorem sum_coordinates (f : Fin 5 → ℝ) :
    ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_four]; abel

/-- The diagonal entries of the actual polar metric of the research construction. -/
def diag (m : ℝ) (i : Fin 5) (r z : ℝ) : ℝ :=
  ![r / (r - m), (r - m) / r, r ^ 2 / (1 - z ^ 2), r ^ 2 * (1 - z ^ 2), 1] i

/-- Coordinate derivatives of r,z-dependent fields in the indicated five-chart. -/
def coordDeriv (j : Fin 5) (f : Field) (r z : ℝ) : ℝ :=
  if j = 0 then deriv (fun s => f s z) r else
    if j = 2 then deriv (fun y => f r y) z else 0

/-- Metric diagonal differentiated in a coordinate direction. -/
def diagJet (m : ℝ) (j i : Fin 5) (r z : ℝ) : ℝ :=
  if j = 0 then ![-m / (r - m) ^ 2, m / r ^ 2, 2 * r / (1 - z ^ 2),
    2 * r * (1 - z ^ 2), 0] i else
  if j = 2 then ![0, 0, 2 * z * r ^ 2 / (1 - z ^ 2) ^ 2, -2 * z * r ^ 2, 0] i else 0

theorem partial_diag {m r z : ℝ} (hm : 0 < m) (hr : m < r) (hz : 0 < 1 - z ^ 2)
    (j i : Fin 5) : coordDeriv j (diag m i) r z = diagJet m j i r z := by
  have hr₀ : r ≠ 0 := (hm.trans hr).ne'
  have hm₀ : r - m ≠ 0 := (sub_pos.mpr hr).ne'
  have hz₀ := hz.ne'
  fin_cases j <;> fin_cases i <;> simp [coordDeriv,diag,diagJet]
  all_goals try simp (disch := first | assumption | positivity | fun_prop (disch := positivity))
    [deriv_fun_div, deriv_fun_sub, deriv_fun_pow', deriv_id'', deriv_const,Finset.sum_range_succ]
  all_goals field_simp [hr₀,hm₀,hz₀] <;> ring

/-- The polar Christoffel symbols, with the contravariant index first. -/
def gamma (m : ℝ) (k i j : Fin 5) (r z : ℝ) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => -m / (2 * r * (r - m))
  | 0, 1, 1 => -m * (r - m) / (2 * r ^ 3)
  | 0, 2, 2 => -(r - m) / (1 - z ^ 2)
  | 0, 3, 3 => -(r - m) * (1 - z ^ 2)
  | 1, 0, 1 | 1, 1, 0 => m / (2 * r * (r - m))
  | 2, 0, 2 | 2, 2, 0 | 3, 0, 3 | 3, 3, 0 => 1 / r
  | 2, 2, 2 => z / (1 - z ^ 2)
  | 2, 3, 3 => z * (1 - z ^ 2)
  | 3, 2, 3 | 3, 3, 2 => -z / (1 - z ^ 2)
  | _, _, _ => 0

/-- First-kind Koszul formula with the upper index raised by the inverse
of the diagonal metric. -/
def metricChristoffel (m : ℝ) (k i j : Fin 5) (r z : ℝ) : ℝ :=
  ((if k = j then coordDeriv i (diag m k) r z else 0) +
   (if k = i then coordDeriv j (diag m k) r z else 0) -
   (if i = j then coordDeriv k (diag m i) r z else 0)) / (2 * diag m k r z)

set_option maxHeartbeats 1000000 in
-- The coordinate proof checks all 125 triples of frame indices.
theorem gamma_eq_metricChristoffel {m r z : ℝ} (hm : 0 < m) (hr : m < r)
    (hz : 0 < 1 - z ^ 2) (k i j : Fin 5) : gamma m k i j r z = metricChristoffel m k i j r z := by
  have hr₀ : r ≠ 0 := (hm.trans hr).ne'
  have hm₀ : r - m ≠ 0 := (sub_pos.mpr hr).ne'
  have hz₀ := hz.ne'
  unfold metricChristoffel
  simp only [partial_diag hm hr hz]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [gamma,diag,diagJet]
    <;> field_simp [hr₀,hm₀,hz₀] <;> ring

end DifferentialGeometry.Schwarzschild.Polar
