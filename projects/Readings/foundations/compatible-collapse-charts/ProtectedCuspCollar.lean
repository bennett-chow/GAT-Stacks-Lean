/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! # A line factor in a thin hyperbolic collar

In local lifts of the two torus angles the curvature -1/4 cusp has metric
dz² + exp(-z) (a² du² + b² dv²). We pull it back by changing the height
unit, compare with the frozen product on the slab, and integrate the
unit ball of the flat limit with one short periodic direction.
-/

set_option autoImplicit false
noncomputable section
open Real Metric Set
namespace RicciFlow.Geometrization.ProtectedCuspCollar

abbrev Coordinates := ℝ × (ℝ × ℝ)

/-- Horizontal form of the rectangular torus with marked periods. -/
def flatForm (a b : ℝ) (u v : ℝ × ℝ) : ℝ :=
  a^2*u.1*v.1+b^2*u.2*v.2

/-- Bilinear form of the cusp metric on angle-chart tangent vectors. -/
def cuspForm (a b z : ℝ) (u v : Coordinates) : ℝ :=
  u.1*v.1+exp (-z)*flatForm a b u.2 v.2

def heightChart (z₀ r : ℝ) (p : Coordinates) : Coordinates :=
  (z₀+r*p.1,p.2)

def heightDifferential (r : ℝ) : Coordinates →L[ℝ] Coordinates :=
  (r • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The Fréchet derivative multiplies only the height tangent by r. -/
-- BEGIN READER height_chart_derivative
theorem height_chart_derivative (z₀ r : ℝ) (p : Coordinates) :
    HasFDerivAt (heightChart z₀ r) (heightDifferential r) p := by
  exact (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.const_smul r).const_add z₀).prodMk
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
-- END READER height_chart_derivative

/-- Pull back the covariant tensor in both tangent arguments and divide
by the square of the viewing radius. -/
-- BEGIN READER rescaled_cusp_form
theorem rescaled_cusp_form (a b z₀ r : ℝ) (hr : 0 < r) (p u v : Coordinates) :
    cuspForm a b (heightChart z₀ r p).1 (heightDifferential r u) (heightDifferential r v)/r^2 =
      u.1*v.1+exp (-r*p.1)*(exp (-z₀)/r^2*flatForm a b u.2 v.2) := by
  change ((r*u.1)*(r*v.1)+exp (-(z₀+r*p.1))*flatForm a b u.2 v.2)/r^2 = _
  rw [neg_add, exp_add]
  field_simp
-- END READER rescaled_cusp_form

/-- On a coordinate slab the metric lies between multiples of the frozen
product with constants depending only on the width and the scale. -/
-- BEGIN READER compare_on_slab
theorem compare_on_slab {r L s : ℝ} (hr : 0 ≤ r) (hs : |s| ≤ L)
    (h u : ℝ) (hu : 0 ≤ u) :
    exp (-r*L)*(h^2+u) ≤ h^2+exp (-r*s)*u ∧
    h^2+exp (-r*s)*u ≤ exp (r*L)*(h^2+u) := by
  have hl : 0 ≤ L := (abs_nonneg s).trans hs
  obtain ⟨hmin,hmax⟩ := abs_le.mp hs
  have lower : exp (-r*L) ≤ exp (-r*s) := exp_le_exp.mpr (by nlinarith)
  have upper : exp (-r*s) ≤ exp (r*L) := exp_le_exp.mpr (by nlinarith)
  have e₁ : exp (-r*L) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have e₂ : 1 ≤ exp (r*L) := one_le_exp_iff.mpr (by positivity)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right lower hu, mul_le_mul_of_nonneg_right e₁ (sq_nonneg h)]
  · nlinarith [mul_le_mul_of_nonneg_right upper hu, mul_le_mul_of_nonneg_right e₂ (sq_nonneg h)]
-- END READER compare_on_slab

/-- The two normalized periods at the marked torus are 1/10 and 1 / ε. -/
-- BEGIN READER two_visible_periods
theorem two_visible_periods {ε : ℝ} (hε : 0 < ε) :
    (ε^2/10)/ε^2 = 1/10 ∧ ε/ε^2 = 1 / ε := by
  constructor <;> field_simp
-- END READER two_visible_periods

/-- The long circle actually gives the usual distances on the interval
[-L,L] once its period is at least 4L. At the same time every point of
the short circle is within 1 / 20 of every other point. -/
-- BEGIN READER periods_as_metric_spaces
theorem periods_as_metric_spaces {ε L : ℝ} (hε : 0 < ε) (hL : 4 * L ≤ 1 / ε)
    {x y : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L) (u v : AddCircle (1 / 10 : ℝ)) :
    dist (x : AddCircle (1 / ε)) (y : AddCircle (1 / ε)) = |x-y| ∧ dist u v ≤ 1 / 20 := by
  constructor
  · rw [dist_eq_norm]
    change ‖((x-y : ℝ) : AddCircle (1 / ε))‖ = |x-y|
    apply (AddCircle.norm_coe_eq_abs_iff _ (one_div_pos.mpr hε).ne').mpr
    rw [abs_of_pos (one_div_pos.mpr hε)]
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [dist_eq_norm]
    have h := AddCircle.norm_le_half_period (1 / 10 : ℝ) (x := u-v) (by norm_num)
    norm_num at h ⊢
    exact h
-- END READER periods_as_metric_spaces

/-- Slice the unit ball of R² × S¹ (circumference 1/10) by its shortest
angular coordinate. Each slice has planar area π(1-t²). -/
-- BEGIN READER flat_test_volume
theorem flat_test_volume :
    (∫ t in (-(1 / 20 : ℝ))..(1 / 20), π*(1-t^2)) = 1199 * π / 12000 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const, integral_pow]
    norm_num
    ring
  · exact intervalIntegrable_const
  · exact (continuous_id.pow 2).intervalIntegrable _ _
-- END READER flat_test_volume

/-- A center's lower curvature bound on its enlarged ball controls its
physical scale if that ball contains a negative curvature witness. -/
-- BEGIN READER touching_negative_point
theorem touching_negative_point {M : Type*} [PseudoMetricSpace M] {p q : M}
    {r U A : ℝ} (hr : 0 < r) (hU : 0 < U) (hA : 300 * U < A)
    (hreach : dist p q ≤ U * r) (K : M → ℝ)
    (hcurv : ∀ x ∈ ball p (A * r), -(1 / (A * r) ^ 2) ≤ K x)
    (hneg : K q ≤ -(1 / 9)) :
    U * r < 1 / 100 := by
  have hAp : 0 < A := by linarith
  have hm : q ∈ ball p (A * r) := by
    rw [mem_ball, dist_comm]
    exact hreach.trans_lt (mul_lt_mul_of_pos_right (by linarith) hr)
  have hK := (hcurv q hm).trans hneg
  have bound : A * r ≤ 3 := by
    have hsq : (A * r)^2 ≤ 9 := by
      have hh : 1/9 ≤ 1/(A * r)^2 := by linarith
      exact (one_div_le_one_div (by norm_num : (0:ℝ) < 9) (by positivity)).mp hh
    nlinarith [mul_pos hAp hr]
  nlinarith [mul_lt_mul_of_pos_right hA hr]
-- END READER touching_negative_point

end RicciFlow.Geometrization.ProtectedCuspCollar

#print axioms RicciFlow.Geometrization.ProtectedCuspCollar.height_chart_derivative
#print axioms RicciFlow.Geometrization.ProtectedCuspCollar.rescaled_cusp_form
#print axioms RicciFlow.Geometrization.ProtectedCuspCollar.compare_on_slab
#print axioms RicciFlow.Geometrization.ProtectedCuspCollar.two_visible_periods
#print axioms RicciFlow.Geometrization.ProtectedCuspCollar.periods_as_metric_spaces
#print axioms RicciFlow.Geometrization.ProtectedCuspCollar.flat_test_volume
#print axioms RicciFlow.Geometrization.ProtectedCuspCollar.touching_negative_point
