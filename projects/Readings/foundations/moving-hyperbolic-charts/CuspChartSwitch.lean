/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moving a horotorus in an expanding hyperbolic cusp

In the metric t (ds² + exp(-s) q), translate the radial coordinate by a
smooth cutoff of the fraction of elapsed logarithmic time. A fixed point
has an explicitly computable time derivative in local flat coordinates.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff

namespace RicciFlow.Geometrization.CuspChartSwitch

/-- Fraction of the elapsed logarithmic time on the doubling interval. -/
def logFraction (T t : ℝ) : ℝ := Real.log (t / T) / Real.log 2

/-- A smooth cutoff constant on the first and last quarter of this fraction. -/
def cutoff (u : ℝ) : ℝ := Real.smoothTransition (2 * u - 1 / 2)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cutoff_zero {u : ℝ} (hu : u ≤ 1 / 4) : cutoff u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_one {u : ℝ} (hu : 3 / 4 ≤ u) : cutoff u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem logFraction_mem {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc T (2 * T)) :
    logFraction T t ∈ Icc 0 1 := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have low : 1 ≤ t / T := (le_div_iff₀ hT).2 (by simpa using ht.1)
  have high : t / T ≤ 2 := (div_le_iff₀ hT).2 ht.2
  exact ⟨div_nonneg (Real.log_nonneg low) logTwo.le,
    (div_le_one logTwo).2 (Real.log_le_log (lt_of_lt_of_le zero_lt_one low) high)⟩

theorem logFraction_hasDerivAt {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    HasDerivAt (logFraction T) (1 / (t * Real.log 2)) t := by
  have h := (((hasDerivAt_id t).div_const T).log (div_ne_zero ht.ne' hT.ne')).div_const
    (Real.log 2)
  convert! h using 1
  simp only [id_eq]
  field_simp

/-- At each time this translation is a homeomorphism on the extended product.
On a truncated cusp one uses its restriction to a buffered collar. -/
def chart {Y : Type*} [TopologicalSpace Y] (T δ t : ℝ) : ℝ × Y ≃ₜ ℝ × Y where
  toFun p := (p.1 + δ * cutoff (logFraction T t), p.2)
  invFun p := (p.1 - δ * cutoff (logFraction T t), p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem chart_on_end_intervals {Y : Type*} [TopologicalSpace Y]
    (p : ℝ × Y) {T δ t : ℝ} :
    (logFraction T t ≤ 1 / 4 → chart T δ t p = p) ∧
    (3 / 4 ≤ logFraction T t → chart T δ t p = (p.1 + δ, p.2)) := by
  constructor
  · intro h
    change (p.1 + δ * cutoff _, p.2) = p
    simp [cutoff_zero h]
  · intro h
    change (p.1 + δ * cutoff _, p.2) = _
    simp [cutoff_one h]

/-- Half the displacement occurs at geometric-mean time, halfway along the log clock. -/
theorem chart_at_geometric_mean {Y : Type*} [TopologicalSpace Y] (p : ℝ × Y) (δ : ℝ)
    {T : ℝ} (hT : 0 < T) : chart T δ (Real.sqrt 2 * T) p = (p.1 + δ / 2, p.2) := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have midTime : logFraction T (Real.sqrt 2 * T) = 1 / 2 := by
    rw [logFraction, mul_div_cancel_right₀ _ hT.ne', Real.log_sqrt (by norm_num)]
    field_simp
  have half : cutoff (1 / 2) = 1 / 2 := by
    rw [cutoff, show (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 by norm_num,
      Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
    field_simp
    ring
  change (p.1 + δ * cutoff _, p.2) = _
  rw [midTime, half]
  congr 2
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In local flat coordinates the spatial derivative of a radial translation
is the identity on every tangent vector. -/
theorem chart_spatial_derivative (T δ t : ℝ) (p : ℝ × E) :
    HasFDerivAt (chart T δ t : ℝ × E → ℝ × E) (ContinuousLinearMap.id ℝ (ℝ × E)) p := by
  have formula : (chart T δ t : ℝ × E → ℝ × E) =
      (fun z => z + (δ * cutoff (logFraction T t), 0)) := by
    funext z
    exact Prod.ext rfl (by simp [chart])
  rw [formula]
  exact (hasFDerivAt_id (𝕜 := ℝ) p).add_const _

/-- Squared length for the Euclidean horizontal metric in the warped cusp.
When E is the tangent plane to the flat torus, this is its local metric. -/
def cuspSqLength (t s : ℝ) (v : ℝ × E) : ℝ :=
  t * (v.1 ^ 2 + Real.exp (-s) * ‖v.2‖ ^ 2)

/-- Evaluate the metric on the actual spatial derivative of the chart. -/
theorem chart_pullback_length (T δ t : ℝ) (p v : ℝ × E) :
    cuspSqLength t (chart T δ t p).1 (fderiv ℝ (chart T δ t : ℝ × E → ℝ × E) p v) =
      t * (v.1 ^ 2 + Real.exp (-(δ * cutoff (logFraction T t))) * Real.exp (-p.1) * ‖v.2‖ ^ 2) := by
  rw [(chart_spatial_derivative T δ t p).fderiv]
  change t * (v.1 ^ 2 + Real.exp (-(p.1 + δ * cutoff (logFraction T t))) * ‖v.2‖ ^ 2) = _
  rw [neg_add, Real.exp_add]
  ring

/-- Time derivative of a fixed point, with both its radial and horizontal components. -/
theorem chart_time_derivative (δ : ℝ) (p : ℝ × E) {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    HasDerivAt (fun u => chart T δ u p)
      (δ * deriv cutoff (logFraction T t) / (t * Real.log 2), 0) t := by
  have hc := (cutoff_smooth.differentiable (by simp) (logFraction T t)).hasDerivAt
  have radial := ((hc.comp t (logFraction_hasDerivAt hT ht)).const_mul δ).const_add p.1
  have pair := radial.prodMk (hasDerivAt_const t p.2)
  convert! pair using 1
  exact Prod.ext (by ring) rfl

/-- In the expanding cusp metric the exact speed is proportional to 1 / √t. -/
theorem chart_physical_speed (δ : ℝ) (p : ℝ × E) {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    Real.sqrt (cuspSqLength t (chart T δ t p).1 (deriv (fun u => chart T δ u p) t)) =
      |δ| * |deriv cutoff (logFraction T t)| / (Real.sqrt t * Real.log 2) := by
  rw [(chart_time_derivative δ p hT ht).deriv]
  simp only [cuspSqLength, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, Real.sqrt_mul ht.le, Real.sqrt_sq_eq_abs,
    abs_div, abs_mul, abs_of_pos ht, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hs := Real.sq_sqrt ht.le
  have hspos := Real.sqrt_pos.2 ht
  field_simp
  rw [hs]
  ring

/-- One constant works for all initial times, all heights and all displacements
throughout the doubling interval. -/
theorem exists_uniform_speed_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T δ t : ℝ) (p : ℝ × E), 0 < T → t ∈ Icc T (2 * T) →
      Real.sqrt (cuspSqLength t (chart T δ t p).1 (deriv (fun u => chart T δ u p) t)) ≤
        C * |δ| / Real.sqrt t := by
  have logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : Continuous (fun u => |deriv cutoff u|) := (cutoff_smooth.continuous_deriv (by simp)).abs
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    hc.continuousOn
  refine ⟨(|deriv cutoff m| + 1) / Real.log 2, by positivity, ?_⟩
  intro T δ t p hT htime
  have ht : 0 < t := hT.trans_le htime.1
  have hder : |deriv cutoff (logFraction T t)| ≤ |deriv cutoff m| + 1 :=
    (hm (logFraction_mem hT htime)).trans (by linarith)
  rw [chart_physical_speed δ p hT ht]
  calc
    _ ≤ |δ| * (|deriv cutoff m| + 1) / (Real.sqrt t * Real.log 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hder (abs_nonneg _)) (by positivity)
    _ = _ := by ring

#print axioms cutoff_smooth
#print axioms cutoff_zero
#print axioms cutoff_one
#print axioms logFraction_mem
#print axioms logFraction_hasDerivAt
#print axioms chart_on_end_intervals
#print axioms chart_at_geometric_mean
#print axioms chart_spatial_derivative
#print axioms chart_pullback_length
#print axioms chart_time_derivative
#print axioms chart_physical_speed
#print axioms exists_uniform_speed_bound

end RicciFlow.Geometrization.CuspChartSwitch
