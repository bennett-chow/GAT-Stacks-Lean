/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The logarithmic threshold: finite excess energy without convergence

Source: Differential Geometry Stacks Project, harmonic maps, "Cylinders"
(`/threetheorems/geometric-analysis/harmonic-maps/cylinders.html#theorem`, with `#design`
and `#ends`). Fix `p > 1/2` and write `e = exp 1`. The page designs a loop of closed curves
whose energy is
`E(t) = π + 2π / ((t + e) (log (t + e))^(2p))`, `t ≥ 0`,
and whose radial distance traveled from the initial parallel, `r(y) = ∫₁^y b(s) ds`, grows at
the rate `ṙ(t)` with `E'(t) = -2π ṙ(t)²`.

* **Excess energy.** `∫₀^∞ (E(t) - π) dt = 2π / (2p - 1)` is finite for every `p > 1/2`
  (`integral_excess`). Substituting `y = log (t + e)`, `dy = dt / (t + e)`, turns the integral
  into `2π ∫₁^∞ y^(-2p) dy`.
* **Design identity.** In the variable `y = log (t + e)` write `E = π A(y)` with
  `A(y) = 1 + 2 e^(-y) y^(-2p)` and set `b(y) = y^(-p) √(1 + 2p/y)`. Then
  `A'(y) = -2 e^(-y) b(y)²` (`hasDerivAt_profile`). Since `dy/dt = 1/(t + e) = e^(-y)`, the
  chain rule gives `E'(t) = -2π ṙ(t)²` with `ṙ = e^(-y) b(y)` (`energy_eq`,
  `hasDerivAt_energy`), and the distance travelled is `∫₀^T ṙ dt = ∫₁^(log (T+e)) b(y) dy`
  (`integral_radialSpeed`).
* **Threshold.** For `y ≥ 1`, `y^(-p) ≤ b(y) ≤ √(1 + 2p) y^(-p)`. Hence `b` is integrable on
  `(1, ∞)` exactly when `p > 1` (`integrableOn_speed_iff`), and for `p ≤ 1` the distance
  `∫₁^Y b ≥ log Y` tends to infinity (`tendsto_integral_speed`): the loop escapes every compact
  set although its excess energy is finite.
-/

namespace RicciFlow.Analysis.LogThresholdEscape

open MeasureTheory Set Filter Topology

/-- The excess energy `E(t) - π = 2π / ((t + e) (log (t + e))^(2p))` of the loop over the
energy infimum `π` in the winding-one class (attained by a limiting closed geodesic only
when `p > 1`; for `1/2 < p ≤ 1` it is not attained); `e = exp 1`, and the power is the real
power `Real.rpow`. It is positive for `t ≥ 0`, where `log (t + e) ≥ 1`. -/
noncomputable def excess (p t : ℝ) : ℝ :=
  2 * Real.pi / ((t + Real.exp 1) * Real.log (t + Real.exp 1) ^ (2 * p))

/-- The design profile `A(y) = 1 + 2 e^(-y) y^(-2p)` in the logarithmic variable
`y = log (t + e)`; the energy is `E = π A(y)`. -/
noncomputable def profile (p y : ℝ) : ℝ := 1 + 2 * Real.exp (-y) * y ^ (-(2 * p))

/-- The radial speed in the logarithmic variable, `b(y) = y^(-p) √(1 + 2p/y)`. It is the
derivative of the radial distance traveled from the initial parallel with respect to
`y = log (t + e)`. -/
noncomputable def speed (p y : ℝ) : ℝ := y ^ (-p) * Real.sqrt (1 + 2 * p / y)

/-- The energy of the loop at time `t`, `E(t) = π A(log (t + e))`. -/
noncomputable def energy (p t : ℝ) : ℝ := Real.pi * profile p (Real.log (t + Real.exp 1))

/-- The radial speed in time, `ṙ(t) = e^(-y) b(y)` with `y = log (t + e)`; the factor
`e^(-y) = 1/(t + e)` is `dy/dt`. -/
noncomputable def radialSpeed (p t : ℝ) : ℝ :=
  Real.exp (-Real.log (t + Real.exp 1)) * speed p (Real.log (t + Real.exp 1))

/-- `t + e > 0` for `t ≥ 0`. -/
lemma shift_pos {t : ℝ} (ht : 0 ≤ t) : 0 < t + Real.exp 1 := by
  linarith [Real.exp_pos 1]

/-- `log (t + e) ≥ 1` for `t ≥ 0`, since `log e = 1` and `log` is increasing. -/
lemma one_le_log_shift {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (t + Real.exp 1) := by
  have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ t + Real.exp 1 by linarith)
  rwa [Real.log_exp] at h

/-- `e^(-log (t + e)) = 1/(t + e)`. -/
lemma exp_neg_log_shift {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-Real.log (t + Real.exp 1)) = 1 / (t + Real.exp 1) := by
  rw [Real.exp_neg, Real.exp_log (shift_pos ht), one_div]

/-- `y = log (t + e)` has derivative `1/(t + e)`. -/
lemma hasDerivAt_log_shift {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.log (s + Real.exp 1)) (1 / (t + Real.exp 1)) t :=
  ((hasDerivAt_id t).add_const (Real.exp 1)).log (shift_pos ht).ne'

/-- `b` is continuous on `(0, ∞)`. -/
lemma continuousOn_speed (p : ℝ) : ContinuousOn (speed p) (Ioi 0) := fun y hy =>
  ((Real.continuousAt_rpow_const y (-p) (Or.inl (ne_of_gt hy))).mul
    ((continuousAt_const.add (continuousAt_const.div continuousAt_id
      (ne_of_gt hy))).sqrt)).continuousWithinAt

/-- `b(y) ≥ 0` for `y ≥ 0`. -/
lemma speed_nonneg (p : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ speed p y :=
  mul_nonneg (Real.rpow_nonneg hy _) (Real.sqrt_nonneg _)

/-- Lower bound `y^(-p) ≤ b(y)` for `y > 0`, using `p ≥ 0` so that `1 + 2p/y ≥ 1`. -/
lemma rpow_le_speed {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) : y ^ (-p) ≤ speed p y := by
  have h1 : 1 ≤ Real.sqrt (1 + 2 * p / y) :=
    Real.one_le_sqrt.mpr (by have : 0 ≤ 2 * p / y := by positivity
                             linarith)
  calc y ^ (-p) = y ^ (-p) * 1 := (mul_one _).symm
    _ ≤ speed p y := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hy.le _)

/-- Upper bound `b(y) ≤ √(1 + 2p) y^(-p)` for `y ≥ 1`, using `p ≥ 0` so that
`2p/y ≤ 2p`. -/
lemma speed_le {p y : ℝ} (hp : 0 ≤ p) (hy : 1 ≤ y) :
    speed p y ≤ Real.sqrt (1 + 2 * p) * y ^ (-p) := by
  have h : 2 * p / y ≤ 2 * p := div_le_self (by positivity) hy
  rw [speed, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith))
    (Real.rpow_nonneg (by linarith) _)

/-- **Excess energy.** For `p > 1/2` the excess `E(t) - π` is integrable on `(0, ∞)` and
`∫₀^∞ (E(t) - π) dt = 2π / (2p - 1)`. Proof: `F(t) = -(2π/(2p - 1)) (log (t + e))^(1 - 2p)`
has derivative `E(t) - π ≥ 0`, `F(0) = -2π/(2p - 1)` since `log e = 1`, and `F(t) → 0`
because `1 - 2p < 0` (this is where `p > 1/2` is used). -/
theorem integral_excess {p : ℝ} (hp : 1 / 2 < p) :
    MeasureTheory.IntegrableOn (excess p) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, excess p t = 2 * Real.pi / (2 * p - 1) := by
  have hq : 0 < 2 * p - 1 := by linarith
  set F : ℝ → ℝ := fun t =>
    -(2 * Real.pi / (2 * p - 1)) * Real.log (t + Real.exp 1) ^ (-(2 * p - 1)) with hF
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (excess p t) t := by
    intro t ht
    have ht : (0 : ℝ) ≤ t := ht
    have hL := one_le_log_shift ht
    have hd := ((hasDerivAt_log_shift ht).rpow_const (p := -(2 * p - 1))
      (Or.inl (by linarith))).const_mul (-(2 * Real.pi / (2 * p - 1)))
    convert hd using 1
    rw [excess, show -(2 * p - 1) - 1 = -(2 * p) by ring,
      Real.rpow_neg (by linarith : (0 : ℝ) ≤ Real.log (t + Real.exp 1))]
    have h1 : 0 < Real.log (t + Real.exp 1) ^ (2 * p) := Real.rpow_pos_of_pos (by linarith) _
    have h2 := shift_pos ht
    field_simp
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ excess p t := by
    intro t ht
    have ht : (0 : ℝ) ≤ t := le_of_lt ht
    exact div_nonneg (by positivity) (mul_nonneg (shift_pos ht).le
      (Real.rpow_nonneg (by linarith [one_le_log_shift ht]) _))
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlog : Tendsto (fun t : ℝ => Real.log (t + Real.exp 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h := ((tendsto_rpow_neg_atTop hq).comp hlog).const_mul (-(2 * Real.pi / (2 * p - 1)))
    rw [mul_zero] at h
    exact h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, hF]
  simp

/-- **Design identity.** For `p ≥ 0` and `y > 0`, `A'(y) = -2 e^(-y) b(y)²`. Differentiating,
`A'(y) = -2 e^(-y) y^(-2p) - 4p e^(-y) y^(-2p-1) = -2 e^(-y) y^(-2p) (1 + 2p/y)`, and
`b(y)² = y^(-2p) (1 + 2p/y)` because `1 + 2p/y ≥ 0` (here `p ≥ 0` is used). -/
theorem hasDerivAt_profile {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) :
    HasDerivAt (profile p) (-2 * Real.exp (-y) * speed p y ^ 2) y := by
  have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_neg' (x := y)).exp
  have h2 := Real.hasDerivAt_rpow_const (p := -(2 * p)) (Or.inl hy.ne')
  have h := ((h1.const_mul 2).mul h2).const_add 1
  have hs : speed p y ^ 2 = y ^ (-(2 * p)) * (1 + 2 * p / y) := by
    rw [speed, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_two,
      ← Real.rpow_mul hy.le, show -p * 2 = -(2 * p) by ring]
  convert h using 1
  · funext x
    rfl
  · rw [hs, Real.rpow_sub_one hy.ne']
    field_simp
    ring

/-- The energy has the closed form `E(t) = π + 2π / ((t + e) (log (t + e))^(2p))` for
`t ≥ 0`, using `e^(-log (t + e)) = 1/(t + e)` and `y^(-2p) = 1/y^(2p)` for `y ≥ 1`. -/
theorem energy_eq (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    energy p t = Real.pi + excess p t := by
  have hL := one_le_log_shift ht
  have h1 : 0 < Real.log (t + Real.exp 1) ^ (2 * p) := Real.rpow_pos_of_pos (by linarith) _
  have h2 := shift_pos ht
  rw [energy, profile, excess, Real.exp_neg, Real.exp_log h2,
    Real.rpow_neg (by linarith : (0 : ℝ) ≤ Real.log (t + Real.exp 1))]
  field_simp

/-- **Energy law along the loop.** For `p ≥ 0` and `t ≥ 0`, `E'(t) = -2π ṙ(t)²`. Chain rule:
`E'(t) = π A'(y) dy/dt` with `y = log (t + e) ≥ 1 > 0`, `A'(y) = -2 e^(-y) b(y)²`
(`hasDerivAt_profile`, which uses `p ≥ 0`) and `dy/dt = 1/(t + e) = e^(-y)`. -/
theorem hasDerivAt_energy {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    HasDerivAt (energy p) (-2 * Real.pi * radialSpeed p t ^ 2) t := by
  have hL := one_le_log_shift ht
  have h := ((hasDerivAt_profile hp (by linarith : 0 < Real.log (t + Real.exp 1))).comp t
    (hasDerivAt_log_shift ht)).const_mul Real.pi
  refine h.congr_deriv ?_
  rw [radialSpeed, exp_neg_log_shift ht]
  have h2 := shift_pos ht
  field_simp

/-- **Distance travelled.** For `p ≥ 0` and `T ≥ 0`, `∫₀^T ṙ dt = ∫₁^(log (T + e)) b(y) dy`:
the substitution `y = log (t + e)`, `dy = dt/(t + e)`, which maps `[0, T]` into `[1, ∞)` where
`b` is continuous. -/
theorem integral_radialSpeed {p T : ℝ} (_hp : 0 ≤ p) (hT : 0 ≤ T) :
    ∫ t in (0)..T, radialSpeed p t = ∫ y in (1)..Real.log (T + Real.exp 1), speed p y := by
  have hI : ∀ x ∈ uIcc (0 : ℝ) T, 0 ≤ x := fun x hx => by
    rw [uIcc_of_le hT] at hx; exact hx.1
  have hcongr : EqOn (radialSpeed p)
      (fun t => (speed p ∘ fun s => Real.log (s + Real.exp 1)) t * (1 / (t + Real.exp 1)))
      (uIcc 0 T) := fun x hx => by
    simp only [radialSpeed, Function.comp, exp_neg_log_shift (hI x hx), mul_comm]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_mul_deriv' (fun x hx => hasDerivAt_log_shift (hI x hx))]
  · simp
  · exact ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const)
      fun x hx => (shift_pos (hI x hx)).ne'
  · refine (continuousOn_speed p).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact lt_of_lt_of_le one_pos (one_le_log_shift (hI x hx))

/-- **Threshold.** For `p ≥ 0`, `b` is integrable on `(1, ∞)` exactly when `p > 1`. By the
bounds `y^(-p) ≤ b(y) ≤ √(1 + 2p) y^(-p)` on `[1, ∞)` (both use `p ≥ 0`), integrability of
`b` is equivalent to that of `y^(-p)`, i.e. to `-p < -1`. -/
theorem integrableOn_speed_iff {p : ℝ} (hp : 0 ≤ p) :
    MeasureTheory.IntegrableOn (speed p) (Set.Ioi 1) ↔ 1 < p := by
  have hmeas : ∀ q : ℝ, AEStronglyMeasurable (fun y : ℝ => y ^ q) (volume.restrict (Ioi 1)) :=
    fun q => (ContinuousOn.rpow_const continuousOn_id
      fun x hx => Or.inl (ne_of_gt (lt_trans one_pos hx))).aestronglyMeasurable measurableSet_Ioi
  have hspeed : AEStronglyMeasurable (speed p) (volume.restrict (Ioi 1)) :=
    ((continuousOn_speed p).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi
  constructor
  · intro h
    have hi : IntegrableOn (fun y : ℝ => y ^ (-p)) (Ioi 1) := by
      refine Integrable.mono' h (hmeas _) (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
      intro y hy
      have hy : (1 : ℝ) < y := hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact rpow_le_speed hp (by linarith)
    have := (integrableOn_Ioi_rpow_iff one_pos).mp hi
    linarith
  · intro h
    have hi : IntegrableOn (fun y : ℝ => Real.sqrt (1 + 2 * p) * y ^ (-p)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine Integrable.mono' hi hspeed (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro y hy
    have hy : (1 : ℝ) < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (speed_nonneg p (by linarith))]
    exact speed_le hp hy.le

/-- **Escape for `p ≤ 1`.** For `0 ≤ p ≤ 1`, `∫₁^Y b(y) dy → ∞` as `Y → ∞`. For `y ≥ 1`,
`b(y) ≥ y^(-p) ≥ y^(-1)` (using `p ≥ 0`, then `p ≤ 1`), so `∫₁^Y b ≥ log Y → ∞`. -/
theorem tendsto_integral_speed {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Filter.Tendsto (fun Y => ∫ s in (1)..Y, speed p s) Filter.atTop Filter.atTop := by
  refine tendsto_atTop_mono' _ ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hsub : uIcc 1 Y ⊆ Ioi 0 := by
    rw [uIcc_of_le hY]; exact fun x hx => lt_of_lt_of_le one_pos hx.1
  have hinv : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 1 Y :=
    (continuousOn_inv₀.mono fun x hx => ne_of_gt (hsub hx)).intervalIntegrable
  have hb : IntervalIntegrable (speed p) volume 1 Y :=
    ((continuousOn_speed p).mono hsub).intervalIntegrable
  calc Real.log Y = ∫ s in (1)..Y, s⁻¹ := by
        rw [integral_inv_of_pos one_pos (by linarith), div_one]
    _ ≤ ∫ s in (1)..Y, speed p s := by
        refine intervalIntegral.integral_mono_on hY hinv hb fun s hs => ?_
        have hs1 : (1 : ℝ) ≤ s := hs.1
        calc s⁻¹ = s ^ (-1 : ℝ) := (Real.rpow_neg_one s).symm
          _ ≤ s ^ (-p) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
          _ ≤ speed p s := rpow_le_speed hp (by linarith)

end RicciFlow.Analysis.LogThresholdEscape
