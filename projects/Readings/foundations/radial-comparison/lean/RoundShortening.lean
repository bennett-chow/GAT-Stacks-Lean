/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Fixed-endpoint latitude variations of a unit great circle -/
noncomputable section

namespace RicciFlow.Geometry.RoundShortening

open Real MeasureTheory Set
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

def vector (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

theorem norm_sq_vector (x y z : ℝ) : ‖vector x y z‖^2 = x^2 + y^2 + z^2 := by
  simp [vector, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- The path parameter ranges from zero to π. Its longitude is mθ, so L=mπ. -/
def path (m a θ : ℝ) : Space :=
  vector (cos (a*sin θ)*cos (m*θ)) (cos (a*sin θ)*sin (m*θ)) (sin (a*sin θ))

-- BEGIN READER on_sphere
theorem on_sphere (m a θ : ℝ) : ‖path m a θ‖ = 1 := by
  have h := norm_sq_vector (cos (a*sin θ)*cos (m*θ)) (cos (a*sin θ)*sin (m*θ)) (sin (a*sin θ))
  change ‖path m a θ‖^2 = _ at h
  nlinarith [sq_nonneg (cos (a*sin θ)), sin_sq_add_cos_sq (a*sin θ),
    congrArg (fun x : ℝ => (cos (a*sin θ))^2*x) (sin_sq_add_cos_sq (m*θ)),
    norm_nonneg (path m a θ), mul_pow (cos (a*sin θ)) (cos (m*θ)) 2,
    mul_pow (cos (a*sin θ)) (sin (m*θ)) 2]
-- END READER on_sphere

-- BEGIN READER fixed_ends
theorem fixed_ends (m a : ℝ) : path m a 0 = path m 0 0 ∧ path m a π = path m 0 π := by
  simp [path]
-- END READER fixed_ends

def velocity (m a θ : ℝ) : Space :=
  vector (-sin (a*sin θ)*(a*cos θ)*cos (m*θ) - cos (a*sin θ)*sin (m*θ)*m)
    (-sin (a*sin θ)*(a*cos θ)*sin (m*θ) + cos (a*sin θ)*cos (m*θ)*m)
    (cos (a*sin θ)*(a*cos θ))

-- BEGIN READER path_derivative
theorem path_derivative (m a θ : ℝ) : HasDerivAt (path m a) (velocity m a θ) θ := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have lat := (Real.hasDerivAt_sin θ).const_mul a
  have lon := (hasDerivAt_id θ).const_mul m
  have hc := lat.cos
  have hs := lat.sin
  have h1 := hc.mul lon.cos
  have h2 := hc.mul lon.sin
  have h : HasDerivAt (fun t => (path m a t).ofLp) (velocity m a θ).ofLp θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · apply h1.congr_deriv
      simp [velocity, vector]
      ring
    · apply h2.congr_deriv
      simp [velocity, vector]
      ring
    · change HasDerivAt (fun u => sin (a*sin u)) (cos (a*sin θ)*(a*cos θ)) θ
      simpa [mul_comm] using hs
  exact T.hasFDerivAt.comp_hasDerivAt θ h
-- END READER path_derivative

-- BEGIN READER speed_squared
theorem speed_squared (m a θ : ℝ) :
    ‖deriv (path m a) θ‖^2 = (a*cos θ)^2 + m^2*cos (a*sin θ)^2 := by
  rw [(path_derivative m a θ).deriv, velocity, norm_sq_vector]
  linear_combination (sin (a*sin θ)^2*(a*cos θ)^2+cos (a*sin θ)^2*m^2) *
    sin_sq_add_cos_sq (m*θ) + (a*cos θ)^2 * sin_sq_add_cos_sq (a*sin θ)
-- END READER speed_squared


/-- Half the integrated squared speed with respect to original arclength s=mθ. -/
def energy (m a : ℝ) : ℝ := (∫ θ in (0:ℝ)..π, ‖deriv (path m a) θ‖^2) / (2*m)

def loss (a : ℝ) : ℝ := ∫ θ in (0:ℝ)..π, sin (a*sin θ)^2

-- BEGIN READER energy_change
theorem energy_change {m : ℝ} (hm : 0 < m) (a : ℝ) :
    energy m a - m*π/2 = (a^2*(π/2)-m^2*loss a)/(2*m) := by
  have split (θ : ℝ) : (a*cos θ)^2 + m^2*cos (a*sin θ)^2 =
      a^2*cos θ^2 + m^2*(1-sin (a*sin θ)^2) := by
    linear_combination m^2 * sin_sq_add_cos_sq (a*sin θ)
  have hc : Continuous (fun θ : ℝ => cos θ^2) := by fun_prop
  have hs : Continuous (fun θ : ℝ => sin (a*sin θ)^2) := by fun_prop
  have hk : Continuous (fun θ : ℝ => (1:ℝ)-sin (a*sin θ)^2) := continuous_const.sub hs
  unfold energy loss
  simp_rw [speed_squared, split]
  rw [intervalIntegral.integral_add ((hc.intervalIntegrable (μ := volume) 0 π).const_mul _)
      ((hk.intervalIntegrable (μ := volume) 0 π).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (hs.intervalIntegrable 0 π),
    intervalIntegral.integral_const, integral_cos_sq]
  simp only [sub_zero, smul_eq_mul, mul_one, cos_pi, sin_pi, sin_zero, cos_zero,
    mul_zero, sub_self, zero_add]
  field_simp [hm.ne']
  ring
-- END READER energy_change

private theorem fourth_moment : (∫ θ in (0:ℝ)..π, sin θ^4) = 3*π/8 := by
  have h := integral_sin_pow (a := 0) (b := π) 2
  norm_num [integral_sin_sq] at h
  linarith

-- BEGIN READER latitude_deficit
theorem latitude_deficit {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1) :
    x^2-x^4/3 ≤ sin x^2 ∧ sin x^2 ≤ x^2 := by
  have h2 : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 1+x by linarith)]
  have h3 : x^3 ≤ x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h2)]
  have ht : 0 ≤ x-x^3/6 := by linarith
  have h := pow_le_pow_left₀ ht (Real.sin_ge_sub_cube hx) 2
  have hsin : |sin x| ≤ |x| := Real.abs_sin_le_abs
  constructor
  · nlinarith [sq_nonneg (x^3)]
  · exact sq_le_sq.mpr hsin
-- END READER latitude_deficit

-- BEGIN READER integrated_loss
theorem integrated_loss {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a^2*(π/2)-a^4*(π/8) ≤ loss a ∧ loss a ≤ a^2*(π/2) := by
  have hs : Continuous (fun θ : ℝ => sin (a*sin θ)^2) := by fun_prop
  have h2 : Continuous (fun θ : ℝ => sin θ^2) := by fun_prop
  have h4 : Continuous (fun θ : ℝ => sin θ^4) := by fun_prop
  have hc2 := (h2.intervalIntegrable (μ:=volume) (a:=0) (b:=π)).const_mul (a^2)
  have hc4 := (h4.intervalIntegrable (μ:=volume) (a:=0) (b:=π)).const_mul (a^4/3)
  have hh (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) π) :=
    latitude_deficit (mul_nonneg ha (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))
      (show a*sin θ ≤ 1 by calc
        a*sin θ ≤ a*1 := mul_le_mul_of_nonneg_left (sin_le_one _) ha
        _ ≤ 1 := by simpa using ha1)
  have low := intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le (hc2.sub hc4)
    (hs.intervalIntegrable 0 π) (fun θ hθ => show a^2*sin θ^2-a^4/3*sin θ^4 ≤ sin (a*sin θ)^2 by
      nlinarith [(hh θ hθ).1])
  have high := intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le
    (hs.intervalIntegrable 0 π) hc2
    (fun θ hθ => show sin (a*sin θ)^2 ≤ a^2*sin θ^2 by nlinarith [(hh θ hθ).2])
  rw [intervalIntegral.integral_sub hc2 hc4, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, fourth_moment, integral_sin_sq] at low
  rw [intervalIntegral.integral_const_mul, integral_sin_sq] at high
  simp only [sin_zero, cos_zero, sin_pi, cos_pi, zero_mul, sub_self, zero_add, sub_zero] at low high
  exact ⟨by unfold loss; linarith, by unfold loss; linarith⟩
-- END READER integrated_loss

-- BEGIN READER finite_energy_bounds
theorem finite_energy_bounds {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    let Q := m*π*a^2/4*((1/m)^2-1)
    Q ≤ energy m a - m*π/2 ∧ energy m a - m*π/2 ≤ Q + m*π*a^4/16 := by
  dsimp only
  rw [energy_change hm a]
  obtain ⟨hlo,hhi⟩ := integrated_loss ha ha1
  constructor
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<2*m)).mpr
    field_simp [hm.ne']
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hhi)]
  · apply (div_le_iff₀ (by positivity : (0:ℝ)<2*m)).mpr
    field_simp [hm.ne']
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hlo)]
-- END READER finite_energy_bounds

-- BEGIN READER beyond_the_antipode
theorem beyond_the_antipode {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 3) :
    energy (7/6) a < (7/6)*π/2 := by
  have h := (finite_energy_bounds (m:=7/6) (a:=a) (by norm_num) ha.le (by linarith)).2
  have hplus : 0 ≤ 1/3+a := by linarith
  have ha2 : a^2 ≤ 1/9 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hplus]
  have h4 : π*a^4 ≤ π*a^2/9 := by
    nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sq_nonneg a)) (sub_nonneg.mpr ha2)]
  norm_num at h
  nlinarith [mul_pos pi_pos (sq_pos_of_pos ha)]
-- END READER beyond_the_antipode


def length (m a : ℝ) : ℝ := ∫ θ in (0:ℝ)..π, ‖deriv (path m a) θ‖

-- BEGIN READER curve_length_bound
theorem curve_length_bound {m : ℝ} (hm : 0 < m) (a : ℝ) :
    length m a ≤ energy m a + m*π/2 := by
  let v : ℝ → ℝ := fun θ => ‖deriv (path m a) θ‖
  have hv : Continuous v := by
    have he : v = fun θ => sqrt ((a*cos θ)^2 + m^2*cos (a*sin θ)^2) := by
      ext θ
      rw [← speed_squared, Real.sqrt_sq (norm_nonneg _)]
    rw [he]
    fun_prop
  have h2 := (hv.pow 2).intervalIntegrable (μ := volume) 0 π
  have h1 := (hv.intervalIntegrable (μ := volume) 0 π).const_mul (2*m)
  have h := intervalIntegral.integral_mono_on (μ:=volume) pi_pos.le h1
    (h2.add (intervalIntegrable_const (c:=m^2)))
    (fun θ _ => show 2*m*v θ ≤ v θ^2+m^2 by nlinarith [sq_nonneg (v θ-m)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h2
      intervalIntegrable_const,
    intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul, Pi.pow_apply] at h
  change (∫ θ in (0:ℝ)..π, v θ) ≤ (∫ θ in (0:ℝ)..π, v θ^2)/(2*m) + m*π/2
  field_simp [hm.ne']
  linarith
-- END READER curve_length_bound

-- BEGIN READER shorter_sphere_path
theorem shorter_sphere_path {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 3) :
    length (7/6) a < (7/6)*π := by
  linarith [curve_length_bound (m:=7/6) (by norm_num) a, beyond_the_antipode ha ha1]
-- END READER shorter_sphere_path

-- BEGIN READER energy_quotient
theorem energy_quotient {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (fun a => 2*(energy m a-m*π/2)/a^2) (nhdsWithin 0 (Ioi 0))
      (nhds (m*π/2*((1/m)^2-1))) := by
  let C := m*π/2*((1/m)^2-1)
  have hupper : Filter.Tendsto (fun a : ℝ => C+m*π*a^2/8) (nhdsWithin 0 (Ioi 0)) (nhds C) := by
    have h : Continuous (fun a : ℝ => C+m*π*a^2/8) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi (0:ℝ)) (x := (0:ℝ))).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => C) (h:=fun a => C+m*π*a^2/8)
    tendsto_const_nhds hupper
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with a h1 h2
    change 0 < a at h1
    have h := (finite_energy_bounds hm h1.le h2.le).1
    apply (le_div_iff₀ (sq_pos_of_pos h1)).mpr
    dsimp [C]
    linarith
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with a h1 h2
    change 0 < a at h1
    have h := (finite_energy_bounds hm h1.le h2.le).2
    apply (div_le_iff₀ (sq_pos_of_pos h1)).mpr
    dsimp [C]
    linarith
-- END READER energy_quotient

end RicciFlow.Geometry.RoundShortening
