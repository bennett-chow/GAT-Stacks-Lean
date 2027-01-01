import TwoRadius.FIKDistanceCoordinate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Topology Set
open scoped ContDiff

namespace TwoRadius.Orbit.FIK

/-- The original variable log |z|² in a holomorphic fibre coordinate. Its
additive constant amounts to dilating the complex fibres. -/
noncomputable def logRadius (t : ℝ) :=
  Real.log t+(Real.sqrt 2-1)*Real.log (Real.sqrt 2*t+4)

theorem logRadius_rate {t : ℝ} (ht : 0<t) : HasDerivAt logRadius (2/Y t) t := by
  have hsq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hq : 0<Real.sqrt 2*t+4 := by positivity
  have d := (((hasDerivAt_id t).const_mul (Real.sqrt 2)).add_const 4).log hq.ne'
  convert (Real.hasDerivAt_log ht.ne').add (d.const_mul (Real.sqrt 2-1)) using 1 <;> try rfl
  simp only [id_eq,mul_one]
  unfold Y; field_simp [ht.ne',hq.ne']; ring_nf
  simp [hsq]

theorem logRadius_strict : StrictMonoOn logRadius (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ h => (logRadius_rate h).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro t ht; rw [(logRadius_rate ht).deriv]; unfold Y
  have : 0<t := ht
  positivity

/-- In FIK's logarithmic variable l the scalar equation reads dφ/dl=F.
This form verifies it by a pullback along the moment coordinate. -/
theorem original_scalar_equation {t : ℝ} (ht : 0<t) :
    deriv (fun t : ℝ => 1+t/2) t =
      solitonPolynomial (1+t/2) (Real.sqrt 2)*deriv logRadius t := by
  have dy : 0<Y t := by unfold Y; positivity
  have d : HasDerivAt (fun u : ℝ => 1+u/2) (1/2) t := ((hasDerivAt_id t).div_const 2).const_add 1
  rw [d.deriv,(logRadius_rate ht).deriv]
  have f : solitonPolynomial (1+t/2) (Real.sqrt 2)=Y t/4 := by linarith only [original_profile ht.le]
  rw [f]; field_simp [dy.ne']; norm_num

/-- Pullback of 4 times the radial part F dl²/4 of the published metric to
r=√t. Its square root is exactly the density integrated to define arclength. -/
theorem original_radial_metric {r : ℝ} (hr : 0<r) :
    solitonPolynomial (1+r^2/2) (Real.sqrt 2) *
      (deriv (fun u => logRadius (u^2)) r)^2 = density r^2 := by
  have hp := sq_pos_of_pos hr
  have powRate : HasDerivAt (fun u : ℝ => u^2) (2*r) r := by simpa using hasDerivAt_pow 2 r
  have rate : HasDerivAt (fun u => logRadius (u^2)) (2/Y (r^2)*(2*r)) r := (logRadius_rate hp).comp (h := fun u : ℝ => u^2) r powRate
  rw [rate.deriv]
  have y : Y (r^2)=r^2*K r := by unfold Y K; ring
  have f : solitonPolynomial (1+r^2/2) (Real.sqrt 2)=Y (r^2)/4 := by linarith only [original_profile hp.le]
  rw [f,y]
  unfold density
  have hk2 := Real.sq_sqrt (K_pos r).le
  rw [div_pow,hk2]
  field_simp [hr.ne',(K_pos r).ne']; norm_num

/-- In Cartesian moment-fibre coordinates the vertical metric is
K Re⟨u,v⟩ + C Re⟨w,u⟩ Re⟨w,v⟩. These rational coefficients have no
singularity at the zero section. -/
noncomputable def cartesianCorrection (t : ℝ) :=
  (2-Real.sqrt 2)*((2+Real.sqrt 2)*t+8)/((t+2)*(Real.sqrt 2*t+4))

theorem vertical_coefficients (r : ℝ) :
    K r+cartesianCorrection (r^2)*r^2=density r^2 := by
  have hk2 := Real.sq_sqrt (K_pos r).le
  unfold density; rw [div_pow,hk2]
  have hp : 0<r^2+2 := by positivity
  have hq : 0<Real.sqrt 2*r^2+4 := by positivity
  unfold K cartesianCorrection; field_simp [hp.ne',hq.ne']; ring

theorem correction_smooth {t : ℝ} (ht : 0≤t) : ContDiffAt ℝ ∞ cartesianCorrection t := by
  unfold cartesianCorrection
  fun_prop (disch := positivity)

theorem momentAt_arc (r : ℝ) : momentAt (arc r)=r^2 := by
  unfold momentAt; rw [Function.leftInverse_invFun arc_strict.injective]

/-- The smooth-polar FIK circle has unit speed of collapse in geodesic
distance, independently of the incoming shrinker's bolt assumption. -/
theorem unit_bolt_slope :
    Tendsto (fun r => r*Real.sqrt (K r)/arc r) (𝓝[>] 0) (𝓝 1) := by
  have slope : Tendsto (fun r => arc r/r) (𝓝[>] 0) (𝓝 (density 0)) := by
    simpa [arc_zero,smul_eq_mul,div_eq_inv_mul] using (arc_rate 0).tendsto_slope_zero_right
  have cont : Continuous K := by unfold K; fun_prop (disch := intro r; positivity)
  have ratio := ((Real.continuous_sqrt.comp cont).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).div slope (density_pos 0).ne'
  have at0 : Real.sqrt (K 0)/density 0=1 := by
    have hk : K 0=2 := by norm_num [K]
    rw [density,hk,div_div_eq_mul_div,Real.mul_self_sqrt (by norm_num : 0≤(2:ℝ))]; norm_num
  change Tendsto (fun r => Real.sqrt (K r)/(arc r/r)) _ (𝓝 (Real.sqrt (K 0)/density 0)) at ratio
  rw [at0] at ratio
  apply ratio.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
  have ha : 0<arc r := by simpa only [arc_zero] using arc_strict hr
  field_simp [hr.ne',ha.ne']

end TwoRadius.Orbit.FIK
