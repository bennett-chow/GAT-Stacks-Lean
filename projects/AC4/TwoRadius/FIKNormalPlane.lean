import TwoRadius.FIKBundle
import TwoRadius.FIKCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open scoped InnerProductSpace ContDiff
noncomputable section
namespace TwoRadius.Orbit
namespace FIK

/-- The normal-plane metric in the smooth complex coordinate w with t=‖w‖².
All contractions here are Cartesian, including those at the zero section. -/
def normalMetric (L : Hopf.Base) (w u v : L.submodule) : ℝ :=
  K ‖w‖*(⟪u,v⟫_ℂ).re+
    cartesianCorrection (‖w‖^2)*(⟪w,u⟫_ℂ).re*(⟪w,v⟫_ℂ).re

theorem normalMetric_zero (L : Hopf.Base) (u v : L.submodule) :
    normalMetric L 0 u v=2*(⟪u,v⟫_ℂ).re := by norm_num [normalMetric,K]

/-- Both radial and angular coefficients of the Cartesian extension agree with
the published FIK metric in the punctured normal plane. -/
theorem normalMetric_polar (L : Hopf.Base) {w : L.submodule} (hw : w≠0) (u v : L.submodule) :
    normalMetric L w u v =
      density ‖w‖^2*((⟪w,u⟫_ℂ).re/‖w‖)*((⟪w,v⟫_ℂ).re/‖w‖) +
      4*solitonPolynomial (1+‖w‖^2/2) (Real.sqrt 2)*
        ((⟪w,u⟫_ℂ).im/‖w‖^2)*((⟪w,v⟫_ℂ).im/‖w‖^2) := by
  have q : 4*solitonPolynomial (1+‖w‖^2/2) (Real.sqrt 2)=‖w‖^2*K ‖w‖ := by
    rw [original_profile (sq_nonneg _)]; unfold Y K; ring
  rw [q,← vertical_coefficients]
  unfold normalMetric; field_simp [norm_ne_zero_iff.mpr hw]
  linear_combination (norm := ring_nf) -K ‖w‖*Hopf.polar_pairing L w u v hw

/-- Smoothness of all fixed normal-frame components, also at w=0. -/
theorem normalMetric_smooth (L : Hopf.Base) (u v : L.submodule) :
    ContDiff ℝ ∞ (fun w => normalMetric L w u v) := by
  have ns : ContDiff ℝ ∞ (fun w : L.submodule => ‖w‖^2) := contDiff_norm_sq ℂ
  have ip (y : L.submodule) : ContDiff ℝ ∞ (fun w : L.submodule => (⟪w,y⟫_ℂ).re) := by
    exact Complex.reCLM.contDiff.comp ((contDiff_id (𝕜 := ℝ) (E := L.submodule)).inner ℂ (contDiff_const (c := y)))
  apply contDiff_iff_contDiffAt.mpr
  intro w
  have corr := (correction_smooth (sq_nonneg ‖w‖)).comp w ns.contDiffAt
  have smoothK : ContDiff ℝ ∞ (fun w : L.submodule => K ‖w‖) :=
    (((contDiff_const.mul ns).add contDiff_const).div (ns.add contDiff_const) (fun z => by dsimp; positivity))
  exact (smoothK.contDiffAt.mul contDiffAt_const).add ((corr.mul (ip u).contDiffAt).mul (ip v).contDiffAt)

/-- In the original holomorphic bundle coordinates the squared fibre norm is
exp(logRadius t). Its expression in the regular coordinate w has a smooth,
nonvanishing dilation factor at the zero section. -/
def holomorphicFactor (t : ℝ) := (Real.sqrt 2*t+4)^((Real.sqrt 2-1)/2)

theorem holomorphicFactor_smooth {t : ℝ} (ht : 0≤t) : ContDiffAt ℝ ∞ holomorphicFactor t := by
  exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).rpow_const_of_ne (by dsimp; positivity)

theorem holomorphic_radius {t : ℝ} (ht : 0<t) :
    t*(holomorphicFactor t)^2=Real.exp (logRadius t) := by
  have pos : 0<Real.sqrt 2*t+4 := by positivity
  unfold holomorphicFactor logRadius
  rw [Real.exp_add,Real.exp_log ht,Real.rpow_def_of_pos pos,← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- The map on a fixed complex line from the moment radius to the published
holomorphic fibre coordinate is smooth at every vector, including zero. -/
theorem holomorphic_fibre_smooth (L : Hopf.Base) :
    ContDiff ℝ ∞ (fun w : L.submodule => holomorphicFactor (‖w‖^2) • w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  exact ((holomorphicFactor_smooth (sq_nonneg ‖w‖)).comp w
    (contDiff_norm_sq ℂ).contDiffAt).smul contDiffAt_id

private theorem factor_one_le {t : ℝ} (ht : 0≤t) : 1≤holomorphicFactor t := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  apply Real.one_le_rpow
  · linarith [mul_nonneg (Real.sqrt_nonneg 2) ht]
  · nlinarith [Real.sqrt_nonneg 2]

/-- The fibre change covers the whole original FIK bundle, preserving each
complex ray and sending the zero section to itself. -/
theorem holomorphic_fibre_bijective (L : Hopf.Base) :
    Function.Bijective (fun w : L.submodule => holomorphicFactor (‖w‖^2) • w) := by
  let R := fun r : ℝ => r*holomorphicFactor (r^2)
  have inc : StrictMonoOn R (Set.Ici 0) := by
    intro x hx y _ hxy
    have h : 0≤x := hx
    have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    have le : holomorphicFactor (x^2)≤holomorphicFactor (y^2) := by
      apply Real.rpow_le_rpow (by positivity)
      · nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (show 0≤y^2-x^2 by nlinarith)]
      · nlinarith [Real.sqrt_nonneg 2]
    exact (mul_lt_mul_of_pos_right hxy (zero_lt_one.trans_le (factor_one_le (sq_nonneg _)))).trans_le
      (mul_le_mul_of_nonneg_left le (h.trans hxy.le))
  have norm_map (w : L.submodule) : ‖holomorphicFactor (‖w‖^2) • w‖=R ‖w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_one_le (sq_nonneg _)))]
    exact mul_comm ..
  constructor
  · intro x y he
    have hn := congrArg norm he
    rw [norm_map,norm_map] at hn
    have eqn := inc.injOn (norm_nonneg x) (norm_nonneg y) hn
    dsimp only at he
    rw [eqn] at he
    exact (smul_right_injective _ (zero_lt_one.trans_le (factor_one_le (sq_nonneg _))).ne') he
  · intro y
    have c : Continuous R := continuous_iff_continuousAt.mpr fun z =>
      continuousAt_id.mul ((holomorphicFactor_smooth (sq_nonneg z)).continuousAt.comp (f := fun t : ℝ => t^2) (continuousAt_id.pow 2))
    have surj := intermediate_value_Icc (norm_nonneg y) c.continuousOn
    have lower : R 0=0 := by simp [R]
    have upper : ‖y‖≤R ‖y‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (factor_one_le (sq_nonneg ‖y‖)) (norm_nonneg y)
    obtain ⟨r,_,hy⟩ := surj (show ‖y‖∈Set.Icc (R 0) (R ‖y‖) from ⟨lower.le.trans (norm_nonneg y),upper⟩)
    have pos := zero_lt_one.trans_le (factor_one_le (sq_nonneg r))
    refine ⟨(holomorphicFactor (r^2))⁻¹ • y,?_⟩
    have hnorm : ‖(holomorphicFactor (r^2))⁻¹ • y‖=r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),← hy]; unfold R
      field_simp [pos.ne']
    dsimp only
    rw [hnorm,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

end FIK
end TwoRadius.Orbit
