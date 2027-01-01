import TwoRadius.FluxUniqueness
import TwoRadius.InfiniteOrbitEndpoint

open Filter Set Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

private theorem force_bound {a b c : ℝ → ℝ} {A B C : ℝ}
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in atTop, |axisForce (a t) (b t) (c t)| ≤ K/t^2 := by
  have h : Tendsto (fun t => axisForce (a t/t) (b t/t) (c t/t)) atTop (𝓝 (axisForce A B C)) := by
    unfold axisForce
    exact (((eb.length.const_mul 4).mul (ea.length.add eb.length)).mul
      (((ea.length.pow 2).add (eb.length.pow 2)).sub (ec.length.pow 2))).div
      (((ea.length.mul eb.length).mul ec.length).pow 2) (pow_ne_zero _ (mul_ne_zero
        (mul_ne_zero ea.pos.ne' eb.pos.ne') ec.pos.ne'))
  let K := |axisForce A B C|+1
  have hk : |axisForce A B C| < K := by dsimp [K]; linarith
  refine ⟨K,(abs_nonneg _).trans hk.le,?_⟩
  filter_upwards [h.abs.eventually (gt_mem_nhds hk),eventually_gt_atTop (0:ℝ)] with t ht tp
  have scale : axisForce (a t/t) (b t/t) (c t/t)=axisForce (a t) (b t) (c t)*t^2 := by
    unfold axisForce
    simp only [div_pow,← add_div,← sub_div,div_mul_div_comm]
    field_simp [tp.ne']
  apply (le_div_iff₀ (sq_pos_of_pos tp)).mpr
  rw [scale,abs_mul,abs_of_nonneg (sq_nonneg t)] at ht
  exact ht.le

private theorem ratio_rate {a b : ℝ → ℝ} {t : ℝ} (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (pa : 0<a t) (pb : 0<b t) :
    HasDerivAt (fun s => a s/b s-1) ((a t/b t)*(logRate a t-logRate b t)) t := by
  convert (((sa.differentiable (by simp) t).hasDerivAt.div
    (sb.differentiable (by simp) t).hasDerivAt pb.ne').sub_const 1) using 1
  unfold logRate; field_simp [pa.ne',pb.ne']

private theorem same_axis_of_flux {a b c w : ℝ → ℝ} {A C s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c)
    (ea : AxisEnd a A) (eb : AxisEnd b A) (ec : AxisEnd c C)
    (hw : Tendsto w atTop (𝓝 0))
    (dec : ∀ᶠ t in atTop, deriv w t ≤ -w t)
    (data : ∀ t ≥ s, 0<a t ∧ 0<b t ∧ 0<c t ∧ 0<w t ∧ DifferentiableAt ℝ w t ∧
      HasDerivAt (axisFlux w a b) (w t*(4*(a t^2-b t^2)*(a t^2+b t^2-c t^2)/(a t*b t*c t)^2)) t) :
    a s=b s := by
  let u := fun t => a t/b t-1
  let J := axisFlux w a b
  let p := fun t => a t/b t/w t
  let q := fun t => w t * axisForce (a t) (b t) (c t)
  have ratio : Tendsto (fun t => a t/b t) atTop (𝓝 1) := by
    have h := ea.length.div eb.length eb.pos.ne'
    rw [div_self eb.pos.ne'] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_div_div_cancel_right₀ ht.ne' _ _
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using ratio.sub_const 1
  have hJ : Tendsto J atTop (𝓝 0) := by
    change Tendsto (fun t => w t*(logRate a t-logRate b t)) atTop (𝓝 0)
    simpa using hw.mul (ea.rate_zero.sub eb.rate_zero)
  have rates (t : ℝ) (ht : s ≤ t) : HasDerivAt u (p t*J t) t ∧ HasDerivAt J (q t*u t) t := by
    obtain ⟨pa,pb,_,pw,_,flux⟩ := data t ht
    constructor
    · convert ratio_rate sa sb pa pb using 1
      dsimp [p,J,axisFlux]; field_simp [pw.ne']
    · convert flux using 1
      dsimp [q,u,axisForce]; field_simp [pb.ne']; ring
  obtain ⟨K,hK,force⟩ := force_bound ea eb ec
  have zero : ∀ᶠ t in atTop, u t=0 := by
    apply zero_of_decaying_flux (J := J) (w := w) hK (show (0:ℝ)≤2 by norm_num) hu hJ hw
    filter_upwards [eventually_ge_atTop s,dec,force,ratio.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
      with t ht damping coef slope
    obtain ⟨pa,pb,_,pw,dw,_⟩ := data t ht
    obtain ⟨du,dJ⟩ := rates t ht
    refine ⟨pw,du.differentiableAt,dJ.differentiableAt,dw,damping,?_,?_⟩
    · rw [dJ.deriv]; dsimp [q]; rw [abs_mul,abs_mul,abs_of_pos pw]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coef pw.le) (abs_nonneg _)
    · rw [du.deriv,abs_mul,abs_of_nonneg (show 0 ≤ p t by dsimp [p]; positivity)]
      change a t/b t/w t*|J t| ≤ _
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right slope.le (abs_nonneg _)) pw.le
  have reg (t : ℝ) (ht : s≤t) : ContinuousAt p t ∧ ContinuousAt q t := by
    obtain ⟨pa,pb,pc,pw,dw,_⟩ := data t ht
    have ha := sa.continuous.continuousAt (x := t)
    have hb := sb.continuous.continuousAt (x := t)
    have hc := sc.continuous.continuousAt (x := t)
    refine ⟨(ha.div hb pb.ne').div dw.continuousAt pw.ne',dw.continuousAt.mul ?_⟩
    unfold axisForce
    exact (((continuousAt_const.mul hb).mul (ha.add hb)).mul (((ha.pow 2).add (hb.pow 2)).sub
      (hc.pow 2))).div (((ha.mul hb).mul hc).pow 2) (by positivity)
  have ppos (t : ℝ) (ht : s≤t) : p t ≠ 0 := by
    obtain ⟨pa,pb,_,pw,_,_⟩ := data t ht
    exact (div_pos (div_pos pa pb) pw).ne'
  have left := (zero_pair_of_zero_tail reg rates ppos zero).1
  exact (div_eq_one_iff_eq (data s le_rfl).2.1.ne').mp (sub_eq_zero.mp left)

/-- Two equal limiting lengths in a diagonal SU(2) soliton chart give equal
orbit lengths at every regular point. Both possible comparisons with the
first axis are included. The signed curvature difference has no prescribed sign. -/
theorem equal_axes_of_equal_slopes {a b c f : ℝ → ℝ} {A B C s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)))
    (data : ∀ t ≥ s, 0<a t ∧ 0<b t ∧ 0<c t ∧ SolitonOnRay a b c f t) :
    (A=B → a s=b s) ∧ (A=C → a s=c s) := by
  let w := orbitWeight a b c f
  have hw := weight_zero ea eb ec ef
  have vol (t : ℝ) (ht : s≤t) : 0<w t ∧ HasDerivAt w (w t*(-orbitDrift a b c f t)) t := by
    obtain ⟨pa,pb,pc,_⟩ := data t ht
    refine ⟨mul_pos (mul_pos (mul_pos pa pb) pc) (Real.exp_pos _),?_⟩
    convert weight_rate (sa.differentiable (by simp) t) (sb.differentiable (by simp) t)
      (sc.differentiable (by simp) t) (sf.differentiable (by simp) t) pa pb pc using 1
    dsimp [w,orbitDrift]; ring
  have drift := orbitDrift_atTop sa sb sc sf ((eventually_ge_atTop s).mono data)
  have dec : ∀ᶠ t in atTop, deriv w t ≤ -w t := by
    filter_upwards [eventually_ge_atTop s,drift.eventually_ge_atTop 1] with t ht d
    rw [(vol t ht).2.deriv]
    nlinarith only [mul_nonneg (vol t ht).1.le (sub_nonneg.mpr d)]
  constructor
  · rintro rfl
    apply same_axis_of_flux sa sb sc ea eb ec hw dec
    intro t ht; obtain ⟨pa,pb,pc,sol⟩ := data t ht
    exact ⟨pa,pb,pc,(vol t ht).1,(vol t ht).2.differentiableAt,
      (triaxial_flux_rates sa sb sc sf pa pb pc sol).1⟩
  · rintro rfl
    apply same_axis_of_flux sa sc sb ea ec eb hw dec
    intro t ht; obtain ⟨pa,pb,pc,sol⟩ := data t ht
    exact ⟨pa,pc,pb,(vol t ht).1,(vol t ht).2.differentiableAt,
      (triaxial_flux_rates sa sb sc sf pa pb pc sol).2⟩

end TwoRadius.Orbit
