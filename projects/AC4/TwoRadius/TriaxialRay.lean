import TwoRadius.AxisComparison

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

def orbitWeight (a b c f : ℝ → ℝ) (s : ℝ) := a s*b s*c s*Real.exp (-f s)
def axisFlux (w u v : ℝ → ℝ) (s : ℝ) := w s*(logRate u s-logRate v s)

theorem weight_rate {a b c f : ℝ → ℝ} {s : ℝ}
    (da : DifferentiableAt ℝ a s) (db : DifferentiableAt ℝ b s)
    (dc : DifferentiableAt ℝ c s) (df : DifferentiableAt ℝ f s)
    (ha : 0<a s) (hb : 0<b s) (hc : 0<c s) :
    HasDerivAt (orbitWeight a b c f) (orbitWeight a b c f s*
      (logRate a s+logRate b s+logRate c s-deriv f s)) s := by
  convert (((da.hasDerivAt.mul db.hasDerivAt).mul dc.hasDerivAt).mul df.hasDerivAt.neg.exp) using 1 <;> try rfl
  unfold orbitWeight logRate; dsimp; field_simp [ha.ne',hb.ne',hc.ne']; ring

private theorem flux_rate {w a b : ℝ → ℝ} {s P u v : ℝ}
    (da : DifferentiableAt ℝ (logRate a) s) (db : DifferentiableAt ℝ (logRate b) s)
    (dw : HasDerivAt w (w s*(-P)) s)
    (eqn : deriv (logRate a) s-deriv (logRate b) s=P*(logRate a s-logRate b s)+(u-v)) :
    HasDerivAt (axisFlux w a b) (w s*(u-v)) s := by
  convert dw.mul (da.hasDerivAt.sub db.hasDerivAt) using 1 <;> try rfl
  rw [eqn]; simp only [Pi.sub_apply]; ring

/-- Coefficient multiplying the relative gap x/y - 1 in the ratio flux equation. -/
def axisForce (x y z : ℝ) : ℝ := 4*y*(x+y)*(x^2+y^2-z^2)/(x*y*z)^2

/-- Exact flux derivatives, including at coincident axes. -/
theorem triaxial_flux_rates {a b c f : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : 0<a s) (pb : 0<b s) (pc : 0<c s)
    (sol : SolitonOnRay a b c f s) :
    HasDerivAt (axisFlux (orbitWeight a b c f) a b)
      (orbitWeight a b c f s*(4*(a s^2-b s^2)*(a s^2+b s^2-c s^2)/(a s*b s*c s)^2)) s ∧
    HasDerivAt (axisFlux (orbitWeight a b c f) a c)
      (orbitWeight a b c f s*(4*(a s^2-c s^2)*(a s^2+c s^2-b s^2)/(a s*c s*b s)^2)) s := by
  let v := orbitRates a b c s
  let dv := radialJet (orbitRates a b c) s
  let P := deriv f s-(v.x+v.y+v.z)
  have hi := sol.tensor .i .i; have hj := sol.tensor .j .j; have hk := sol.tensor .k .k
  rw [Frame.first_ricci,(Frame.hess_diag ..).2.1,ite_eq_left rfl] at hi
  rw [Frame.second_ricci,(Frame.hess_diag ..).2.2.1,ite_eq_left rfl] at hj
  rw [Frame.third_ricci,(Frame.hess_diag ..).2.2.2,ite_eq_left rfl] at hk
  change Frame.intrinsic v.p v.q v.t-dv.x-(v.x+v.y+v.z)*v.x+deriv f s*v.x=1/2 at hi
  change Frame.intrinsic v.q v.t v.p-dv.y-(v.x+v.y+v.z)*v.y+deriv f s*v.y=1/2 at hj
  change Frame.intrinsic v.t v.p v.q-dv.z-(v.x+v.y+v.z)*v.z+deriv f s*v.z=1/2 at hk
  have dw : HasDerivAt (orbitWeight a b c f) (orbitWeight a b c f s*(-P)) s := by
    convert weight_rate (sa.differentiable (by simp) s) (sb.differentiable (by simp) s)
      (sc.differentiable (by simp) s) (sf.differentiable (by simp) s) pa pb pc using 1
    unfold P v orbitRates; ring
  have rate {u : ℝ → ℝ} (reg : ContDiff ℝ ∞ u) (p : 0<u s) :
      DifferentiableAt ℝ (logRate u) s :=
    ((contDiff_infty_iff_deriv.mp reg).2.differentiable (by simp) s).div (reg.differentiable (by simp) s) p.ne'
  have one : dv.x-dv.y=P*(v.x-v.y)+(Frame.intrinsic v.p v.q v.t-Frame.intrinsic v.q v.t v.p) := by
    unfold P; linear_combination hj-hi
  have two : dv.x-dv.z=P*(v.x-v.z)+(Frame.intrinsic v.p v.q v.t-Frame.intrinsic v.t v.p v.q) := by
    unfold P; linear_combination hk-hi
  have eq₁ : Frame.intrinsic v.p v.q v.t-Frame.intrinsic v.q v.t v.p=_ := Frame.ricci_difference pa pb pc
  have eq₂ : Frame.intrinsic v.p v.q v.t-Frame.intrinsic v.t v.p v.q=
      4*(a s^2-c s^2)*(a s^2+c s^2-b s^2)/(a s*c s*b s)^2 := by
    unfold v orbitRates Frame.intrinsic; dsimp; field_simp [pa.ne',pb.ne',pc.ne']; ring
  exact ⟨eq₁ ▸ flux_rate (rate sa pa) (rate sb pb) dw one,
    eq₂ ▸ flux_rate (rate sa pa) (rate sc pc) dw two⟩

/-- The two ratio fluxes associated to a proposed longest SU(2) axis are
strictly increasing wherever it strictly dominates the other two. -/
theorem triaxial_flux_signs {a b c f : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : 0<a s) (pb : 0<b s) (pc : 0<c s)
    (sol : SolitonOnRay a b c f s) :
    (b s<a s → c s≤a s → 0<deriv (axisFlux (orbitWeight a b c f) a b) s) ∧
    (c s<a s → b s≤a s → 0<deriv (axisFlux (orbitWeight a b c f) a c) s) := by
  obtain ⟨one,two⟩ := triaxial_flux_rates sa sb sc sf pa pb pc sol
  have pw : 0<orbitWeight a b c f s := by unfold orbitWeight; positivity
  have cmp {x y z : ℝ} (py : 0<y) (pz : 0<z) (yx : y<x) (zx : z≤x) :
      0<4*(x^2-y^2)*(x^2+y^2-z^2)/(x*y*z)^2 := by
    have xy : 0<x^2-y^2 := by nlinarith only [mul_pos (sub_pos.mpr yx) (show 0<x+y by linarith)]
    have xz : 0≤x^2-z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr zx) (show 0≤x+z by linarith)]
    have xp := py.trans yx
    exact div_pos (mul_pos (by positivity) (by linarith [sq_pos_of_pos py])) (by positivity)
  exact ⟨fun ba ca => one.deriv ▸ mul_pos pw (cmp pb pc ba ca),
    fun ca ba => two.deriv ▸ mul_pos pw (cmp pc pb ca ba)⟩

theorem triaxial_flux_positive {a b c f : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : 0<a s) (pb : 0<b s) (pc : 0<c s) (ba : b s<a s) (ca : c s<a s)
    (sol : SolitonOnRay a b c f s) :
    0<deriv (axisFlux (orbitWeight a b c f) a b) s ∧
    0<deriv (axisFlux (orbitWeight a b c f) a c) s := by
  obtain ⟨one,two⟩ := triaxial_flux_signs sa sb sc sf pa pb pc sol
  exact ⟨one ba ca.le,two ca ba.le⟩

structure AxisEnd (a : ℝ → ℝ) (A : ℝ) : Prop where
  pos : 0<A
  length : Tendsto (fun s => a s/s) atTop (𝓝 A)
  rate : Tendsto (deriv a) atTop (𝓝 A)

theorem AxisEnd.rate_zero {a : ℝ → ℝ} {A : ℝ} (h : AxisEnd a A) :
    Tendsto (logRate a) atTop (𝓝 0) := h.rate.div_atTop (tendsto_id.num h.pos h.length)

theorem conical_exp_decay {f : ℝ → ℝ} (ef : Tendsto (fun s => f s/s^2) atTop (𝓝 (1/4))) (n : ℕ) :
    Tendsto (fun s : ℝ => s^n*Real.exp (-f s)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs; positivity
  · filter_upwards [ef.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/8<1/4)),eventually_gt_atTop (8:ℝ)]
    with s hf hs
    have pos : 0<s := by linarith
    have h' := (lt_div_iff₀ (sq_pos_of_pos pos)).mp hf
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg pos.le _)
    nlinarith only [h',mul_pos pos (sub_pos.mpr hs)]

theorem weight_zero {a b c f : ℝ → ℝ} {A B C : ℝ}
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun s => f s/s^2) atTop (𝓝 (1/4))) : Tendsto (orbitWeight a b c f) atTop (𝓝 0) := by
  have exp := conical_exp_decay ef 3
  have hh := ((ea.length.mul eb.length).mul ec.length).mul exp
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold orbitWeight; field_simp [hs.ne']

/-- A unique longest limiting axis on a diagonal principal ray stays
quantitatively longest all the way inward, up to any chosen regular point. -/
theorem longest_axis_bounds {a b c f : ℝ → ℝ} {s A B C : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ t, s≤t → 0<a t) (pb : ∀ t, s≤t → 0<b t) (pc : ∀ t, s≤t → 0<c t)
    (sol : ∀ t, s≤t → SolitonOnRay a b c f t)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4))) (ba : B<A) (ca : C<A) :
    A/B≤a s/b s ∧ A/C≤a s/c s := by
  let y := fun t => a t/b t-1
  let z := fun t => a t/c t-1
  let w := orbitWeight a b c f
  have gap {u : ℝ → ℝ} (su : ContDiff ℝ ∞ u) {t : ℝ} (ha : 0<a t) (hu : 0<u t) :
      HasDerivAt (fun j => a j/u j-1) (a t/u t*(logRate a t-logRate u t)) t := by
    convert (((sa.differentiable (by simp) t).hasDerivAt.div
      (su.differentiable (by simp) t).hasDerivAt hu.ne').sub_const 1) using 1
    unfold logRate; field_simp [ha.ne',hu.ne']
  have sign {u : ℝ → ℝ} (su : ContDiff ℝ ∞ u) {t : ℝ} (ht : s<t) (pu : 0<u t)
      (h : axisFlux w a u t<0) : deriv (fun t => a t/u t-1) t≤0 := by
    have pw : 0<w t := by unfold w orbitWeight; exact mul_pos (mul_pos (mul_pos (pa t ht.le) (pb t ht.le)) (pc t ht.le)) (Real.exp_pos _)
    rw [(gap su (pa t ht.le) pu).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos (pa t ht.le) pu).le (neg_of_mul_neg_right h pw.le).le
  have endGap {u : ℝ → ℝ} {U : ℝ} (eu : AxisEnd u U) :
      Tendsto (fun t => a t/u t-1) atTop (𝓝 (A/U-1)) := by
    apply ((ea.length.div eu.length eu.pos.ne').sub_const 1).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp; rw [div_div_div_cancel_right₀ ht.ne']
  have endJ {u : ℝ → ℝ} {U : ℝ} (eu : AxisEnd u U) : Tendsto (axisFlux w a u) atTop (𝓝 0) := by
    unfold axisFlux w; simpa only [sub_zero,mul_zero] using (weight_zero ea eb ec ef).mul (ea.rate_zero.sub eu.rate_zero)
  have hh := inward_two_gaps (s := s) (y := y) (z := z)
    (fun t ht => (gap sb (pa t ht) (pb t ht)).differentiableAt)
    (fun t ht => (gap sc (pa t ht) (pc t ht)).differentiableAt)
    (fun t ht => sign sb ht (pb t ht.le)) (fun t ht => sign sc ht (pc t ht.le)) (fun t ht y0 z0 =>
      triaxial_flux_positive sa sb sc sf (pa t ht.le) (pb t ht.le) (pc t ht.le)
        (by have := (lt_div_iff₀ (pb t ht.le)).mp (sub_pos.mp y0); linarith)
        (by have := (lt_div_iff₀ (pc t ht.le)).mp (sub_pos.mp z0); linarith) (sol t ht.le))
    (endJ eb) (endJ ec) (endGap eb) (endGap ec)
    (sub_pos.mpr ((one_lt_div eb.pos).mpr ba)) (sub_pos.mpr ((one_lt_div ec.pos).mpr ca))
  exact ⟨by simpa [y] using hh.1,by simpa [z] using hh.2⟩

end TwoRadius.Orbit
