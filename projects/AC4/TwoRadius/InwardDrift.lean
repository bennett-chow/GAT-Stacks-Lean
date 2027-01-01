import TwoRadius.InfiniteOrbitEndpoint

open Set Filter Topology
noncomputable section
namespace TwoRadius.Orbit

/-- A positive increasing function tending to infinity cannot satisfy
Y'' ≥ Y³/1024 on an entire terminal half-line. -/
private theorem no_cubic_growth {Y v acc : ℝ → ℝ}
    (large : Tendsto Y atTop atTop)
    (data : ∀ᶠ t in atTop, HasDerivAt Y (v t) t ∧ HasDerivAt v (acc t) t ∧
      0<v t ∧ Y t^3/1024 ≤ acc t) : False := by
  let energy := fun t => v t^2-Y t^4/2048
  obtain ⟨C,low⟩ := bounded_below_of_rate (u := energy) (v := fun t => 2*v t*(acc t-Y t^3/1024)) (by
    filter_upwards [data] with t h
    refine ⟨?_,mul_nonneg (by linarith [h.2.2.1]) (sub_nonneg.mpr h.2.2.2)⟩
    convert (h.2.1.pow 2).sub ((h.1.pow 4).div_const 2048) using 1; simp; ring)
  have grow := (tendsto_pow_atTop (by decide : (4:ℕ)≠0)).comp large
  have blow : Tendsto (fun t => -(1/Y t)) atTop atTop := by
    apply growth_of_rate (k := 1/64) (by norm_num) (v := fun t => v t/Y t^2)
    filter_upwards [data,low,grow.eventually_ge_atTop (-4096*C),large.eventually_gt_atTop 0] with t h e far pos
    have y : 0<Y t := pos
    change -4096*C ≤ Y t^4 at far
    change C ≤ v t^2-Y t^4/2048 at e
    have cmp : Y t^2/64 ≤ v t := le_of_sq_le_sq (by nlinarith only [e,far]) h.2.2.1.le
    refine ⟨?_,(le_div_iff₀ (sq_pos_of_pos y)).mpr (by linarith only [cmp])⟩
    convert (((hasDerivAt_const t (1:ℝ)).div h.1 y.ne').neg) using 1; simp; ring
  obtain ⟨t,h,ht⟩ := ((blow.eventually_ge_atTop 0).and (large.eventually_gt_atTop 0)).exists
  exact (neg_lt_zero.mpr (one_div_pos.mpr ht)).not_ge h

/-- Along an infinite end, write U for minus the logarithm of the orbit
weight and P=U'. If P'≥3z², there are arbitrarily distant points at which
P and z are both at most exp(U/32) in absolute value. Moreover an orbit radius
with logarithmic derivative z cannot shrink too fast compared to this weight. -/
theorem inward_drift_sequence {U P acc z L : ℝ → ℝ}
    (du : ∀ t, HasDerivAt U (P t) t) (dp : ∀ t, HasDerivAt P (acc t) t)
    (dL : ∀ t, HasDerivAt L (z t) t) (convexity : ∀ t, 1/2+3*z t^2 ≤ acc t) :
    ∃ (φ : ℝ → ℝ) (C : ℝ), Tendsto φ atTop atTop ∧ 0<C ∧
      Tendsto (fun t => Real.exp (U (φ t)/32)) atTop atTop ∧
      ∀ᶠ t in atTop, let Y := Real.exp (U (φ t)/32)
        |P (φ t)|≤Y ∧ |z (φ t)|≤Y ∧ Real.exp (-L (φ t)) ≤ C*Y^5 := by
  have acc0 (t : ℝ) : 0 ≤ acc t := by nlinarith only [convexity t,sq_nonneg (z t)]
  have pInf : Tendsto P atTop atTop := growth_of_rate (k := 1/2) (by norm_num)
    (Eventually.of_forall fun t => ⟨dp t,by nlinarith only [convexity t,sq_nonneg (z t)]⟩)
  have uInf : Tendsto U atTop atTop := growth_of_rate zero_lt_one
    ((pInf.eventually_ge_atTop 1).mono fun t ht => ⟨du t,ht⟩)
  let Y := fun t => Real.exp (U t/32)
  let v := fun t => Y t*P t/32
  let yAcc := fun t => Y t*(P t^2/1024+acc t/32)
  have py (t : ℝ) : 0<Y t := Real.exp_pos _
  have dy (t : ℝ) : HasDerivAt Y (v t) t := by
    convert ((du t).div_const 32).exp using 1; dsimp [v,Y]; ring
  have dV (t : ℝ) : HasDerivAt v (yAcc t) t := by
    convert ((dy t).mul (dp t)).div_const 32 using 1; dsimp [yAcc,v]; ring
  have yInf : Tendsto Y atTop atTop := Real.tendsto_exp_atTop.comp
    (uInf.atTop_div_const (by norm_num : (0:ℝ)<32))
  have good : ∃ᶠ t in atTop, P t^2+acc t ≤ Y t^2 := by
    by_contra h
    apply no_cubic_growth yInf (v := v) (acc := yAcc)
    filter_upwards [not_frequently.mp h,pInf.eventually_gt_atTop 0] with t bad pt
    refine ⟨dy t,dV t,div_pos (mul_pos (py t) pt) (by norm_num),?_⟩
    dsimp [yAcc]
    nlinarith only [mul_nonneg (py t).le (sub_nonneg.mpr (le_of_not_ge bad)),
      mul_nonneg (py t).le (acc0 t)]
  choose φ ge hφ using frequently_atTop.mp good
  have far : Tendsto φ atTop atTop := tendsto_atTop_mono ge tendsto_id
  have logLower : ∃ c : ℝ, ∀ᶠ t in atTop, c ≤ L t+U t/8+Real.log (P t) := by
    apply bounded_below_of_rate (v := fun t => z t+P t/8+acc t/P t)
    filter_upwards [pInf.eventually_gt_atTop 0] with t ht
    refine ⟨((dL t).add ((du t).div_const 8)).add ((dp t).log ht.ne'),?_⟩
    apply (nonneg_of_mul_nonneg_left _ ht)
    field_simp [ht.ne']
    nlinarith only [convexity t,sq_nonneg (P t+4*z t),sq_nonneg (z t)]
  obtain ⟨c,hc⟩ := logLower
  refine ⟨φ,Real.exp (-c),far,Real.exp_pos _,yInf.comp far,?_⟩
  filter_upwards [far.eventually hc,far.eventually (pInf.eventually_gt_atTop 0)] with t lower pp
  have bp : |P (φ t)|≤Y (φ t) := by
    rw [abs_of_pos pp]
    exact le_of_sq_le_sq (by linarith only [hφ t,acc0 (φ t)]) (py _).le
  have bz : |z (φ t)|≤Y (φ t) := by
    apply le_of_sq_le_sq _ (py _).le
    rw [sq_abs]; nlinarith only [hφ t,convexity (φ t),sq_nonneg (P (φ t)),sq_nonneg (z (φ t))]
  refine ⟨bp,bz,?_⟩
  have h := Real.exp_le_exp.mpr (show -L (φ t) ≤ -c+4*(U (φ t)/32)+Real.log (P (φ t)) by linarith only [lower])
  rw [Real.exp_add,Real.exp_add,Real.exp_log pp,show (4:ℝ)=↑(4:ℕ) by norm_num,Real.exp_nat_mul] at h
  have pB := (le_abs_self (P (φ t))).trans bp
  calc Real.exp (-L (φ t)) ≤ Real.exp (-c)*Y (φ t)^4*P (φ t) := h
       _ ≤ Real.exp (-c)*Y (φ t)^4*Y (φ t) := mul_le_mul_of_nonneg_left pB (by positivity)
       _ = _ := by dsimp [Y]; ring

end TwoRadius.Orbit
