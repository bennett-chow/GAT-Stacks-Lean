import TwoRadius.TriaxialRay

/-! The radial equation rules out an infinitely long inward ray on which
a nonzero difference of two logarithmic expansion rates has flux bounded
away from zero. -/
open Filter Set Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

theorem bounded_below_of_rate {u v : ℝ → ℝ}
    (rate : ∀ᶠ t in atTop, HasDerivAt u (v t) t ∧ 0≤v t) :
    ∃ C : ℝ, ∀ᶠ t in atTop, C≤u t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp rate
  have inc : MonotoneOn u (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hT t ht).1.continuousAt.continuousWithinAt
    · rw [interior_Ici]; exact fun t ht => (hT t ht.le).1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; exact fun t ht => (hT t ht.le).1.deriv ▸ (hT t ht.le).2
  exact ⟨u T,(eventually_ge_atTop T).mono fun t ht => inc (show T∈Ici T by simp) ht ht⟩

theorem growth_of_rate {u v : ℝ → ℝ} {k : ℝ} (hk : 0<k)
    (h : ∀ᶠ t in atTop, HasDerivAt u (v t) t ∧ k≤v t) : Tendsto u atTop atTop := by
  have lower : ∃ C : ℝ, ∀ᶠ t in atTop, C≤u t-k*t := by
    apply bounded_below_of_rate (v := fun t => v t-k)
    filter_upwards [h] with t ht
    exact ⟨by convert ht.1.sub ((hasDerivAt_id t).const_mul k) using 1 <;> simp [Pi.sub_def],sub_nonneg.mpr ht.2⟩
  obtain ⟨C,hC⟩ := lower
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [hC,eventually_ge_atTop ((R-C)/k)] with t ht hR
  have := (div_le_iff₀ hk).mp hR
  linarith only [ht,this,mul_comm t k]

def orbitDrift (a b c f : ℝ → ℝ) (s : ℝ) := deriv f s-logRate a s-logRate b s-logRate c s

/-- The normal component of the soliton equation controls the volume drift. -/
theorem orbitDrift_rate {a b c f : ℝ → ℝ} {s : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : 0<a s) (pb : 0<b s) (pc : 0<c s) (sol : SolitonOnRay a b c f s) :
    HasDerivAt (orbitDrift a b c f) (1/2 + ((logRate a s)^2+(logRate b s)^2+(logRate c s)^2)) s := by
  have eq := sol.tensor .r .r
  rw [Frame.radial_ricci,(Frame.hess_diag ..).1,ite_eq_left rfl] at eq
  have hh := (((((contDiff_infty_iff_deriv.mp sf).2.differentiable (by simp) s).hasDerivAt).sub
    (logRate_diff sa pa.ne').hasDerivAt).sub (logRate_diff sb pb.ne').hasDerivAt).sub
    (logRate_diff sc pc.ne').hasDerivAt
  convert hh using 1 <;> try rfl
  dsimp only [orbitRates,radialJet] at eq
  linarith only [eq]

/-- Along a positive principal end the Gaussian volume damping eventually dominates
the undamped volume, by the normal equation alone. -/
theorem orbitDrift_atTop {a b c f : ℝ → ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (endData : ∀ᶠ s in atTop, 0<a s ∧ 0<b s ∧ 0<c s ∧ SolitonOnRay a b c f s) :
    Tendsto (orbitDrift a b c f) atTop atTop := by
  apply growth_of_rate (k := 1/2) (by norm_num)
  filter_upwards [endData] with s h
  refine ⟨orbitDrift_rate sa sb sc sf h.1 h.2.1 h.2.2.1 h.2.2.2,?_⟩
  linarith only [sq_nonneg (logRate a s),sq_nonneg (logRate b s),sq_nonneg (logRate c s)]

/-- On an infinite ray, uniform convexity and U'' ≥ k exp(2U), k>0,
are incompatible. Both inequalities and differentiability are needed
only on a tail. -/
theorem no_infinite_exponential_ray {u v a : ℝ → ℝ} {k c : ℝ} (hk : 0<k) (hc : 0<c)
    (h : ∀ᶠ t in atTop, HasDerivAt u (v t) t ∧ HasDerivAt v (a t) t ∧
      c≤a t ∧ k*Real.exp (2*u t)≤a t) : False := by
  have vg := growth_of_rate hc (h.mono fun _ ht => ⟨ht.2.1,ht.2.2.1⟩)
  have ug := growth_of_rate zero_lt_one ((h.and (vg.eventually_ge_atTop 1)).mono
    fun _ ht => ⟨ht.1.1,ht.2⟩)
  let energy := fun t => (v t)^2-k*Real.exp (2*u t)
  have inc : ∃ C : ℝ, ∀ᶠ t in atTop, C≤energy t := by
    apply bounded_below_of_rate (v := fun t => 2*v t*(a t-k*Real.exp (2*u t)))
    filter_upwards [h,vg.eventually_ge_atTop 0] with t ht hv
    refine ⟨?_,mul_nonneg (by positivity) (sub_nonneg.mpr ht.2.2.2)⟩
    convert (ht.2.1.pow 2).sub (((ht.1.const_mul 2).exp).const_mul k) using 1
    simp; ring
  obtain ⟨C,hC⟩ := inc
  have eg := Real.tendsto_exp_atTop.comp ug
  have large := eg.eventually_ge_atTop (max 1 ((-2*C)/k))
  let d := Real.sqrt (k/2)
  have dp : 0<d := Real.sqrt_pos.mpr (by positivity)
  have ds : d^2=k/2 := Real.sq_sqrt (by positivity)
  have blow : Tendsto (fun t => -Real.exp (-u t)) atTop atTop := by
    apply growth_of_rate dp (v := fun t => Real.exp (-u t)*v t)
    filter_upwards [h,hC,vg.eventually_ge_atTop 0,large] with t ht bound hv he
    have h1 := (le_max_left 1 ((-2*C)/k)).trans he
    have h2 := (div_le_iff₀ hk).mp ((le_max_right 1 ((-2*C)/k)).trans he)
    change 1≤Real.exp (u t) at h1
    change _≤Real.exp (u t)*k at h2
    change C≤(v t)^2-k*Real.exp (2*u t) at bound
    rw [show 2*u t=u t+u t by ring,Real.exp_add] at bound
    have le : d*Real.exp (u t)≤v t := by
      apply le_of_sq_le_sq _ hv
      rw [mul_pow,ds]
      nlinarith only [bound,h2,mul_nonneg (mul_nonneg hk.le (Real.exp_pos (u t)).le) (sub_nonneg.mpr h1)]
    refine ⟨?_,?_⟩
    · convert ht.1.neg.exp.neg using 1
      simp [Pi.neg_apply]
    · rw [Real.exp_neg,inv_mul_eq_div]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr le
  exact (blow.eventually_ge_atTop 0).exists.elim (fun t ht => (neg_lt_zero.mpr (Real.exp_pos _)).not_ge ht)

/-- The normal Ricci equation and a strictly increasing ratio flux are
incompatible with a line of principal SU(2) orbits. The ratio compares
the first and third axes, with no condition on the middle axis. -/
theorem no_line_of_increasing_flux {a b c f : ℝ → ℝ} {A B C : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ s, 0<a s) (pb : ∀ s, 0<b s) (pc : ∀ s, 0<c s)
    (sol : ∀ s, SolitonOnRay a b c f s)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun s => f s/s^2) atTop (𝓝 (1/4)))
    (force : ∀ s, 0<deriv (axisFlux (orbitWeight a b c f) a c) s) : False := by
  let w := orbitWeight a b c f
  let J := axisFlux w a c
  let P := fun s => deriv f s-logRate a s-logRate b s-logRate c s
  let S := fun s => (logRate a s)^2+(logRate b s)^2+(logRate c s)^2
  have pw (s : ℝ) : 0<w s := mul_pos (mul_pos (mul_pos (pa s) (pb s)) (pc s)) (Real.exp_pos _)
  have dw (s : ℝ) : HasDerivAt w (w s*(-P s)) s := by
    convert weight_rate (sa.differentiable (by simp) s) (sb.differentiable (by simp) s)
      (sc.differentiable (by simp) s) (sf.differentiable (by simp) s) (pa s) (pb s) (pc s) using 1
    dsimp [P,w]; ring
  have dP (s : ℝ) : HasDerivAt P (1/2+S s) s := orbitDrift_rate sa sb sc sf (pa s) (pb s) (pc s) (sol s)
  have flux : Tendsto J atTop (𝓝 0) := by
    unfold J axisFlux w
    simpa only [sub_zero,mul_zero] using (weight_zero ea eb ec ef).mul (ea.rate_zero.sub ec.rate_zero)
  have inc : StrictMono J := strictMono_of_deriv_pos force
  have neg : J 0<0 := (inc (show (0:ℝ)<1 by norm_num)).trans_le
    (ge_of_tendsto flux ((eventually_ge_atTop (1:ℝ)).mono fun _ ht => inc.monotone ht))
  let u := fun v => -Real.log (w (-v))
  let V := fun v => -P (-v)
  let acc := fun v => 1/2+S (-v)
  apply no_infinite_exponential_ray (u := u) (v := V) (a := acc)
    (k := (J 0)^2/2) (c := 1/2) (div_pos (sq_pos_of_ne_zero neg.ne) (by norm_num)) (by norm_num)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have rev : HasDerivAt (fun v : ℝ => -v) (-1) t := (hasDerivAt_id t).neg
  have derivU := (((dw (-t)).log (pw _).ne').comp t rev).neg
  have derivV := ((dP (-t)).comp t rev).neg
  refine ⟨?_,?_,?_,?_⟩
  · convert derivU using 1 <;> first | rfl | (change -P (-t) = _; field_simp [(pw (-t)).ne'])
  · convert derivV using 1 <;> first | rfl | (change 1/2+S (-t) = _; ring)
  · dsimp [acc,S]; linarith only [sq_nonneg (logRate a (-t)),sq_nonneg (logRate b (-t)),sq_nonneg (logRate c (-t))]
  · have bnd := inc.monotone (show -t≤0 by linarith)
    have norm : (J 0)^2≤(J (-t))^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr bnd) (show 0≤ -(J 0+J (-t)) by linarith)]
    have e : Real.exp (2*u t)=1/(w (-t))^2 := by
      rw [show 2*u t= -(Real.log (w (-t))+Real.log (w (-t))) by dsimp [u]; ring,
        Real.exp_neg,Real.exp_add,Real.exp_log (pw _),one_div,pow_two]
    rw [e]
    change _≤1/2+S (-t)
    rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos (pw _))]
    change _≤(w (-t)*(logRate a (-t)-logRate c (-t)))^2 at norm
    have gap : (logRate a (-t)-logRate c (-t))^2≤1+2*S (-t) := by
      dsimp [S]; nlinarith only [sq_nonneg (logRate a (-t)+logRate c (-t)),sq_nonneg (logRate b (-t))]
    nlinarith only [norm,mul_le_mul_of_nonneg_left gap (sq_nonneg (w (-t)))]

/-- The two-gap comparison excludes a single strictly longest limiting
axis even if the inward principal interval has infinite length. -/
theorem no_unique_longest_on_line {a b c f : ℝ → ℝ} {A B C : ℝ}
    (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sc : ContDiff ℝ ∞ c) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ s, 0<a s) (pb : ∀ s, 0<b s) (pc : ∀ s, 0<c s)
    (sol : ∀ s, SolitonOnRay a b c f s)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ec : AxisEnd c C)
    (ef : Tendsto (fun s => f s/s^2) atTop (𝓝 (1/4))) : A≤max B C := by
  by_contra! uni
  obtain ⟨ba,ca⟩ := max_lt_iff.mp uni
  apply no_line_of_increasing_flux sa sb sc sf pa pb pc sol ea eb ec ef
  intro s
  have bounds := longest_axis_bounds (s := s) sa sb sc sf (fun t _ => pa t)
    (fun t _ => pb t) (fun t _ => pc t) (fun t _ => sol t) ea eb ec ef ba ca
  exact (triaxial_flux_positive sa sb sc sf (pa s) (pb s) (pc s)
    ((one_lt_div (pb s)).mp (((one_lt_div eb.pos).mpr ba).trans_le bounds.1))
    ((one_lt_div (pc s)).mp (((one_lt_div ec.pos).mpr ca).trans_le bounds.2)) (sol s)).2

end TwoRadius.Orbit
