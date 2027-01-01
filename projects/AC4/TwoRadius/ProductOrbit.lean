import TwoRadius.TriaxialRay
import TwoRadius.BoltCalculus

/-! Exclusion of the product-link ODE on a ray with a smooth collapsing
circle and a differentiated conical end. The vertical period need not
agree with the SU(2) circle normalization. -/
open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

def productDrift (a b f : ℝ → ℝ) (s : ℝ) := deriv f s-2*logRate a s-logRate b s

/-- The two tangential and the normal soliton equations for unit S² and
a flat circle, with signed arclength radii a and b. -/
structure ProductEquations (a b f : ℝ → ℝ) : Prop where
  horizontal : ∀ s, 0<s → HasDerivAt (logRate a)
    (productDrift a b f s*logRate a s+1/(a s)^2-1/2) s
  vertical : ∀ s, 0<s → HasDerivAt (logRate b)
    (productDrift a b f s*logRate b s-1/2) s
  normal : ∀ s, 0<s → HasDerivAt (productDrift a b f)
    (1/2+2*(logRate a s)^2+(logRate b s)^2) s

private def productJ (a b f : ℝ → ℝ) (s : ℝ) :=
  Real.exp (-f s)*(b s)^2*((productDrift a b f s+2*logRate a s-logRate b s)*logRate a s+1/(a s)^2-1/2)

private theorem product_flux {a b f : ℝ → ℝ} {s : ℝ} (hs : 0<s)
    (o : ProductEquations a b f) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sf : ContDiff ℝ ∞ f)
    (pa : 0<a s) (pb : 0<b s) :
    HasDerivAt (productJ a b f)
      (2*Real.exp (-f s)*(b s)^2*(2*logRate b s-logRate a s)*(logRate a s)^2) s := by
  let P := productDrift a b f
  let α := logRate a
  let β := logRate b
  have da : HasDerivAt a (a s*α s) s := by
    convert (sa.differentiable (by simp) s).hasDerivAt using 1
    dsimp [α,logRate]; field_simp [pa.ne']
  have db : HasDerivAt b (b s*β s) s := by
    convert (sb.differentiable (by simp) s).hasDerivAt using 1
    dsimp [β,logRate]; field_simp [pb.ne']
  have df : HasDerivAt f (P s+2*α s+β s) s := by
    convert (sf.differentiable (by simp) s).hasDerivAt using 1
    dsimp [P,productDrift,α,β]; ring
  have dα := o.horizontal s hs
  have dβ := o.vertical s hs
  have dP := o.normal s hs
  have inv := (hasDerivAt_const s (1:ℝ)).div (da.pow 2) (sq_pos_of_pos pa).ne'
  have N := ((((dP.add (dα.const_mul 2)).sub dβ).mul dα).add inv).sub_const (1/2)
  have h := ((df.neg.exp.mul (db.pow 2)).mul N)
  convert h using 1 <;> try rfl
  dsimp [P,α,β,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply]
  field_simp [pa.ne']; ring

private theorem product_z_rate {a b f : ℝ → ℝ} {s : ℝ} (hs : 0<s)
    (o : ProductEquations a b f) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
    (pa : 0<a s) (pb : 0<b s) :
    HasDerivAt (fun t => a t^2*logRate a t/b t)
      (a s^2/b s*((productDrift a b f s+2*logRate a s-logRate b s)*logRate a s+1/a s^2-1/2)) s := by
  have da := (sa.differentiable (by simp) s).hasDerivAt
  have db := (sb.differentiable (by simp) s).hasDerivAt
  convert (((da.pow 2).mul (o.horizontal s hs)).div db pb.ne') using 1
  dsimp [logRate]; field_simp [pa.ne',pb.ne']; ring

private theorem product_order {a b f : ℝ → ℝ} {A B : ℝ}
    (o : ProductEquations a b f) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ t, 0<t → 0<a t) (pb : ∀ t, 0<t → 0<b t)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)))
    {s : ℝ} (hs : 0<s) : logRate a s<logRate b s := by
  let w := orbitWeight a a b f
  let J := axisFlux w b a
  have flux : Tendsto J atTop (𝓝 0) := by
    unfold J axisFlux w
    simpa only [sub_zero,mul_zero] using (weight_zero ea ea eb ef).mul (eb.rate_zero.sub ea.rate_zero)
  have neg (t : ℝ) (ht : 0<t) : deriv J t<0 := by
    have dw := weight_rate (sa.differentiable (by simp) t) (sa.differentiable (by simp) t)
      (sb.differentiable (by simp) t) (sf.differentiable (by simp) t) (pa t ht) (pa t ht) (pb t ht)
    have h := (dw.mul ((o.vertical t ht).sub (o.horizontal t ht))).deriv
    change deriv J t=_ at h
    rw [h]
    have pw : 0<w t := mul_pos (mul_pos (mul_pos (pa t ht) (pa t ht)) (pb t ht)) (Real.exp_pos _)
    have neg' : -(w t*(1/(a t)^2))<0 := by exact neg_lt_zero.mpr (mul_pos pw (one_div_pos.mpr (sq_pos_of_pos (pa t ht))))
    convert neg' using 1
    dsimp [w,productDrift,Pi.sub_apply]; ring
  have pos := positive_of_decreasing_to_zero (F := J) neg flux hs
  have pw : 0<w s := mul_pos (mul_pos (mul_pos (pa s hs) (pa s hs)) (pb s hs)) (Real.exp_pos _)
  exact sub_pos.mp (pos_of_mul_pos_right pos pw.le)

/-- There is no solution of the product-link radial equations with a
noncollapsed horizontal sphere, a smooth vanishing circle radius, and
positive conical slopes. No prescribed relative size of A and B or
integer normalization of the product circle is needed. -/
theorem no_product_bolt_end {a b f : ℝ → ℝ} {A B : ℝ}
    (o : ProductEquations a b f) (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) (sf : ContDiff ℝ ∞ f)
    (pa : ∀ t, 0<t → 0<a t) (pb : ∀ t, 0<t → 0<b t) (a0 : 0<a 0) (b0 : b 0=0)
    (ea : AxisEnd a A) (eb : AxisEnd b B) (ef : Tendsto (fun t => f t/t^2) atTop (𝓝 (1/4)))
    (dend : Tendsto (fun t => deriv f t/t) atTop (𝓝 (1/2))) : False := by
  let J := productJ a b f
  let Z := fun t => a t^2*logRate a t/b t
  have dx (t : ℝ) (ht : 0<t) := product_z_rate ht o sa sb (pa t ht) (pb t ht)
  have dJ (t : ℝ) (ht : 0<t) := product_flux ht o sa sb sf (pa t ht) (pb t ht)
  have hZ : Tendsto Z atTop (𝓝 (A*A/B)) := by
    apply ((ea.length.mul ea.rate).div eb.length eb.pos.ne').congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [Z,logRate]; field_simp [ht.ne',(pa t ht).ne']
  have alpha : Tendsto (fun t => t*logRate a t) atTop (𝓝 1) := by
    have h := ea.rate.div ea.length ea.pos.ne'
    rw [div_self ea.pos.ne'] at h
    exact h.congr fun t => by dsimp [logRate]; rw [div_div_eq_mul_div]; ring
  have weight : Tendsto (fun t => Real.exp (-f t)*(b t)^2) atTop (𝓝 0) := by
    apply ((weight_zero eb eb eb ef).div_atTop (tendsto_id.num eb.pos eb.length)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [orbitWeight]; field_simp [(pb t ht).ne']
  have inv := (tendsto_id.num ea.pos ea.length).const_div_atTop (1:ℝ)
  have K := inv.pow 2
  have Fa : Tendsto (fun t => deriv f t*logRate a t) atTop (𝓝 (1/2)) := by
    have h := dend.mul alpha; rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp [ht.ne']
  have q := ((Fa.sub ((eb.rate_zero.const_mul 2).mul ea.rate_zero)).add K).sub_const (1/2)
  have endJ : Tendsto J atTop (𝓝 0) := by
    have h := weight.mul q
    rw [zero_mul] at h
    exact h.congr fun t => by dsimp [J,productJ,productDrift]; ring
  have positiveForce (t : ℝ) (ht : 0<t) (hz : 0<Z t) : 0<deriv J t := by
    have hα : 0<logRate a t := pos_of_mul_pos_right
      (by simpa using (lt_div_iff₀ (pb t ht)).mp hz) (sq_nonneg (a t))
    have hβ := product_order o sa sb sf pa pb ea eb ef ht
    have hb := pb t ht
    rw [(dJ t ht).deriv]
    exact mul_pos (mul_pos (by positivity) (by linarith)) (sq_pos_of_pos hα)
  have sign (t : ℝ) (ht : 0<t) (h : J t<0) : deriv Z t≤0 := by
    have hb := pb t ht
    have coeff := neg_of_mul_neg_right h (mul_nonneg (Real.exp_pos _).le (sq_nonneg (b t)))
    rw [(dx t ht).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) hb.le) coeff.le
  have zpos (s : ℝ) (hs : 0<s) : 0<Z s := by
    have p : 0<A*A/B := div_pos (mul_pos ea.pos ea.pos) eb.pos
    have hh := inward_two_gaps (s := s) (y := Z) (z := Z) (J := J) (K := J)
      (fun t ht => (dx t (hs.trans_le ht)).differentiableAt) (fun t ht => (dx t (hs.trans_le ht)).differentiableAt)
      (fun t ht => sign t (hs.trans ht)) (fun t ht => sign t (hs.trans ht))
      (fun t ht hy _ => ⟨positiveForce t (hs.trans ht) hy,positiveForce t (hs.trans ht) hy⟩)
      endJ endJ hZ hZ p p
    exact p.trans_le hh.1
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have lim : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have αc := (logRate_diff sa a0.ne').continuousAt
    let L := fun t => Real.exp (-f t)*((b t)^2*(deriv f t*logRate a t+1/(a t)^2-1/2)
      -2*b t*deriv b t*logRate a t)
    have lc : ContinuousAt L 0 := by
      have cf := sf.continuous_deriv (by simp)
      have cb := sb.continuous_deriv (by simp)
      have ca := sa.continuous
      have cc := sb.continuous
      have cp := sf.continuous
      dsimp [L]
      fun_prop (disch := first | exact αc | positivity | exact a0.ne')
    have l0 : L 0=0 := by simp [L,b0]
    have limL : Tendsto L (𝓝[>] 0) (𝓝 (L 0)) := lc.tendsto.mono_left nhdsWithin_le_nhds
    rw [l0] at limL
    exact limL.congr' (near.mono fun t (ht : 0<t) => by
      dsimp [J,L,productJ,productDrift,logRate]; field_simp [(pb t ht).ne',(pa t ht).ne']; ring)
  have inc : StrictMonoOn J (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun t ht => (dJ t ht).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]; exact fun t ht => positiveForce t ht (zpos t ht)
  have left : 0≤J 1 := le_of_tendsto lim ((near.and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))).mono fun t ht => inc.monotoneOn ht.1 (show (1:ℝ)∈Ioi 0 by norm_num) ht.2.le)
  have right : J 2≤0 := ge_of_tendsto endJ ((eventually_ge_atTop (2:ℝ)).mono
    fun t ht => inc.monotoneOn (by norm_num : (0:ℝ)<2) (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ht) ht)
  exact (left.trans_lt (inc (show (1:ℝ)∈Ioi 0 by norm_num) (by norm_num : (0:ℝ)<2) (by norm_num))).not_ge right

end TwoRadius.Orbit
