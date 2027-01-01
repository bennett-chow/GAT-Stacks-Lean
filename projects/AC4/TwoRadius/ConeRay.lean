import TwoRadius.NormalSlice

/-! Extraction of orbit end data from first-order convergence of the metric
coefficients on rescaled annuli in the canonical cone coordinate. -/
open Filter Set Topology
open scoped ContDiff
noncomputable section
namespace TwoRadius.Orbit

private theorem ratio_eventually_above {u v du dv : ℝ → ℝ} {d c : ℝ}
    (hu : ∀ᶠ s in atTop, HasDerivAt u (du s) s)
    (hv : ∀ᶠ s in atTop, HasDerivAt v (dv s) s)
    (top : Tendsto v atTop atTop) (bound : ∀ᶠ s in atTop, c*dv s ≤ du s)
    (hd : d<c) : ∀ᶠ s in atTop, d<u s/v s := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((hu.and hv).and bound)
  let D := fun s => u s-c*v s
  have rate {s : ℝ} (hs : R≤s) : HasDerivAt D (du s-c*dv s) s :=
    (hR s hs).1.1.sub ((hR s hs).1.2.const_mul c)
  have inc : MonotoneOn D (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (fun _ hs => (rate hs).continuousAt.continuousWithinAt)
    · rw [interior_Ici]; exact fun _ hs => (rate hs.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; exact fun _ hs => (rate hs.le).deriv ▸ sub_nonneg.mpr (hR _ hs.le).2
  have hh := (top.const_div_atTop (D R)).eventually (lt_mem_nhds (sub_neg.mpr hd))
  filter_upwards [eventually_ge_atTop R,top.eventually_gt_atTop 0,hh] with s hs hp h
  have hi := inc (show R∈Ici R by simp) hs hs
  change u R-c*v R≤u s-c*v s at hi
  change d-c<D R/v s at h
  have hh' := (lt_div_iff₀ hp).mp h
  apply (lt_div_iff₀ hp).mpr
  dsimp [D] at hh'; linarith only [hh',hi]

/-- The infinity form of the derivative-ratio argument only needs the
denominator to diverge. All differentiability hypotheses are on a tail. -/
theorem limit_from_radial_derivatives {u v du dv : ℝ → ℝ} {L : ℝ}
    (hu : ∀ᶠ s in atTop, HasDerivAt u (du s) s)
    (hv : ∀ᶠ s in atTop, HasDerivAt v (dv s) s)
    (hp : ∀ᶠ s in atTop, 0<dv s) (top : Tendsto v atTop atTop)
    (h : Tendsto (fun s => du s/dv s) atTop (𝓝 L)) :
    Tendsto (fun s => u s/v s) atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd; obtain ⟨c,hdc,hc⟩ := exists_between hd
    apply ratio_eventually_above hu hv top _ hdc
    filter_upwards [hp,h.eventually (lt_mem_nhds hc)] with s pos hs
    exact ((lt_div_iff₀ pos).mp hs).le
  · intro d hd; obtain ⟨c,hc,hcd⟩ := exists_between hd
    have hh := ratio_eventually_above (u := fun x => -u x) (du := fun x => -du x)
      (d := -d) (c := -c) (hu.mono fun _ hh => hh.neg) hv top (by
        filter_upwards [hp,h.eventually (gt_mem_nhds hc)] with s pos hs
        have hh := (div_lt_iff₀ pos).mp hs; linarith) (neg_lt_neg hcd)
    simpa only [neg_div,neg_lt_neg_iff] using hh

/-- The squared orbit coefficient in the r-coordinate, and its first radial
derivative, evaluated on a fixed bracket-normalized orbit vector. -/
structure AnnularCoefficient (H : ℝ → ℝ) (A : ℝ) : Prop where
  positive : 0<A
  regular : ∀ᶠ r in atTop, DifferentiableAt ℝ H r
  value : Tendsto (fun r => H r/r^2) atTop (𝓝 (A^2))
  first : Tendsto (fun r => deriv H r/r) atTop (𝓝 (2*A^2))

/-- Evaluation and one radial derivative at radius one of the rescaled
orbit metric on a cone annulus. -/
def rescaledCoefficient (H : ℝ → ℝ) (scale u : ℝ) := H (scale*u)/scale^2

theorem AnnularCoefficient.of_rescaling {H : ℝ → ℝ} {A : ℝ} (hA : 0<A)
    (reg : ∀ᶠ t in atTop, DifferentiableAt ℝ H t)
    (val : Tendsto (fun t => rescaledCoefficient H t 1) atTop (𝓝 (A^2)))
    (grad : Tendsto (fun t => deriv (rescaledCoefficient H t) 1) atTop (𝓝 (2*A^2))) :
    AnnularCoefficient H A := by
  refine ⟨hA,reg,by simpa only [rescaledCoefficient,mul_one] using val,grad.congr' ?_⟩
  filter_upwards [reg,eventually_gt_atTop (0:ℝ)] with t ht hp
  have d : HasDerivAt (fun u : ℝ => t*u) t 1 := by simpa using (hasDerivAt_id (1:ℝ)).const_mul t
  have hd : HasDerivAt H (deriv H t) (t*1) := by simpa using ht.hasDerivAt
  have derivative : HasDerivAt (rescaledCoefficient H t) (deriv H t*t/t^2) 1 :=
    ((hd.comp (h := fun u : ℝ => t*u) 1 d).div_const (t^2))
  rw [derivative.deriv]; field_simp [hp.ne']

/-- r is the canonical cone coordinate along the outward unit-speed ray.
The last field is exactly grad f=(r/2)∂r expressed in arclength. -/
structure CanonicalRay (r f : ℝ → ℝ) : Prop where
  diverges : Tendsto r atTop atTop
  regular : ∀ᶠ s in atTop, DifferentiableAt ℝ r s
  unit : Tendsto (deriv r) atTop (𝓝 1)
  gradient : ∀ᶠ s in atTop, 2*deriv f s*deriv r s=r s

namespace CanonicalRay

/-- In the cone chart g_rr tends to one. Unit speed of the outward
normal geodesic then gives dr/ds→1 with the positive square root. -/
theorem of_radial_metric {r f G : ℝ → ℝ} (diverges : Tendsto r atTop atTop)
    (reg : ∀ᶠ s in atTop, DifferentiableAt ℝ r s)
    (outward : ∀ᶠ s in atTop, 0<deriv r s) (radial : Tendsto G atTop (𝓝 1))
    (unit : ∀ᶠ s in atTop, G (r s)*(deriv r s)^2=1)
    (potential : ∀ᶠ s in atTop, 2*deriv f s*deriv r s=r s) : CanonicalRay r f := by
  refine ⟨diverges,reg,?_,potential⟩
  have gpos := (radial.comp diverges).eventually (lt_mem_nhds zero_lt_one)
  have sq : Tendsto (fun s => (deriv r s)^2) atTop (𝓝 1) := by
    have inv := (radial.comp diverges).inv₀ one_ne_zero
    rw [inv_one] at inv
    apply inv.congr'
    filter_upwards [unit,gpos] with s eq hp
    change (G (r s))⁻¹=(deriv r s)^2
    have hpos : 0<G (r s) := hp
    rw [inv_eq_one_div,div_eq_iff hpos.ne']
    linarith only [eq, mul_comm (G (r s)) (deriv r s ^ 2)]
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp sq
  rw [Real.sqrt_one] at hh
  exact hh.congr' (outward.mono fun s hs => Real.sqrt_sq hs.le)

variable {r f : ℝ → ℝ} (h : CanonicalRay r f)
include h

theorem radius_ratio : Tendsto (fun s => r s/s) atTop (𝓝 1) := by
  apply limit_from_radial_derivatives (du := deriv r) (dv := fun _ => 1)
    (h.regular.mono fun _ a => a.hasDerivAt) (Eventually.of_forall hasDerivAt_id)
    (Eventually.of_forall fun _ => zero_lt_one) tendsto_id
  simpa only [div_one] using h.unit

theorem potential_limits (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun s => deriv f s/s) atTop (𝓝 (1/2)) ∧
    Tendsto (fun s => (f s-2)/s^2) atTop (𝓝 (1/4)) := by
  have rate : Tendsto (fun s => deriv f s/s) atTop (𝓝 (1/2)) := by
    have hh := h.radius_ratio.div (h.unit.const_mul 2) (by norm_num)
    norm_num at hh
    apply hh.congr'
    filter_upwards [h.gradient,h.unit.eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with s eq hp hs
    change r s/s/(2*deriv r s)=deriv f s/s
    rw [← eq]; field_simp [hp.ne',hs.ne']
  refine ⟨rate,?_⟩
  apply limit_from_radial_derivatives (du := deriv f) (dv := fun s : ℝ => 2*s)
    (Eventually.of_forall fun s => ((hf.differentiable (by simp) s).hasDerivAt.sub_const 2))
    (Eventually.of_forall fun s => by simpa using hasDerivAt_pow 2 s)
    ((eventually_gt_atTop (0:ℝ)).mono fun s hs => mul_pos (by norm_num) hs)
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  have hh := rate.div_const 2
  norm_num at hh
  exact hh.congr (fun s => by ring)

theorem length_limits {a H : ℝ → ℝ} {A : ℝ} (ann : AnnularCoefficient H A)
    (ha : ContDiff ℝ ∞ a) (pos : ∀ s, 0<s → 0<a s)
    (agrees : (fun s => a s^2) =ᶠ[atTop] fun s => H (r s)) :
    Tendsto (fun s => a s/s) atTop (𝓝 A) ∧ Tendsto (deriv a) atTop (𝓝 A) := by
  have val := (ann.value.comp h.diverges).mul (h.radius_ratio.pow 2)
  rw [one_pow,mul_one] at val
  have sq : Tendsto (fun s => (a s/s)^2) atTop (𝓝 (A^2)) := by
    apply val.congr'
    filter_upwards [agrees,h.diverges.eventually_gt_atTop 0] with s eq hp
    change H (r s)/r s^2*(r s/s)^2=(a s/s)^2
    rw [← eq]; field_simp [hp.ne']
  have lin := Real.continuous_sqrt.continuousAt.tendsto.comp sq
  rw [Real.sqrt_sq ann.positive.le] at lin
  have length : Tendsto (fun s => a s/s) atTop (𝓝 A) := by
    apply lin.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    exact Real.sqrt_sq (div_pos (pos s hs) hs).le
  refine ⟨length,?_⟩
  have hh := (((ann.first.comp h.diverges).mul h.unit).mul h.radius_ratio).div
    (length.const_mul 2) (mul_pos (by norm_num) ann.positive).ne'
  convert hh.congr' ?_ using 1
  · field_simp [ann.positive.ne']
  · obtain ⟨T,hT⟩ := eventually_atTop.1 agrees
    filter_upwards [eventually_gt_atTop T, h.regular, h.diverges.eventually ann.regular,
      h.diverges.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with s ht dr dH hr hs
    have eq : (fun t => a t^2) =ᶠ[𝓝 s] fun t => H (r t) := (lt_mem_nhds ht).mono fun _ h => hT _ h.le
    have hd := eq.deriv_eq
    have left : HasDerivAt (fun s => a s^2) (2*a s*deriv a s) s := by
      convert ((ha.differentiable (by simp) s).hasDerivAt.pow 2) using 1; simp
    have right : HasDerivAt (fun t => H (r t)) (deriv H (r s)*deriv r s) s := dH.hasDerivAt.comp s dr.hasDerivAt
    rw [left.deriv,right.deriv] at hd
    change _ / r s*deriv r s*(r s/s)/(2*(a s/s))=deriv a s
    field_simp [hr.ne',hs.ne',(pos s hs).ne']
    linarith only [hd]

end CanonicalRay
end TwoRadius.Orbit
