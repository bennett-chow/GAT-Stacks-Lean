import TwoRadius.RoundCurvature
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter Topology
noncomputable section
namespace TwoRadius.Orbit

private def direction (scale gap : ℝ) := gap/Real.sqrt (scale^2+gap^2)

private theorem direction_bound (scale gap : ℝ) : |direction scale gap| ≤ 1 := by
  rw [direction,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases zero : Real.sqrt (scale^2+gap^2)=0
  · simp [zero]
  · rw [div_le_one (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm zero))]
    exact Real.abs_le_sqrt (by nlinarith only [sq_nonneg scale])

/-- Multiplying by a bounded function preserves a zero derivative at a
double zero, even if the bounded multiplier has no limit there. -/
private theorem bounded_times_double_zero {J m : ℝ → ℝ} {s : ℝ}
    (b : ∀ t, |m t|≤1) (z : J s=0) (d : HasDerivAt J 0 s) :
    HasDerivAt (fun t => m t*J t) 0 s := by
  rw [hasDerivAt_iff_tendsto] at d ⊢
  simp only [z,smul_zero,sub_zero,mul_zero,norm_mul] at d ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun t => ?_) d
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_left (norm_nonneg _) (b t)

private theorem direction_rate {S D : ℝ → ℝ} {s dS dD : ℝ}
    (hs : HasDerivAt S dS s) (hd : HasDerivAt D dD s) (nonzero : 0<S s^2+D s^2) :
    HasDerivAt (fun t => direction (S t) (D t))
      (S s*(S s*dD-D s*dS)/(Real.sqrt (S s^2+D s^2))^3) s := by
  let R := Real.sqrt (S s^2+D s^2)
  have pos : 0<R := Real.sqrt_pos.mpr nonzero
  have sq : R^2=S s^2+D s^2 := Real.sq_sqrt nonzero.le
  convert hd.div (((hs.pow 2).add (hd.pow 2)).sqrt nonzero.ne') pos.ne' using 1 <;> try rfl
  change _ = (dD*R-D s*((2*(S s)^(2-1)*dS+2*(D s)^(2-1)*dD)/(2*R)))/R^2
  change _ /R^3=_
  field_simp [pos.ne']; rw [sq]; ring

/-- Arbitrarily small boundary values can be sampled to the left of every
regular point. This allows an infinite inward end with just a subsequence. -/
def SmallLeft (I : Set ℝ) (J : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ ε : ℝ, 0<ε → ∃ s ∈ I, s≤t ∧ |J s|<ε

theorem smallLeft_of_right_limit {J : ℝ → ℝ} (h : Tendsto J (𝓝[>] 0) (𝓝 0)) :
    SmallLeft (Ioi 0) J := by
  intro t ht ε hp
  have sm := h.abs.eventually (gt_mem_nhds (show |(0:ℝ)|<ε by simpa using hp))
  have less : ∀ᶠ s in 𝓝[>] (0:ℝ), s<t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0<t from ht))
  obtain ⟨s,hs,st,se⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0<s from self_mem_nhdsWithin).and
    (less.and sm)).exists
  exact ⟨s,hs,st.le,se⟩

theorem smallLeft_of_subsequence {J φ : ℝ → ℝ} (far : Tendsto φ atTop atBot)
    (h : Tendsto (J ∘ φ) atTop (𝓝 0)) : SmallLeft univ J := by
  intro t _ ε hp
  obtain ⟨j,h₁,h₂⟩ := ((far.eventually_le_atBot t).and
    (h.abs.eventually (gt_mem_nhds (show |(0:ℝ)|<ε by simpa using hp)))).exists
  exact ⟨φ j,mem_univ _,h₁,h₂⟩

private theorem flux_zero_on {I : Set ℝ} {G J : ℝ → ℝ} (tail : ∀ᶠ t in atTop, t∈I)
    (leftEnd : SmallLeft I J) (rightEnd : Tendsto J atTop (𝓝 0))
    (inc : MonotoneOn G I) (bound : ∀ t∈I, |G t|≤|J t|) {t : ℝ} (ht : t∈I) : G t=0 := by
  have lim : Tendsto G atTop (𝓝 0) := squeeze_zero_norm' (tail.mono fun j hj => bound j hj)
    (by simpa using rightEnd.norm)
  apply le_antisymm
  · exact ge_of_tendsto lim ((tail.and (eventually_ge_atTop t)).mono fun _ h => inc ht h.1 h.2)
  · by_contra! neg
    obtain ⟨s,hs,st,small⟩ := leftEnd t ht (-G t) (neg_pos.mpr neg)
    have cmp := inc hs ht st
    have b := (abs_le.mp (bound s hs)).1
    linarith

/-- On a round principal interval the weighted scalar equation and the two
boundary fluxes give nonnegative scalar curvature. -/
theorem round_scalar_nonnegative {I : Set ℝ} (op : IsOpen I) (convex : Convex ℝ I)
    (tail : ∀ᶠ t in atTop, t∈I) {k l F z w : ℝ → ℝ}
    (rates : ∀ t∈I, RoundCurvatureRates k l F z w t) (pw : ∀ t∈I, 0<w t)
    (leftEnd : SmallLeft I (scalarFlux k F w)) (rightEnd : Tendsto (scalarFlux k F w) atTop (𝓝 0)) :
    ∀ t∈I, 0≤k t+l t := by
  let y := fun t => -(k t+l t)
  let J := scalarFlux k F w
  let G := fun t => Real.smoothTransition (y t)*(-J t)
  have rate {t : ℝ} (ht : t∈I) : HasDerivAt G
      (deriv Real.smoothTransition (y t)*(w t*(F t*k t)^2) +
        Real.smoothTransition (y t)*(-w t*((k t+l t)-3*k t^2-(k t+2*l t)^2))) t := by
    have r := rates t ht
    have dy := (r.radial.add r.angular).neg
    have chi := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (y t)
    convert (chi.hasDerivAt.comp t dy).mul r.scalar_flux_rate.neg using 1 <;> try rfl
    dsimp [J,y,scalarFlux]; ring
  have terms {t : ℝ} (ht : t∈I) : 0 ≤ deriv Real.smoothTransition (y t)*(w t*(F t*k t)^2) :=
    mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (mul_nonneg (pw t ht).le (sq_nonneg _))
  have strict {t : ℝ} (ht : t∈I) (sign : 0<y t) :
      0 < Real.smoothTransition (y t)*(-w t*((k t+l t)-3*k t^2-(k t+2*l t)^2)) := by
    apply mul_pos (Real.smoothTransition.pos_of_pos sign)
    apply mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pw t ht))
    change 0 < -(k t+l t) at sign
    nlinarith only [sign,sq_nonneg (k t),sq_nonneg (k t+2*l t)]
  have inc : MonotoneOn G I := by
    apply monotoneOn_of_deriv_nonneg convex (fun _ h => (rate h).continuousAt.continuousWithinAt)
    · rw [op.interior_eq]; exact fun _ h => (rate h).differentiableAt.differentiableWithinAt
    · rw [op.interior_eq]; intro t ht; rw [(rate ht).deriv]
      by_cases h : 0<y t
      · exact add_nonneg (terms ht) (strict ht h).le
      · simpa only [Real.smoothTransition.zero_of_nonpos (le_of_not_gt h),zero_mul,add_zero] using terms ht
  have zero {t : ℝ} (h : t∈I) : G t=0 := flux_zero_on tail leftEnd rightEnd inc (fun j _ => by
    change |Real.smoothTransition (y j)*(-J j)| ≤ |J j|
    rw [abs_mul,abs_neg,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)) h
  intro t ht; by_contra! neg
  have germ : G =ᶠ[𝓝 t] fun _ => 0 := Filter.eventuallyEq_of_mem (op.mem_nhds ht) (fun _ h => zero h)
  have d := germ.deriv_eq
  rw [(rate ht).deriv,deriv_const] at d
  exact (add_pos_of_nonneg_of_pos (terms ht) (strict ht (neg_pos.mpr neg))).ne' d

/-- The curvature Wronskian forces the radial and angular sectional
curvatures to agree wherever the shape is nonzero. -/
theorem round_pinching {I : Set ℝ} (op : IsOpen I) (convex : Convex ℝ I)
    (tail : ∀ᶠ t in atTop, t∈I) {k l F z w : ℝ → ℝ}
    (rates : ∀ t∈I, RoundCurvatureRates k l F z w t) (pw : ∀ t∈I, 0<w t)
    (scal : ∀ t∈I, 0≤k t+l t)
    (leftEnd : SmallLeft I (pinchingFlux k l F z w))
    (rightEnd : Tendsto (pinchingFlux k l F z w) atTop (𝓝 0)) :
    ∀ t∈I, z t≠0 → k t=l t := by
  let S := fun t => k t+l t
  let D := fun t => k t-l t
  let J := pinchingFlux k l F z w
  let m := fun t => direction (S t) (D t)
  let G := fun t => m t*J t
  have bounded (t : ℝ) : |m t| ≤ 1 := direction_bound _ _
  have dG {t : ℝ} (ht : t ∈ I) (h : 0<S t^2+D t^2) :
      HasDerivAt G (S t*(2*F t*k t*l t-4*z t*D t*S t)^2*w t/(Real.sqrt (S t^2+D t^2))^3 +
        w t*(D t)^2*((2*k t)^2+8*(z t)^2*S t)/Real.sqrt (S t^2+D t^2)) t := by
    have r := rates t ht
    have m' := direction_rate (r.radial.add r.angular) (r.radial.sub r.angular) h
    convert m'.mul r.pinching_flux_rate using 1
    dsimp [direction,pinchingFlux,S,D]
    ring
  have diff {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ G t ∧ 0≤deriv G t := by
    by_cases pos : 0<S t^2+D t^2
    · have s0 : 0≤S t := scal t ht
      have w0 := pw t ht
      exact ⟨(dG ht pos).differentiableAt,(dG ht pos).deriv ▸ by positivity⟩
    · have d : D t=0 := by nlinarith only [not_lt.mp pos,sq_nonneg (S t),sq_nonneg (D t)]
      have s0 : S t=0 := by nlinarith only [not_lt.mp pos,sq_nonneg (S t),sq_nonneg (D t)]
      have k0 : k t=0 := by dsimp [D] at d; dsimp [S] at s0; linarith
      have l0 : l t=0 := by dsimp [D] at d; linarith
      have j0 : J t=0 := by simp [J,pinchingFlux,k0,l0]
      have dj := (rates t ht).pinching_flux_rate
      simp only [k0,l0,sub_self,mul_zero,zero_mul] at dj
      have v := bounded_times_double_zero bounded j0 dj
      exact ⟨v.differentiableAt,v.deriv.ge⟩
  have inc : MonotoneOn G I := by
    apply monotoneOn_of_deriv_nonneg convex
    · exact fun _ ht => (diff ht).1.continuousAt.continuousWithinAt
    · rw [op.interior_eq]; exact fun _ ht => (diff ht).1.differentiableWithinAt
    · rw [op.interior_eq]; exact fun _ ht => (diff ht).2
  have zero {t : ℝ} (ht : t∈I) : G t=0 := flux_zero_on tail leftEnd rightEnd inc
    (fun j _ => by change |m j*J j|≤|J j|; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (bounded j)) ht
  intro t ht shape
  by_contra ne
  have d : D t≠0 := sub_ne_zero.mpr ne
  have s0 : 0≤S t := scal t ht
  have pos : 0<S t^2+D t^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero d)
  have pot : 0<(2*k t)^2+8*(z t)^2*S t := by
    rcases s0.eq_or_lt with h|h
    · have k0 : k t≠0 := by intro h0; apply d; dsimp [S] at h; dsimp [D]; linarith
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero (by norm_num) k0)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero shape)) h)
  have w0 := pw t ht
  have p := dG ht pos
  have germ : G =ᶠ[𝓝 t] fun _ => 0 := Filter.eventuallyEq_of_mem (op.mem_nhds ht) (fun _ h => zero h)
  have d0 := germ.deriv_eq
  rw [p.deriv,deriv_const] at d0
  have strict := div_pos (mul_pos (mul_pos w0 (sq_pos_of_ne_zero d)) pot) (Real.sqrt_pos.mpr pos)
  have weak : 0 ≤ S t*(2*F t*k t*l t-4*z t*D t*S t)^2*w t/(Real.sqrt (S t^2+D t^2))^3 := by positivity
  linarith only [strict,weak,d0]

end TwoRadius.Orbit
