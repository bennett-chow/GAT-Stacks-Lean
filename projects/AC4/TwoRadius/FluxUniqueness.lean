import TwoRadius.AxisComparison

open Filter Set Topology
noncomputable section
namespace TwoRadius.Orbit

private theorem nonnegative_at_left {g : ℝ → ℝ} {x : ℝ}
    (diff : ∀ t ≥ x, DifferentiableAt ℝ g t)
    (rate : ∀ t ≥ x, deriv g t ≤ 0) (lim : Tendsto g atTop (𝓝 0)) : 0 ≤ g x := by
  have dec : AntitoneOn g (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (diff t ht).continuousAt.continuousWithinAt
    · rw [interior_Ici]; exact fun t ht => (diff t ht.le).differentiableWithinAt
    · rw [interior_Ici]; exact fun t ht => rate t ht.le
  exact le_of_tendsto lim ((eventually_ge_atTop x).mono fun _ ht => dec (show x ∈ Ici x by simp) ht ht)

private theorem tail_majorant {g v : ℝ → ℝ} {x : ℝ}
    (dg : ∀ t ≥ x, DifferentiableAt ℝ g t) (dv : ∀ t ≥ x, DifferentiableAt ℝ v t)
    (slope : ∀ t ≥ x, |deriv g t| ≤ -deriv v t)
    (hg : Tendsto g atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0)) : |g x| ≤ v x := by
  have plus := nonnegative_at_left (g := v+g) (fun t ht => (dv t ht).add (dg t ht))
    (fun t ht => by rw [deriv_add (dv t ht) (dg t ht)]; linarith [(abs_le.mp (slope t ht)).2])
    (by simpa [Pi.add_def] using hv.add hg)
  have minus := nonnegative_at_left (g := v-g) (fun t ht => (dv t ht).sub (dg t ht))
    (fun t ht => by rw [deriv_sub (dv t ht) (dg t ht)]; linarith [(abs_le.mp (slope t ht)).1])
    (by simpa [Pi.sub_def] using hv.sub hg)
  exact abs_le.mpr ⟨by change 0 ≤ v x + g x at plus; linarith,
    by change 0 ≤ v x - g x at minus; linarith⟩

/-- Uniqueness at infinity for a weighted pair of scalar differential inequalities.
Only a tail is involved, and the coefficient in the flux equation can change sign. -/
theorem zero_of_decaying_flux {u J w : ℝ → ℝ} {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hu : Tendsto u atTop (𝓝 0)) (hJ : Tendsto J atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (tail : ∀ᶠ t in atTop, 0 < w t ∧ DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ J t ∧
      DifferentiableAt ℝ w t ∧ deriv w t ≤ -w t ∧
      |deriv J t| ≤ w t * (K / t^2) * |u t| ∧ |deriv u t| ≤ L * |J t| / w t) :
    ∀ᶠ t in atTop, u t = 0 := by
  have small : ∀ᶠ t in atTop, |u t| < 1 := by
    exact (show Tendsto (fun t => |u t|) atTop (𝓝 0) by simpa using hu.abs).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨T,H⟩ := eventually_atTop.mp ((tail.and small).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (L*K))))
  let values := (fun t => |u t|) '' Ici T
  let M := sSup values
  have mem {x : ℝ} (hx : T ≤ x) : |u x| ∈ values := mem_image_of_mem _ hx
  have bounded : BddAbove values := ⟨1, fun _ ⟨t,ht,h⟩ => h ▸ (H t ht).1.2.le⟩
  have bound {x : ℝ} (hx : T ≤ x) : |u x| ≤ M := le_csSup bounded (mem hx)
  have M0 := (abs_nonneg (u T)).trans (bound le_rfl)
  have T0 := (H T le_rfl).2.1
  have flux {x : ℝ} (hx : T ≤ x) : |J x| ≤ (K*M/x^2)*w x := by
    let d := K*M/x^2
    have hd : 0 ≤ d := by dsimp [d]; positivity
    apply tail_majorant (v := fun t => d*w t) (fun t ht => (H t (hx.trans ht)).1.1.2.2.1)
      (fun t ht => ((H t (hx.trans ht)).1.1.2.2.2.1).const_mul d) _ hJ
      (by simpa using hw.const_mul d)
    intro t ht
    obtain ⟨pw,_,_,dw,dec,j,_⟩ := (H t (hx.trans ht)).1.1
    rw [(dw.hasDerivAt.const_mul d).deriv]
    have xp := T0.trans_le hx
    have tp := xp.trans_le ht
    have frac : K/t^2 ≤ K/x^2 := div_le_div_of_nonneg_left hK (sq_pos_of_pos xp)
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+x by linarith)])
    have prod := mul_le_mul frac (bound (hx.trans ht)) (abs_nonneg _) (by positivity)
    calc |deriv J t| ≤ w t * ((K/t^2)*|u t|) := by simpa only [mul_assoc] using j
         _ ≤ w t * ((K/x^2)*M) := mul_le_mul_of_nonneg_left prod pw.le
         _ = d*w t := by dsimp [d]; ring
         _ ≤ -(d*deriv w t) := by nlinarith only [mul_le_mul_of_nonneg_left dec hd]
  let N := L*K*M
  have N0 : 0 ≤ N := by dsimp [N]; positivity
  have bound2 {x : ℝ} (hx : T ≤ x) : |u x| ≤ N/x := by
    have recip {t : ℝ} (ht : x ≤ t) : HasDerivAt (fun z : ℝ => N/z) (-(N/t^2)) t := by
      convert (hasDerivAt_const t N).div (hasDerivAt_id t) (T0.trans_le (hx.trans ht)).ne' using 1 <;> first | rfl | (simp; ring)
    apply tail_majorant (v := fun t => N/t) (fun t ht => (H t (hx.trans ht)).1.1.2.1)
      (fun _ ht => (recip ht).differentiableAt) _ hu (tendsto_id.const_div_atTop N)
    intro t ht
    obtain ⟨pw,_,_,_,_,_,du⟩ := (H t (hx.trans ht)).1.1
    rw [(recip ht).deriv,neg_neg]
    apply du.trans
    apply (div_le_iff₀ pw).mpr
    calc L * |J t| ≤ L * ((K*M/t^2)*w t) := mul_le_mul_of_nonneg_left (flux (hx.trans ht)) hL
         _ = N/t^2*w t := by dsimp [N]; ring
  have shrink : M ≤ N/T := by
    apply csSup_le ⟨_,mem le_rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (bound2 ht).trans (div_le_div_of_nonneg_left N0 T0 ht)
  have zero : M ≤ 0 := by
    have h := (le_div_iff₀ T0).mp shrink
    change M*T ≤ L*K*M at h
    by_contra! pos
    nlinarith only [mul_pos pos (sub_pos.mpr (H T le_rfl).2.2),h]
  exact (eventually_ge_atTop T).mono fun _ ht => abs_nonpos_iff.mp ((bound ht).trans zero)

/-- Zero data at one regular point propagate backwards for the paired
linear system, by a weighted energy estimate on the compact segment. -/
theorem zero_pair_at_left {u J p q : ℝ → ℝ} {x T : ℝ} (h : x ≤ T)
    (hp : ContinuousOn p (Icc x T)) (hq : ContinuousOn q (Icc x T))
    (rates : ∀ t ∈ Icc x T, HasDerivAt u (p t * J t) t ∧ HasDerivAt J (q t * u t) t)
    (uT : u T = 0) (jT : J T = 0) : u x = 0 ∧ J x = 0 := by
  obtain ⟨C,bnd⟩ := isCompact_Icc.bddAbove_image (hp.add hq).abs
  let E := fun t => Real.exp (C*t) * (u t^2 + J t^2)
  have dE (t : ℝ) (ht : t ∈ Icc x T) : HasDerivAt E
      (Real.exp (C*t)*(C*(u t^2 + J t^2) + 2*u t*J t*(p t+q t))) t := by
    obtain ⟨du,dJ⟩ := rates t ht
    convert (((hasDerivAt_id t).const_mul C).exp).mul ((du.pow 2).add (dJ.pow 2)) using 1 <;>
      first | rfl | (simp; ring)
  have inc : MonotoneOn E (Icc x T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (dE t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dE t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have mem := interior_subset ht
      rw [(dE t mem).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have bc : |p t+q t| ≤ C := bnd (mem_image_of_mem _ mem)
      have cross : |2*u t*J t| ≤ u t^2 + J t^2 := abs_le.mpr
        ⟨by nlinarith only [sq_nonneg (u t + J t)],by nlinarith only [sq_nonneg (u t - J t)]⟩
      have prod := mul_le_mul cross bc (abs_nonneg _) (by positivity)
      rw [← abs_mul] at prod
      linarith only [(abs_le.mp prod).1, mul_comm C (u t^2+J t^2)]
  have cmp := inc (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  change Real.exp (C*x)*(u x^2+J x^2) ≤ Real.exp (C*T)*(u T^2+J T^2) at cmp
  rw [uT,jT] at cmp
  have le : u x^2+J x^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (Real.exp_pos (C*x))
    simpa using cmp
  exact ⟨by nlinarith only [le,sq_nonneg (J x),sq_nonneg (u x)],
    by nlinarith only [le,sq_nonneg (u x),sq_nonneg (J x)]⟩

/-- A vanishing tail of the first component determines both values at
every earlier regular point if its coupling to the second is nonzero. -/
theorem zero_pair_of_zero_tail {u J p q : ℝ → ℝ} {s : ℝ}
    (reg : ∀ t ≥ s, ContinuousAt p t ∧ ContinuousAt q t)
    (rates : ∀ t ≥ s, HasDerivAt u (p t*J t) t ∧ HasDerivAt J (q t*u t) t)
    (nonzero : ∀ t ≥ s, p t ≠ 0) (tail : ∀ᶠ t in atTop, u t=0) : u s=0 ∧ J s=0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp tail
  let R := max T s+1
  have Ts : T<R := by dsimp [R]; linarith [le_max_left T s]
  have ss : s≤R := by dsimp [R]; linarith [le_max_right T s]
  have germ : u =ᶠ[𝓝 R] fun _ => 0 := (lt_mem_nhds Ts).mono fun _ ht => hT _ ht.le
  have d := germ.deriv_eq
  rw [(rates R ss).1.deriv,deriv_const] at d
  exact zero_pair_at_left ss (fun t ht => (reg t ht.1).1.continuousWithinAt)
    (fun t ht => (reg t ht.1).2.continuousWithinAt) (fun t ht => rates t ht.1) (hT R Ts.le)
    ((mul_eq_zero.mp d).resolve_left (nonzero R ss))

end TwoRadius.Orbit
