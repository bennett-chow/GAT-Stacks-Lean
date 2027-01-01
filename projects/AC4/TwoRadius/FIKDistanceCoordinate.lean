import TwoRadius.FIKProfile
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter Topology Set MeasureTheory
open scoped ContDiff
namespace TwoRadius.Orbit
namespace FIK

/-- FIK's equation (36) specialized to complex dimension 2, O(-1), ν=0. -/
noncomputable def solitonPolynomial (φ μ : ℝ) :=
  2/(φ*μ^3)*((φ*μ)^2/2+(1-μ)*(1+φ*μ))

theorem fik_root : solitonPolynomial 1 (Real.sqrt 2)=0 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  unfold solitonPolynomial
  have hh : (1*Real.sqrt 2)^2/2+(1-Real.sqrt 2)*(1+1*Real.sqrt 2)=0 := by nlinarith
  rw [hh,mul_zero]

/-- The paper's angular coefficients (φ,φ_r), after scaling the real metric
by four, give (4+2t,Y). Here φ=1+t/2 and μ=√2. -/
theorem original_profile {t : ℝ} (ht : 0≤t) :
    4*solitonPolynomial (1+t/2) (Real.sqrt 2)=Y t := by
  have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have h1 : 0<1+t/2 := by linarith
  have h2 : 0<t+2 := by linarith
  have hr := Real.sqrt_pos.mpr (show 0<(2:ℝ) by norm_num)
  unfold solitonPolynomial Y
  field_simp [h1.ne',h2.ne',hr.ne']
  ring_nf
  simp only [show Real.sqrt 2 ^ 3 = 2*Real.sqrt 2 by rw [pow_succ,h],
    show Real.sqrt 2 ^ 4 = 4 by nlinarith [congrArg (· ^ 2) h],h]; ring

/-- In the regular moment radius r=√t, Y=r²K(r) with smooth positive K. -/
noncomputable def K (r : ℝ) := (Real.sqrt 2*r^2+4)/(r^2+2)
noncomputable def density (r : ℝ) := 2/Real.sqrt (K r)
noncomputable def arc (r : ℝ) := ∫ u in (0:ℝ)..r, density u
noncomputable def momentAt (s : ℝ) := (Function.invFun arc s)^2

theorem K_pos (r : ℝ) : 0<K r := by unfold K; positivity
theorem density_pos (r : ℝ) : 0<density r := div_pos (by norm_num) (Real.sqrt_pos.mpr (K_pos r))
theorem density_cont : Continuous density := by
  have hk : Continuous K := by unfold K; fun_prop (disch := intro r; positivity)
  exact continuous_const.div (Real.continuous_sqrt.comp hk) (fun r => (Real.sqrt_pos.mpr (K_pos r)).ne')
theorem arc_rate (r : ℝ) : HasDerivAt arc (density r) r :=
  intervalIntegral.integral_hasDerivAt_right (density_cont.intervalIntegrable ..)
    density_cont.stronglyMeasurable.stronglyMeasurableAtFilter density_cont.continuousAt
theorem arc_zero : arc 0=0 := by simp [arc]
theorem arc_strict : StrictMono arc := strictMono_of_deriv_pos fun r => (arc_rate r).deriv ▸ density_pos r

theorem arc_surjective : Function.Surjective arc := by
  have dd (r : ℝ) : 1 ≤ density r := by
    have h := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    have hk : K r≤4 := by
      apply (div_le_iff₀ (by positivity : 0<r^2+2)).mpr
      nlinarith [mul_nonneg (sq_nonneg r) (show 0≤4-Real.sqrt 2 by nlinarith)]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (K_pos r))).mpr
    nlinarith [Real.sq_sqrt (K_pos r).le]
  have inc : Monotone (fun t => arc t-t) := by
    apply monotone_of_deriv_nonneg
    · exact fun t => ((arc_rate t).sub (hasDerivAt_id t)).differentiableAt
    · intro t
      rw [show deriv (fun t => arc t-t) t=_ from ((arc_rate t).sub (hasDerivAt_id t)).deriv]
      linarith [dd t]
  intro s
  let l := min s 0
  let r := max s 0
  have left : arc l≤l := by
    have hh := inc (show l≤0 from min_le_right ..)
    change arc l-l≤arc 0-0 at hh; rw [arc_zero] at hh; linarith
  have right : r≤arc r := by
    have hh := inc (show 0≤r from le_max_right ..)
    change arc 0-0≤arc r-r at hh; rw [arc_zero] at hh; linarith
  obtain ⟨t,_,he⟩ := intermediate_value_Icc ((min_le_left s 0).trans (le_max_left ..))
    (show Continuous arc from continuous_iff_continuousAt.mpr fun _ => (arc_rate _).continuousAt).continuousOn
    (show s∈Icc (arc l) (arc r) from ⟨left.trans (min_le_left ..),(le_max_left ..).trans right⟩)
  exact ⟨t,he⟩

theorem momentAt_zero : momentAt 0=0 := by
  unfold momentAt
  rw [show Function.invFun arc 0=0 from by simpa only [arc_zero] using Function.leftInverse_invFun arc_strict.injective 0]; norm_num

end FIK

namespace SignedBolt
variable {g : Profile} {A B : ℝ} (bolt : SignedBolt g 1) (o : Equations g) (ac : ConicalEnd g A B)
    (k : ∀ s, 0<s → g.a s*deriv g.a s=g.b s) (a0 : g.a 0^2=4)
include bolt o ac k a0

/-- The substitution r=√t identifies arclength even at the collapsing orbit.
No initial value uniqueness theorem is applied to t'=√Y(t) at t=0. -/
theorem moment_eq_model {s : ℝ} (hs : 0≤s) : g.moment s=FIK.momentAt s := by
  let R := fun j => Real.sqrt (g.moment j)
  have mt : Continuous g.moment := by unfold Profile.moment; have := bolt.a_smooth.continuous; fun_prop
  have t0 : g.moment 0=0 := by simp [Profile.moment,a0]
  have inc : StrictMonoOn g.moment (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) mt.continuousOn
    rw [interior_Ici]; exact fun j hj => (o.moment_rate k hj).deriv ▸ o.b_pos j hj
  have pos {j : ℝ} (hj : 0<j) : 0<g.moment j := by
    rw [← t0]; exact inc (show (0:ℝ)∈Ici 0 by simp) hj.le hj
  have Yeq := (bolt.explicit_profile o ac k a0).1
  have unit {j : ℝ} (hj : 0<j) : HasDerivAt (fun j => FIK.arc (R j)) 1 j := by
    have hR : 0<R j := Real.sqrt_pos.mpr (pos hj)
    have hR2 : (R j)^2=g.moment j := Real.sq_sqrt (pos hj).le
    have hK := Real.sqrt_pos.mpr (FIK.K_pos (R j))
    have hsK := Real.sq_sqrt (FIK.K_pos (R j)).le
    have hb2 : g.b j^2=(R j)^2*FIK.K (R j) := by
      rw [Yeq j hj.le]; unfold FIK.Y FIK.K; rw [hR2]; ring
    have hb : g.b j=R j*Real.sqrt (FIK.K (R j)) := by
      have hh : g.b j^2=(R j*Real.sqrt (FIK.K (R j)))^2 := by rw [mul_pow,hsK,hb2]
      nlinarith only [hh,o.b_pos j hj,mul_pos hR hK,sq_nonneg (g.b j-R j*Real.sqrt (FIK.K (R j)))]
    convert (FIK.arc_rate (R j)).comp j ((o.moment_rate k hj).sqrt (pos hj).ne') using 1 <;> try rfl
    unfold FIK.density; change 1 = 2/_*(g.b j/(2*R j))
    rw [hb]; field_simp [hR.ne',hK.ne']
  have hc := continuous_iff_continuousAt.mpr (fun t => (FIK.arc_rate t).continuousAt)
  have hh := constant_on_segment (f := fun t => FIK.arc (R t)-t) hs
    ((hc.comp (Real.continuous_sqrt.comp mt)).sub continuous_id).continuousOn
    (fun j hj => by convert (unit hj.1).sub (hasDerivAt_id j) using 1 <;> first | rfl | norm_num)
  have has : FIK.arc (R s)=s := by simp [R,t0,FIK.arc_zero] at hh; linarith
  have hts : 0≤g.moment s := by rcases hs.eq_or_lt with rfl|hh; exact t0.ge; exact (pos hh).le
  unfold FIK.momentAt
  have hinv : Function.invFun FIK.arc s=R s := by
    simpa only [has] using Function.leftInverse_invFun FIK.arc_strict.injective (R s)
  rw [hinv]; exact (Real.sq_sqrt hts).symm

end SignedBolt
end TwoRadius.Orbit
