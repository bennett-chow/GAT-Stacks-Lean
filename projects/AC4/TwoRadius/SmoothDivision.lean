import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace TwoRadius

private noncomputable def moment (k : ℕ) (f : ℝ → ℝ) (s : ℝ) :=
  ∫ t in (0:ℝ)..1, t^k*f (t*s)

private theorem moment_deriv (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    HasDerivAt (moment k f) (moment (k+1) (deriv f) s) s := by
  let I := Icc (s-1) (s+1)
  let J := Icc (0:ℝ) 1
  let H := fun p : ℝ × ℝ => ‖p.2^(k+1)*deriv f (p.2*p.1)‖
  have hc := hf.continuous
  have hdc := hf.continuous_deriv (by simp)
  have hH : Continuous H := by unfold H; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hH.continuousOn : ContinuousOn H (I ×ˢ J))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => t^k*f (t*x)) (F' := fun x t => t^(k+1)*deriv f (t*x))
    (s := I) (bound := fun _ => M) (μ := volume) (a := 0) (b := 1)
    (Icc_mem_nhds (by linarith : s-1<s) (by linarith : s<s+1)) _ _ _ _ _ _).2
  · filter_upwards with x
    exact (show Continuous (fun t : ℝ => t^k*f (t*x)) by fun_prop).aestronglyMeasurable
  · exact (show Continuous (fun t : ℝ => t^k*f (t*s)) by fun_prop).intervalIntegrable ..
  · exact (show Continuous (fun t : ℝ => t^(k+1)*deriv f (t*s)) by fun_prop).aestronglyMeasurable
  · filter_upwards with t ht x hx
    exact hM (mem_image_of_mem H (show (x,t) ∈ I ×ˢ J from ⟨hx,⟨(by simpa using ht.1.le),(by simpa using ht.2)⟩⟩))
  · exact intervalIntegrable_const
  · filter_upwards with t _ x _
    have hd := (((hf.differentiable (by simp)) (t*x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul t)).const_mul (t^k)
    convert hd using 1 <;> first | rfl | (simp only [pow_succ]; ring)

private theorem moment_smooth (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (moment k f) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro n _
  induction n generalizing k f with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (moment_deriv k hf x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (moment_deriv k hf x).differentiableAt,by simp,?_⟩
    rw [show deriv (moment k f) = moment (k+1) (deriv f) from funext fun x => (moment_deriv k hf x).deriv]
    exact ih (k+1) (contDiff_infty_iff_deriv.mp hf).2 le_top

/-- One-variable smooth division by signed distance. The regular factor and its
bolt value are obtained by integrating the derivative along the segment. -/
theorem smooth_division {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hz : f 0=0) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0=deriv f 0 ∧ ∀ s, f s=s*h s := by
  refine ⟨moment 0 (deriv f),moment_smooth 0 (contDiff_infty_iff_deriv.mp hf).2,?_,?_⟩
  · simp [moment]
  · intro s
    have hdc := hf.continuous_deriv (by simp)
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (f := fun t => f (t*s)) (f' := fun t => s*deriv f (t*s)) (fun t _ => by
        convert (((hf.differentiable (by simp)) (t*s)).hasDerivAt.comp t ((hasDerivAt_id t).mul_const s)) using 1 <;> first | rfl | ring)
      ((show Continuous (fun t => s*deriv f (t*s)) by fun_prop).intervalIntegrable ..)
    simpa [moment,hz,intervalIntegral.integral_const_mul] using eqn.symm

end TwoRadius
