/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.CompactIntegral
import DifferentialGeometry.Analysis.Integration.PolarDisk
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Traces on a thin collar

First integrate the fundamental theorem of calculus along the normal interval.
On a disk, a radial flux identity bounds the boundary mass using the interior
mass and energy. A family of smooth polynomials shows why the energy bound matters.
-/
noncomputable section

namespace RicciFlow.Analysis.CollarTrace

open DifferentialGeometry.Analysis MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- BEGIN READER normal_interval
theorem normal_interval {f : ℝ → E} {h : ℝ} (hh : 0 < h)
    (hf : AbsolutelyContinuousOnInterval f 0 h)
    (hd : MemLp (deriv f) 2 (volume.restrict (Icc 0 h))) :
    ‖f 0‖ ^ 2 ≤ (2 / h) * (∫ y in 0..h, ‖f y‖ ^ 2) +
      2 * h * (∫ y in 0..h, ‖deriv f y‖ ^ 2) := by
  let K := ∫ y in 0..h, ‖deriv f y‖ ^ 2
  have hj : IntervalIntegrable (fun y => ‖f y‖ ^ 2) volume 0 h :=
    (hf.continuousOn.norm.pow 2).intervalIntegrable
  have hbound (y : ℝ) (hy : y ∈ Icc 0 h) :
      ‖f 0‖ ^ 2 ≤ 2 * ‖f y‖ ^ 2 + 2 * h * K := by
    have he := norm_sub_sq_le_mul_integral_norm_deriv_sq_of_absolutelyContinuousOnInterval
      hf hd (show 0 ∈ Icc 0 h from ⟨le_rfl, hh.le⟩) hy
    have ht : ‖f 0‖ ≤ ‖f 0 - f y‖ + ‖f y‖ := by
      simpa only [add_comm] using norm_le_insert' (f 0) (f y)
    have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 ht
    change ‖f 0 - f y‖ ^ 2 ≤ (h - 0) * K at he
    nlinarith [sq_nonneg (‖f 0 - f y‖ - ‖f y‖)]
  have hi := intervalIntegral.integral_mono_on hh.le
    (intervalIntegrable_const (b := h) (a := 0))
    ((hj.const_mul 2).add intervalIntegrable_const) hbound
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hj.const_mul 2)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hi
  simp only [sub_zero, smul_eq_mul] at hi
  change ‖f 0‖ ^ 2 ≤ _ + 2 * h * K
  apply (le_of_mul_le_mul_left _ hh)
  convert hi using 1
  field_simp
-- END READER normal_interval

-- BEGIN READER flat_strip_trace
theorem flat_strip_trace {v d : ℝ → ℝ → E} {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h)
    (hv : Continuous (Function.uncurry v)) (hd : Continuous (Function.uncurry d))
    (hderiv : ∀ x y, HasDerivAt (v x) (d x y) y) :
    (∫ x in 0..L, ‖v x 0‖ ^ 2) ≤
      (2 / h) * (∫ x in 0..L, ∫ y in 0..h, ‖v x y‖ ^ 2) +
        (2 * h) * (∫ x in 0..L, ∫ y in 0..h, ‖d x y‖ ^ 2) := by
  have hcV : Continuous (fun x => ∫ y in 0..h, ‖v x y‖ ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (s := fun _ : ℝ => h) (f := fun x y => ‖v x y‖ ^ 2)
      (show Continuous (fun p : ℝ × ℝ => ‖v p.1 p.2‖ ^ 2) from hv.norm.pow 2)
      continuous_const
  have hcD : Continuous (fun x => ∫ y in 0..h, ‖d x y‖ ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (s := fun _ : ℝ => h) (f := fun x y => ‖d x y‖ ^ 2)
      (show Continuous (fun p : ℝ × ℝ => ‖d p.1 p.2‖ ^ 2) from hd.norm.pow 2)
      continuous_const
  have hcR : Continuous (fun x => ‖v x 0‖ ^ 2) :=
    (hv.comp (continuous_id.prodMk continuous_const)).norm.pow 2
  have hmono (x : ℝ) : ‖v x 0‖ ^ 2 ≤
      (2 / h) * (∫ y in 0..h, ‖v x y‖ ^ 2) + (2 * h) * (∫ y in 0..h, ‖d x y‖ ^ 2) := by
    have heq : deriv (v x) = d x := funext fun y => (hderiv x y).deriv
    have hcont : Continuous (d x) := hd.comp (continuous_const.prodMk continuous_id)
    have hcd : ContDiff ℝ 1 (v x) := contDiff_one_iff_deriv.mpr
      ⟨fun y => (hderiv x y).differentiableAt, heq ▸ hcont⟩
    obtain ⟨K, hK⟩ := hcd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc 0 h)
      isCompact_uIcc
    have hmem : MemLp (d x) 2 (volume.restrict (Icc 0 h)) :=
      (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
        (hcont.norm.pow 2).integrableOn_Icc
    have he := normal_interval hh hK.absolutelyContinuousOnInterval (heq ▸ hmem)
    simpa [heq] using he
  have hcvBound := (continuous_const (y := 2/h)).mul hcV
  have hcdBound := (continuous_const (y := 2*h)).mul hcD
  have hi := intervalIntegral.integral_mono_on (μ := volume) hL (hcR.intervalIntegrable ..)
    ((hcvBound.add hcdBound).intervalIntegrable ..)
    (fun x _ => hmono x)
  change _ ≤ ∫ x in 0..L, (2/h * (∫ y in 0..h, ‖v x y‖ ^ 2)) +
    (2*h * (∫ y in 0..h, ‖d x y‖ ^ 2)) at hi
  rw [intervalIntegral.integral_add
    (f := fun x => 2/h * (∫ y in 0..h, ‖v x y‖ ^ 2))
    (g := fun x => 2*h * (∫ y in 0..h, ‖d x y‖ ^ 2))
    (hcvBound.intervalIntegrable ..) (hcdBound.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  exact hi
-- END READER flat_strip_trace


/-- Integrate the radial derivative of r²F along each ray, then average over directions. -/
-- BEGIN READER disk_flux
theorem disk_flux {F : ℂ → ℝ} (hF : ContDiff ℝ 1 F) :
    (∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 1 θ)) =
      ∫ z in Metric.ball (0 : ℂ) 1, (2 * F z + fderiv ℝ F z z) := by
  let G (z : ℂ) := 2 * F z + fderiv ℝ F z z
  have hG : Continuous G := (continuous_const.mul hF.continuous).add
    ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_id)
  have hic : IntegrableOn G (Metric.closedBall (0 : ℂ) 1) volume :=
    hG.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  let P (r θ : ℝ) := r * G (circleMap 0 r θ)
  have hP : Continuous (Function.uncurry P) := by
    change Continuous fun p : ℝ × ℝ => p.1 * G (circleMap 0 p.1 p.2)
    unfold circleMap
    fun_prop
  have hi : IntegrableOn (Function.uncurry P)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume) :=
    hP.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hswap : (∫ r in Ioo (0 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi, P r θ) =
      ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioo (0 : ℝ) 1, P r θ :=
    integral_integral_swap (by
      rw [Measure.prod_restrict]
      exact hi.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  change _ = ∫ z in Metric.ball (0 : ℂ) 1, G z
  rw [integral_ball_zero_eq_integral_circle (hic.mono_set Metric.ball_subset_closedBall)]
  simp_rw [smul_eq_mul, ← integral_const_mul]
  change _ = ∫ r in Ioo (0 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi, P r θ
  rw [hswap]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  let e := circleMap 0 1 θ
  have he (r : ℝ) : circleMap 0 r θ = r • e := by simp [e, circleMap, Complex.real_smul]
  have hray (r : ℝ) : HasDerivAt (fun s : ℝ => s • e) e r := by
    simpa using (hasDerivAt_id r).smul_const e
  have hD (r : ℝ) : HasDerivAt (fun s : ℝ => s^2 * F (s • e)) (P r θ) r := by
    have hr := ((hasDerivAt_id r).pow 2).mul
      ((hF.differentiable one_ne_zero (r • e)).hasFDerivAt.comp_hasDerivAt r (hray r))
    change HasDerivAt (fun s : ℝ => s^2 * F (s • e))
      (((2 : ℕ) : ℝ) * r^(2-1 : ℕ) * 1 * F (r • e) + r^2 * fderiv ℝ F (r • e) e) r at hr
    convert hr using 1
    simp only [P, G, he, map_smul, smul_eq_mul]
    norm_num
    ring
  have hcont : Continuous (fun r => P r θ) := hP.comp (continuous_id.prodMk continuous_const)
  change F e = ∫ r in Ioo (0 : ℝ) 1, P r θ
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r) (hcont.intervalIntegrable ..)]
  simp [e]
-- END READER disk_flux

private theorem integrable_on_disk {G : ℂ → ℝ} (hG : Continuous G) :
    IntegrableOn G (Metric.ball (0 : ℂ) 1) volume :=
  (hG.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    Metric.ball_subset_closedBall

open scoped RealInnerProductSpace

-- BEGIN READER smooth_disk_trace
theorem smooth_disk_trace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : ℂ → V} (hw : ContDiff ℝ 1 w) :
    (∫ θ in Ioo (-Real.pi) Real.pi, ‖w (circleMap 0 1 θ)‖ ^ 2) ≤
      2 * (∫ z in Metric.ball (0 : ℂ) 1, ‖w z‖^2) +
      2 * (Real.sqrt (∫ z in Metric.ball (0 : ℂ) 1, ‖w z‖^2) *
        Real.sqrt (∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ w z‖^2)) := by
  let μ := volume.restrict (Metric.ball (0 : ℂ) 1)
  let f (z : ℂ) := ‖w z‖
  let g (z : ℂ) := ‖fderiv ℝ w z‖
  have hf : Continuous f := hw.continuous.norm
  have hg : Continuous g := (hw.continuous_fderiv one_ne_zero).norm
  have hf2 : Integrable (fun z => f z ^ 2) μ := integrable_on_disk (hf.pow 2)
  have hg2 : Integrable (fun z => g z ^ 2) μ := integrable_on_disk (hg.pow 2)
  have hfL : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (by simpa only [f, Real.norm_eq_abs, abs_norm] using hf2)
  have hgL : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
    (by simpa only [g, Real.norm_eq_abs, abs_norm] using hg2)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun z => norm_nonneg (w z)))
    (Eventually.of_forall (fun z => norm_nonneg (fderiv ℝ w z)))
    (by simpa using hfL) (by simpa using hgL)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  let D (z : ℂ) := fderiv ℝ (fun v => ‖w v‖^2) z z
  have hs : ContDiff ℝ 1 (fun v => ‖w v‖^2) := hw.norm_sq (𝕜 := ℝ)
  have hcD : Continuous D := (hs.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hpt : ∀ᵐ z ∂μ, D z ≤ 2 * (f z * g z) := by
    filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : ℂ)) (ε := (1 : ℝ)))] with z hz
    have hz1 : ‖z‖ ≤ 1 := (by simpa using hz : ‖z‖ < 1).le
    have hdz := (fderiv ℝ w z).le_opNorm z
    have hdz' : ‖fderiv ℝ w z z‖ ≤ g z :=
      hdz.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hz1 (norm_nonneg (fderiv ℝ w z)))
    have hin := (real_inner_le_norm (w z) (fderiv ℝ w z z)).trans
      (mul_le_mul_of_nonneg_left hdz' (norm_nonneg (w z)))
    change fderiv ℝ (fun v => ‖w v‖^2) z z ≤ _
    rw [((hw.differentiable one_ne_zero z).hasFDerivAt.norm_sq).fderiv]
    simpa [f, two_smul, two_mul] using add_le_add hin hin
  have hI := integral_mono_ae (integrable_on_disk hcD)
    ((integrable_on_disk (hf.mul hg)).const_mul 2) hpt
  rw [integral_const_mul] at hI
  rw [disk_flux hs]
  change (∫ z, 2 * f z^2 + D z ∂μ) ≤ _
  rw [integral_add (hf2.const_mul 2) (integrable_on_disk hcD), integral_const_mul]
  change _ ≤ 2 * (∫ z, f z^2 ∂μ) + 2 * (Real.sqrt (∫ z, f z^2 ∂μ) * Real.sqrt (∫ z, g z^2 ∂μ))
  exact add_le_add le_rfl (hI.trans (mul_le_mul_of_nonneg_left hCS (by norm_num)))
-- END READER smooth_disk_trace

-- BEGIN READER traces_tendsto_zero
theorem traces_tendsto_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : ℕ → ℂ → V} (hw : ∀ j, ContDiff ℝ 1 (w j))
    (hI : Tendsto (fun j => ∫ z in Metric.ball (0 : ℂ) 1, ‖w j z‖ ^ 2) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ j, (∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (w j) z‖ ^ 2) ≤ B) :
    Tendsto (fun j => ∫ θ in Ioo (-Real.pi) Real.pi, ‖w j (circleMap 0 1 θ)‖ ^ 2)
      atTop (𝓝 0) := by
  let I (j : ℕ) := ∫ z in Metric.ball (0 : ℂ) 1, ‖w j z‖ ^ 2
  have hroot : Tendsto (fun j => Real.sqrt (I j)) atTop (𝓝 0) := by
    simpa only [I, Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hI
  have hlim : Tendsto (fun j => 2 * I j + 2 * (Real.sqrt (I j) * Real.sqrt B)) atTop (𝓝 0) := by
    simpa using (hI.const_mul 2).add ((hroot.mul_const (Real.sqrt B)).const_mul 2)
  apply squeeze_zero (fun j => integral_nonneg (fun θ => sq_nonneg _)) _ hlim
  intro j
  apply (smooth_disk_trace (hw j)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB j)) (Real.sqrt_nonneg _)) (by norm_num))
-- END READER traces_tendsto_zero

-- BEGIN READER disk_norm_moment
theorem disk_norm_moment (n : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) 1, ‖z‖ ^ n) = 2 * Real.pi / ((n : ℝ) + 2) := by
  have hc : Continuous (fun z : ℂ => ‖z‖ ^ n) := continuous_norm.pow n
  have hic : IntegrableOn (fun z : ℂ => ‖z‖ ^ n) (Metric.closedBall 0 1) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)
  have hi := hic.mono_set
    Metric.ball_subset_closedBall
  have hm := integral_unit_disk_eq_of_circle_integral hi n (2 * Real.pi) (by
    intro r hr
    simp only [norm_circleMap_zero, abs_of_pos hr.1, setIntegral_const, measureReal_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi),
      smul_eq_mul]
    ring)
  simpa only [smul_eq_mul, div_eq_inv_mul, mul_one] using hm
-- END READER disk_norm_moment

/-- The smooth polynomial with the constant boundary trace considered in the figure. -/
def rimProfile (m : ℕ) (z : ℂ) : ℝ := (‖z‖ ^ 2) ^ m

-- BEGIN READER exact_rim_mass
theorem exact_rim_mass (m : ℕ) :
    (∀ θ : ℝ, rimProfile m (circleMap 0 1 θ) = 1) ∧
    (∫ z in Metric.ball (0 : ℂ) 1, (rimProfile m z) ^ 2) = Real.pi / (2 * m + 1) := by
  constructor
  · intro θ
    simp [rimProfile, norm_circleMap_zero]
  · have hp (z : ℂ) : (rimProfile m z) ^ 2 = ‖z‖ ^ (4 * m) := by
      simp only [rimProfile, ← pow_mul]
      congr 1
      omega
    simp_rw [hp]
    rw [disk_norm_moment]
    push_cast
    field_simp
    ring
-- END READER exact_rim_mass

-- BEGIN READER exact_rim_energy
theorem exact_rim_energy (n : ℕ) :
    (∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (rimProfile (n + 1)) z‖ ^ 2) =
      2 * Real.pi * (n + 1) := by
  have hp (z : ℂ) : ‖fderiv ℝ (rimProfile (n+1)) z‖ ^ 2 =
      (4 * ((n : ℝ) + 1)^2) * ‖z‖ ^ (4*n+2) := by
    change ‖fderiv ℝ (fun w : ℂ => (‖w‖^2)^(n+1)) z‖ ^ 2 = _
    rw [((hasStrictFDerivAt_norm_sq z).hasFDerivAt.pow (n+1)).fderiv]
    rw [Nat.add_sub_cancel, nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ z)]
    push_cast
    rw [norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    norm_num
    rw [show 4*n+2 = 2*(2*n)+2 by omega, pow_add, pow_mul, pow_mul]
    ring
  simp_rw [hp]
  rw [MeasureTheory.integral_const_mul, disk_norm_moment]
  push_cast
  field_simp
  ring
-- END READER exact_rim_energy

end RicciFlow.Analysis.CollarTrace

set_option linter.hashCommand false
#check @RicciFlow.Analysis.CollarTrace.normal_interval
#print axioms RicciFlow.Analysis.CollarTrace.normal_interval
#check @RicciFlow.Analysis.CollarTrace.flat_strip_trace
#print axioms RicciFlow.Analysis.CollarTrace.flat_strip_trace
#check @RicciFlow.Analysis.CollarTrace.disk_flux
#print axioms RicciFlow.Analysis.CollarTrace.disk_flux
#check @RicciFlow.Analysis.CollarTrace.smooth_disk_trace
#print axioms RicciFlow.Analysis.CollarTrace.smooth_disk_trace
#check @RicciFlow.Analysis.CollarTrace.traces_tendsto_zero
#print axioms RicciFlow.Analysis.CollarTrace.traces_tendsto_zero
#check @RicciFlow.Analysis.CollarTrace.disk_norm_moment
#print axioms RicciFlow.Analysis.CollarTrace.disk_norm_moment
#check @RicciFlow.Analysis.CollarTrace.exact_rim_mass
#print axioms RicciFlow.Analysis.CollarTrace.exact_rim_mass
#check @RicciFlow.Analysis.CollarTrace.exact_rim_energy
#print axioms RicciFlow.Analysis.CollarTrace.exact_rim_energy
