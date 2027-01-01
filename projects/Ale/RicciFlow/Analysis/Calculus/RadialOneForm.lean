/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Reconstruction of a radially normalized one-form

A C1 linear one-form satisfying `θ x x = x` differs from the identity by
the radial integral of its actual antisymmetric derivative. No closedness or
integrability equation is assumed. The estimate keeps the quadratic radius.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {θ : E → E →L[ℝ] E} {U : Set E}

private theorem radial_derivative (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 1 θ U) (hrad : ∀ x ∈ U, θ x x = x)
    {p : E} (hp : p ∈ U) (v : E) :
    fderiv ℝ θ p v p + θ p v = v := by
  have hd := ((hθ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hh := (hd.clm_apply (hasFDerivAt_id p)).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 p] (fun y => θ y (id y)) from
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hp, hrad⟩).symm)
  have he := hh.unique (hasFDerivAt_id p)
  have hv := congrArg (fun L : E →L[ℝ] E => L v) he
  simpa only [add_apply, comp_apply, flip_apply, id_apply, id_eq, add_comm] using hv

private theorem hasDerivAt_radial_sub (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 1 θ U) (hrad : ∀ x ∈ U, θ x x = x)
    (x v : E) {t : ℝ} (hp : t • x ∈ U) :
    HasDerivAt (fun s : ℝ => s • (θ (s • x) v - v))
      (t • (fderiv ℝ θ (t • x) x v - fderiv ℝ θ (t • x) v x)) t := by
  have hd := ((hθ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hpder : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have h0 := hd.comp_hasDerivAt t hpder
  have h1 : HasDerivAt (fun s : ℝ => θ (s • x) v)
      (fderiv ℝ θ (t • x) x v) t := by
    simpa only [Function.comp_def, map_zero, add_zero] using h0.clm_apply (hasDerivAt_const t v)
  have hder := (hasDerivAt_id t).smul (h1.sub_const v)
  have he := radial_derivative hU hθ hrad hp v
  rw [map_smul] at he
  convert hder using 1
  · ext s
    rfl
  · simp only [id_eq, one_smul]
    have he' : θ (t • x) v - v = -(t • fderiv ℝ θ (t • x) v x) := by
      have heq : θ (t • x) v = v - t • fderiv ℝ θ (t • x) v x :=
        eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)
      calc
        _ = (v - t • fderiv ℝ θ (t • x) v x) - v := congrArg (fun z => z - v) heq
        _ = _ := by abel
    rw [smul_sub, he']
    abel

variable [CompleteSpace E]

/-- Exact radial reconstruction from the actual antisymmetric derivative. -/
theorem apply_sub_eq_integral_radial_fderiv_sub (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 1 θ U) (hrad : ∀ x ∈ U, θ x x = x)
    (x v : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    θ x v - v = ∫ t in (0 : ℝ)..1,
      t • (fderiv ℝ θ (t • x) x v - fderiv ℝ θ (t • x) v x) := by
  have hp : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hc : ContinuousOn (fun t : ℝ => t • (θ (t • x) v - v)) (Icc 0 1) :=
    continuousOn_id.smul
      (((hθ.continuousOn.comp hp.continuousOn hseg).clm_apply continuousOn_const).sub
        continuousOn_const)
  have hd := (hθ.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp hp.continuousOn hseg
  have hi : ContinuousOn (fun t : ℝ =>
      t • (fderiv ℝ θ (t • x) x v - fderiv ℝ θ (t • x) v x)) (Icc 0 1) :=
    continuousOn_id.smul
      (((hd.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
        ((hd.clm_apply continuousOn_const).clm_apply continuousOn_const))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun t ht => hasDerivAt_radial_sub hU hθ hrad x v (hseg t ⟨ht.1.le, ht.2.le⟩))
    (hi.intervalIntegrable_of_Icc zero_le_one)
  simpa only [one_smul, zero_smul, sub_zero] using he.symm

/-- A linear radial bound on the actual exterior derivative gives a quadratic
operator-norm estimate for the normalized one-form. -/
theorem norm_sub_id_le_of_radial_fderiv_sub_bound (hU : IsOpen U)
    (hθ : ContDiffOn ℝ 1 θ U) (hrad : ∀ x ∈ U, θ x x = x)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p ∈ U, ∀ X Y : E,
      ‖fderiv ℝ θ p X Y - fderiv ℝ θ p Y X‖ ≤ C * ‖p‖ * ‖X‖ * ‖Y‖)
    (x : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ‖θ x - ContinuousLinearMap.id ℝ E‖ ≤ (C / 3) * ‖x‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖θ x v - v‖ ≤ _
  rw [apply_sub_eq_integral_radial_fderiv_sub hU hθ hrad x v hseg]
  have hi : IntervalIntegrable (fun t : ℝ => t ^ 2 * (C * ‖x‖ ^ 2 * ‖v‖))
      MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun t : ℝ => t ^ 2 * (C * ‖x‖ ^ 2 * ‖v‖)) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hb := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t : ℝ => t • (fderiv ℝ θ (t • x) x v - fderiv ℝ θ (t • x) v x))
    zero_le_one (Filter.Eventually.of_forall (fun t (ht : t ∈ Ioc (0 : ℝ) 1) => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      have hh := mul_le_mul_of_nonneg_left
        (hbound (t • x) (hseg t ⟨ht.1.le, ht.2⟩) x v) ht.1.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le] at hh
      convert hh using 1
      ring)) hi
  have hv : (∫ t in (0 : ℝ)..1, t ^ 2 * (C * ‖x‖ ^ 2 * ‖v‖)) =
      ((C / 3) * ‖x‖ ^ 2) * ‖v‖ := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    norm_num
    ring
  exact hb.trans_eq hv

end ContinuousLinearMap
