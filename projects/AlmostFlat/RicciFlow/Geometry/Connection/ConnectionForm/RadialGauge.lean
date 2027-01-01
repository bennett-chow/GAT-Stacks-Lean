/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Radial-gauge reconstruction from curvature

For a C1 connection form on an open set, the radial-gauge condition `A x x = 0`
recovers the connection along every radial segment by integrating its actual
curvature. Only curvature, not a derivative of curvature, enters the bound.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : V → V →L[ℝ] E →L[ℝ] E} {U : Set V}

private theorem radial_derivative_identity (hU : IsOpen U)
    (hA : ContDiffOn ℝ 1 A U) (hrad : ∀ x ∈ U, A x x = 0) {p : V} (hp : p ∈ U)
    (v : V) : fderiv ℝ A p v p + A p v = 0 := by
  have hd := ((hA.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hh := (hd.clm_apply (hasFDerivAt_id p)).congr_of_eventuallyEq
    (show (fun _ => (0 : E →L[ℝ] E)) =ᶠ[𝓝 p] (fun y => A y (id y)) from
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hp, hrad⟩).symm)
  have he := hh.unique (hasFDerivAt_const (0 : E →L[ℝ] E) p)
  have hv := congrArg (fun L : V →L[ℝ] E →L[ℝ] E => L v) he
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, id_eq,
    zero_apply, add_comm] using hv

/-- The derivative of the radial connection coefficient is the actual radial
curvature contraction. The base point lies in the given open radial-gauge domain. -/
theorem hasDerivAt_smul_connectionForm_radial (hU : IsOpen U)
    (hA : ContDiffOn ℝ 1 A U) (hrad : ∀ x ∈ U, A x x = 0)
    (x v : V) (u : E) {t : ℝ} (ht : t ≠ 0) (hp : t • x ∈ U) :
    HasDerivAt (fun s : ℝ => s • A (s • x) v u)
      (t • connectionFormCurvature A (t • x) x v u) t := by
  have hd := ((hA.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hpder : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have h0 : HasDerivAt (fun s : ℝ => A (s • x))
      (fderiv ℝ A (t • x) x) t := hd.comp_hasDerivAt t hpder
  have h1 : HasDerivAt (fun s : ℝ => A (s • x) v)
      (fderiv ℝ A (t • x) x v) t := by
    simpa only [map_zero, add_zero] using h0.clm_apply (hasDerivAt_const t v)
  have hAder : HasDerivAt (fun s : ℝ => A (s • x) v u)
      (fderiv ℝ A (t • x) x v u) t := by
    simpa only [map_zero, add_zero] using h1.clm_apply (hasDerivAt_const t u)
  have hder : HasDerivAt (fun s : ℝ => s • A (s • x) v u)
      (A (t • x) v u + t • fderiv ℝ A (t • x) x v u) t := by
    convert (hasDerivAt_id t).smul hAder using 1
    · ext s
      rfl
    · simp only [id_eq, one_smul, add_comm]
  have hx : A (t • x) x = 0 := by
    have h := hrad (t • x) hp
    rw [map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left ht
  have he := congrArg (fun L : E →L[ℝ] E => L u)
    (radial_derivative_identity hU hA hrad hp v)
  simp only [map_smul, add_apply,
    smul_apply, zero_apply] at he
  have hc : t • connectionFormCurvature A (t • x) x v u =
      A (t • x) v u + t • fderiv ℝ A (t • x) x v u := by
    simp only [connectionFormCurvature, hx, zero_apply,
      map_zero, add_zero, sub_zero, smul_sub]
    rw [← neg_eq_of_add_eq_zero_left he]
    abel
  rw [hc]
  exact hder

/-- The curvature contraction is continuous wherever the connection form is C1. -/
theorem continuousOn_connectionFormCurvature (hU : IsOpen U)
    (hA : ContDiffOn ℝ 1 A U) (x v : V) (u : E) :
    ContinuousOn (fun p => connectionFormCurvature A p x v u) U := by
  have hd := hA.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have ha := hA.continuousOn
  exact (((hd.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
    continuousOn_const).sub
    (((hd.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
      continuousOn_const) |>.add
    ((ha.clm_apply continuousOn_const).clm_apply
      ((ha.clm_apply continuousOn_const).clm_apply continuousOn_const)) |>.sub
    ((ha.clm_apply continuousOn_const).clm_apply
      ((ha.clm_apply continuousOn_const).clm_apply continuousOn_const))

variable [CompleteSpace E]

/-- Exact radial-gauge integral formula on a segment in the domain. -/
theorem connectionForm_eq_integral_radial_curvature (hU : IsOpen U)
    (hA : ContDiffOn ℝ 1 A U) (hrad : ∀ x ∈ U, A x x = 0)
    (x v : V) (u : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    A x v u = ∫ t in (0 : ℝ)..1, t • connectionFormCurvature A (t • x) x v u := by
  have hp : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have ha := hA.continuousOn.comp hp.continuousOn hseg
  have hc : ContinuousOn (fun t : ℝ => t • A (t • x) v u) (Icc 0 1) :=
    continuousOn_id.smul ((ha.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hi : ContinuousOn (fun t : ℝ => t • connectionFormCurvature A (t • x) x v u)
      (Icc 0 1) := continuousOn_id.smul
    ((continuousOn_connectionFormCurvature hU hA x v u).comp hp.continuousOn hseg)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
    (fun t ht => hasDerivAt_smul_connectionForm_radial hU hA hrad x v u ht.1.ne'
      (hseg t ⟨ht.1.le, ht.2.le⟩)) (hi.intervalIntegrable_of_Icc zero_le_one)
  simpa only [one_smul, zero_smul, sub_zero] using he.symm

/-- A curvature contraction bounded by `C` along a radial segment bounds the
corresponding connection coefficient by `C / 2`. -/
theorem norm_connectionForm_apply_le_of_radial_curvature (hU : IsOpen U)
    (hA : ContDiffOn ℝ 1 A U) (hrad : ∀ x ∈ U, A x x = 0)
    (x v : V) (u : E) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U)
    {C : ℝ} (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖connectionFormCurvature A (t • x) x v u‖ ≤ C) :
    ‖A x v u‖ ≤ C / 2 := by
  rw [connectionForm_eq_integral_radial_curvature hU hA hrad x v u hseg]
  have hi : IntervalIntegrable (fun t : ℝ => t * C) MeasureTheory.volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hb := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t : ℝ => t • connectionFormCurvature A (t • x) x v u) zero_le_one
    (Filter.Eventually.of_forall (fun t (ht : t ∈ Ioc (0 : ℝ) 1) => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left (hF t ⟨ht.1.le, ht.2⟩) ht.1.le)) hi
  have hv : (∫ t in (0 : ℝ)..1, t * C) = C / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  exact hb.trans_eq hv

/-- Operator-norm radial connection estimate from the actual curvature tensor.
The factor `1/2` comes from the radial integral. -/
theorem norm_connectionForm_le_of_curvature_bound (hU : IsOpen U)
    (hA : ContDiffOn ℝ 1 A U) (hrad : ∀ x ∈ U, A x x = 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ p ∈ U, ∀ x v : V, ∀ u : E,
      ‖connectionFormCurvature A p x v u‖ ≤ K * ‖x‖ * ‖v‖ * ‖u‖)
    (x : V) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    ‖A x‖ ≤ (K / 2) * ‖x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h := norm_connectionForm_apply_le_of_radial_curvature hU hA hrad x v u hseg
    (fun t ht => hF (t • x) (hseg t ht) x v u)
  convert h using 1
  ring

end DifferentialGeometry.Geometry.Connection
