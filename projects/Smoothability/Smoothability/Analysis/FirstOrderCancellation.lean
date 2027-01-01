/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Actual two-term first-order cancellation on compactly supported C1 vector
inputs. The integration-by-parts identity is proved from genuine derivatives.
No derivative of an arbitrary L2 input is assumed. -/
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Topology ContDiff ENNReal
namespace Smoothability.FirstOrderCancellation
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ E] in
private theorem hasCompactSupport_apply_right {u : E → V}
    (hu : HasCompactSupport u) (a : E → V →L[ℝ] W) :
    HasCompactSupport (fun x => a x (u x)) := by
  apply hu.mono
  intro x hx
  change a x (u x) ≠ 0 at hx
  change u x ≠ 0
  intro h
  exact hx (by rw [h, map_zero])

/-- Exact derivative of the operator-valued coefficient times translated
kernel, with both minus signs retained. -/
theorem fderiv_weighted_coefficient_difference
    {ρ : E → ℝ} (hρ : Differentiable ℝ ρ)
    {a : E → V →L[ℝ] W} (ha : Differentiable ℝ a) (x y v : E) :
    fderiv ℝ (fun z => ρ (x - z) • (a x - a z)) y v =
      -(fderiv ℝ ρ (x - y) v • (a x - a y)) -
        ρ (x - y) • (fderiv ℝ a y v) := by
  have hr := (hρ (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  have hd := (hasFDerivAt_const (a x) y).sub (ha y).hasFDerivAt
  have h := hr.smul hd
  have hv := congrArg (fun T : E →L[ℝ] (V →L[ℝ] W) => T v) h.fderiv
  change fderiv ℝ (fun z => ρ (x - z) • (a x - a z)) y v = _ at hv
  simpa only [_root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, zero_sub, map_neg, neg_smul, smul_neg,
    _root_.neg_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply,
    sub_eq_add_neg, zero_add, add_zero, add_comm] using hv

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- On genuine compactly supported C1 inputs, the two signed first-order
kernel terms equal the coefficient-difference kernel applied to the actual
classical derivative of the input. All integrability is derived internally. -/
theorem two_term_cancellation
    {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ 1 a)
    {u : E → V} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (x v : E) :
    (∫ y, fderiv ℝ ρ (x - y) v • ((a x - a y) (u y)) ∂μ) +
      (∫ y, ρ (x - y) • ((fderiv ℝ a y v) (u y)) ∂μ) =
    ∫ y, ρ (x - y) • ((a x - a y) (fderiv ℝ u y v)) ∂μ := by
  let b : E → V →L[ℝ] W := fun y => ρ (x - y) • (a x - a y)
  have hb : ContDiff ℝ 1 b :=
    (hρ.comp (contDiff_const.sub contDiff_id)).smul (contDiff_const.sub ha)
  have hdu : Continuous (fun y => fderiv ℝ u y v) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdb : Continuous (fun y => fderiv ℝ b y v) :=
    (hb.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi₁ : Integrable (fun y => (fderiv ℝ b y v) (u y)) μ :=
    (hdb.clm_apply hu.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_apply_right huc _)
  have hi₂ : Integrable (fun y => b y (fderiv ℝ u y v)) μ :=
    (hb.continuous.clm_apply hdu).integrable_of_hasCompactSupport
      (hasCompactSupport_apply_right (huc.fderiv_apply ℝ v) _)
  have hi₀ : Integrable (fun y => b y (u y)) μ :=
    (hb.continuous.clm_apply hu.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_apply_right huc _)
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := (ContinuousLinearMap.apply ℝ W).flip) hi₁ hi₂ hi₀
    (fun y _ => hb.differentiable (by norm_num) y)
    (fun y _ => hu.differentiable (by norm_num) y)
  have he (y : E) : (fderiv ℝ b y v) (u y) =
      -(fderiv ℝ ρ (x - y) v • ((a x - a y) (u y))) -
        ρ (x - y) • ((fderiv ℝ a y v) (u y)) := by
    rw [fderiv_weighted_coefficient_difference
      (hρ.differentiable (by norm_num)) (ha.differentiable (by norm_num))]
    simp
  have h₁ : Integrable (fun y => fderiv ℝ ρ (x - y) v • ((a x - a y) (u y))) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((hρ.continuous_fderiv (by norm_num)).comp
        (continuous_const.sub continuous_id)).clm_apply continuous_const).smul
        ((continuous_const.sub ha.continuous).clm_apply hu.continuous)
    · exact (hasCompactSupport_apply_right huc _).smul_left
  have h₂ : Integrable (fun y => ρ (x - y) • ((fderiv ℝ a y v) (u y))) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hρ.continuous.comp (continuous_const.sub continuous_id)).smul
        (((ha.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply hu.continuous)
    · exact (hasCompactSupport_apply_right huc _).smul_left
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply] at hibp
  simp_rw [he] at hibp
  rw [integral_sub (f := fun y => -(fderiv ℝ ρ (x - y) v • ((a x - a y) (u y))))
    (g := fun y => ρ (x - y) • ((fderiv ℝ a y v) (u y))) h₁.neg h₂,
    integral_neg, neg_sub, sub_neg_eq_add] at hibp
  simpa only [b, _root_.smul_apply, add_comm] using hibp.symm

end Smoothability.FirstOrderCancellation

namespace Smoothability.FirstOrderCancellation
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- Genuine smooth L2 density extends convergence of a uniformly bounded
linear family from compactly supported smooth functions to every L2 class.
The first-order kernel application must still supply this family's maps,
uniform bound, and the smooth-input convergence proved using cancellation. -/
theorem tendsto_zero_of_uniform_bound_of_smooth
    {l : Filter ι} (T : ι → Lp V 2 μ →L[ℝ] W)
    {C : ℝ} (hC : ∀ i, ‖T i‖ ≤ C)
    (hsmooth : ∀ (g : E → V), HasCompactSupport g → ContDiff ℝ ∞ g →
      ∀ hg : MemLp g 2 μ, Tendsto (fun i => T i (hg.toLp g)) l (𝓝 0))
    (u : Lp V 2 μ) : Tendsto (fun i => T i u) l (𝓝 0) := by
  have heq : Equicontinuous (fun i x => T i x) :=
    Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => C*t)
      (by simpa only [ContinuousAt, mul_zero] using (show Continuous (fun t : ℝ => C*t) from
        continuous_const.mul continuous_id).continuousAt (x := 0))
      (fun i x => T i x) (fun x y i => by
        simp only [dist_eq_norm, ← map_sub]
        exact ((T i).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)))
  have hd := Lp.dense_hasCompactSupport_contDiff (μ := μ) (F := V) (p := 2) (by norm_num)
  apply (heq u).tendsto_of_mem_closure (f := fun _ => (0 : W)) tendsto_const_nhds
    (s := {f : Lp V 2 μ | ∃ g : E → V, f =ᵐ[μ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g})
  · intro f hf
    obtain ⟨g, hfg, hgc, hgs⟩ := hf
    have hg : MemLp g 2 μ := hgs.continuous.memLp_of_hasCompactSupport hgc
    have hfeq : f = hg.toLp g := Lp.ext (hfg.trans hg.coeFn_toLp.symm)
    rw [hfeq]
    exact hsmooth g hgc hgs hg
  · exact hd u

end Smoothability.FirstOrderCancellation
