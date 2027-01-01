/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Positive affine time changes with exact endpoint filters

The forward map is the physical parabolic time change and the inverse is the
one occurring in the rescaled metric and kernel. Both maps retain arbitrary
within-sets, in particular the closed slabs and their half-open pole filters.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus

/-- The increasing physical time change with its explicit inverse. -/
def parabolicTime (c : ℝ) (hc : 0 < c) (t₀ : ℝ) : ℝ ≃o ℝ where
  toFun t := c * (t - t₀)
  invFun t := t₀ + t / c
  left_inv t := by field_simp; ring
  right_inv t := by field_simp; ring
  map_rel_iff' := by
    intro x y
    exact (mul_le_mul_iff_right₀ hc).trans (sub_le_sub_iff_right t₀)

/-- Forward physical time. -/
@[simp] theorem parabolicTime_apply (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) :
    parabolicTime c hc t₀ t = c * (t - t₀) := rfl

/-- The exact inverse time used in the original rescaling contracts. -/
@[simp] theorem parabolicTime_symm_apply (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) :
    (parabolicTime c hc t₀).symm t = t₀ + t / c := rfl

/-- The forward time map is smooth with derivative equal to the scale. -/
theorem parabolicTime_hasDerivAt (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) :
    HasDerivAt (parabolicTime c hc t₀) c t := by
  simpa only [mul_one] using! HasDerivAt.const_mul c ((hasDerivAt_id t).sub_const t₀)

/-- The inverse time map has the reciprocal derivative at every time. -/
theorem parabolicTime_symm_hasDerivAt (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) :
    HasDerivAt (parabolicTime c hc t₀).symm (1 / c) t := by
  exact ((hasDerivAt_id t).div_const c).const_add t₀

/-- Smoothness of the full physical time map. -/
theorem parabolicTime_contDiff (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    ContDiff ℝ ∞ (parabolicTime c hc t₀) :=
  contDiff_const.mul (contDiff_id.sub contDiff_const)

/-- Smoothness of the exact inverse physical time map. -/
theorem parabolicTime_symm_contDiff (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    ContDiff ℝ ∞ (parabolicTime c hc t₀).symm :=
  contDiff_const.add (contDiff_id.div_const c)

/-- Exact forward transport of an arbitrary within-set filter. -/
theorem parabolicTime_tendsto (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) (S : Set ℝ) :
    Tendsto (parabolicTime c hc t₀) (𝓝[S] t)
      (𝓝[parabolicTime c hc t₀ '' S] parabolicTime c hc t₀ t) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(parabolicTime_contDiff c hc t₀).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mem_image_of_mem _ hr

/-- Exact inverse transport, including all closed-slab and half-open endpoint filters. -/
theorem parabolicTime_symm_tendsto (c : ℝ) (hc : 0 < c) (t₀ t : ℝ) (S : Set ℝ) :
    Tendsto (parabolicTime c hc t₀).symm (𝓝[parabolicTime c hc t₀ '' S] t)
      (𝓝[S] (parabolicTime c hc t₀).symm t) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(parabolicTime_symm_contDiff c hc t₀).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨z, hz, rfl⟩ := hr
  simpa only [OrderIso.symm_apply_apply] using hz

end RicciFlow.Analysis.Calculus
