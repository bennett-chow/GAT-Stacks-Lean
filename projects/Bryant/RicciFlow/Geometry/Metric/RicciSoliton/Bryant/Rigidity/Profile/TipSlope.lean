/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ModelProfile
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # The normalized scalar slope at the Bryant tip

The critical value of the potential is an endpoint. The canonical slope there is
a right derivative, independent of any smooth extension to negative potential levels.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint.RadialModel

variable {b f B : ℝ → ℝ} (h : RadialModel b f)

include h

/-- Rotational regularity and Hamilton normalization give the radial Hessian eigenvalue
`1/4` at the tip in dimension four. -/
theorem potential_second_tip : deriv (deriv f) 0 = 1 / 4 := by
  let q := deriv f
  let w := deriv q
  have hq : ContDiff ℝ ∞ q := h.smooth_potential.deriv'
  have hw : ContDiff ℝ ∞ w := hq.deriv'
  have hb' : ContDiff ℝ ∞ (deriv b) := h.smooth_warp.deriv'
  have hq0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt, q, h.potential_slope_tip] using
      hq.continuous.continuousWithinAt (x := 0) (s := Ioi 0)
  have hb0 : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt, h.warp_tip] using
      h.smooth_warp.continuous.continuousWithinAt (x := 0) (s := Ioi 0)
  have hb1 : Tendsto (deriv b) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt, h.warp_slope_tip] using
      hb'.continuous.continuousWithinAt (x := 0) (s := Ioi 0)
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := hw.continuous.continuousWithinAt
  have hquot : Tendsto (fun x => q x / b x) (𝓝[>] 0) (𝓝 (w 0)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := w) (g' := deriv b)
      (Eventually.of_forall fun x => (hq.differentiable (by simp) x).hasDerivAt)
      (Eventually.of_forall fun x => (h.smooth_warp.differentiable (by simp) x).hasDerivAt)
      _ hq0 hb0
    · simpa only [div_one, Pi.div_def] using hw0.div hb1 one_ne_zero
    · filter_upwards [self_mem_nhdsWithin] with x hx using (h.warp_slope_pos _ hx).ne'
  have hlim := hw0.add ((hquot.mul hb1).const_mul 3)
  have he : Tendsto (fun x => 1 - q x ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Pi.sub_def, Pi.pow_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hq0.pow 2)
  have hlim' : Tendsto (fun x => 1 - q x ^ 2) (𝓝[>] 0) (𝓝 (w 0 + 3 * (w 0 * 1))) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [show 1 - q x ^ 2 = w x + 3 * q x * deriv b x / b x from h.hamilton x hx]
    ring
  have heq := tendsto_nhds_unique he hlim'
  change w 0 = _
  linarith

/-- The inverse potential coordinate extends continuously to radial distance zero on the right. -/
theorem inverseRadius_at_zero : Tendsto (inverseRadius f) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ht.trans (h.potential_onto.mapsTo_invFunOn hy)
  · intro t ht
    filter_upwards [Ioo_mem_nhdsGT (h.potential_pos ht)] with y hy
    obtain ⟨r, hr, rfl⟩ := h.potential_onto hy.1
    rw [h.inverseRadius_potential hr]
    by_contra! h'
    exact hy.2.not_ge (h.potential_mono.monotoneOn ht.le (Ioi_subset_Ici_self hr) h')

/-- With tip scalar normalized to one, the scalar has right derivative `-1/2` at zero. -/
theorem scalar_slope_tip {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r)
    (hB0 : B 0 = 1) : HasDerivWithinAt B (-(1 / 2)) (Ici 0) 0 := by
  have hq : ContDiff ℝ ∞ (deriv f) := h.smooth_potential.deriv'
  have hw : ContDiff ℝ ∞ (deriv (deriv f)) := hq.deriv'
  have hR : ContDiff ℝ ∞ (radialScalar f) := contDiff_const.sub (hq.pow 2)
  have htip : radialScalar f 0 = 1 := by simp [radialScalar, h.potential_slope_tip]
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    ((h.smooth_scalar hB).differentiableOn (by simp))
  · change Tendsto B (𝓝[>] 0) (𝓝 (B 0))
    rw [hB0, ← htip]
    apply (hR.continuous.continuousAt.tendsto.comp h.inverseRadius_at_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨r, hr, rfl⟩ := h.potential_onto hy
    simp [Function.comp_apply, h.inverseRadius_potential hr, hB r hr]
  · exact self_mem_nhdsWithin
  · have hh := (hw.continuous.continuousAt.tendsto.comp h.inverseRadius_at_zero).const_mul (-2 : ℝ)
    rw [h.potential_second_tip] at hh
    rw [show (-2 : ℝ) * (1 / 4) = -(1 / 2) by norm_num] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨r, hr, rfl⟩ := h.potential_onto hy
    simp [Function.comp_apply, h.inverseRadius_potential hr, h.slope_scalar hB hr]

/-- Any differentiable extension to negative potential levels has the same normalized tip slope. -/
theorem scalar_deriv_tip {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r)
    (hB0 : B 0 = 1) (hd : DifferentiableAt ℝ B 0) : deriv B 0 = -(1 / 2) :=
  (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((h.scalar_slope_tip hB hB0).derivWithin (uniqueDiffWithinAt_Ici _))

end BryantBlueprint.RadialModel
