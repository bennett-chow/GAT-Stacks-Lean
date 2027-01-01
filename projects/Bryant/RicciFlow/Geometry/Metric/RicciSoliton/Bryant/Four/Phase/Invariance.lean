/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Phase.System
import RicciFlow.Analysis.ODE.InvariantBox
import RicciFlow.Analysis.ODE.CompactInvariant
import RicciFlow.Analysis.ODE.ScalarComparison
import Mathlib.Algebra.Order.Monoid.Prod

/-! # Global forward continuation in radial distance

A rectangle for the warping slope and inverse radius bounds the physical
phase flow. The derivative of its first component propagates strict
concavity of the warping function.
-/

noncomputable section
open Set
open scoped ContDiff
namespace BryantFour.Phase

private theorem field_mem_posTangentConeAt_rectangle {H c : ℝ} (hH : 0 < H)
    {u : ℝ × ℝ} (hu : u ∈ Icc (0, 0) (1, c)) :
    field H u ∈ posTangentConeAt (Icc (0, 0) (1, c)) u := by
  apply ODEInvariant.mem_posTangentConeAt_Icc_prod hu
  · intro h
    change u.1 = 0 at h
    simpa [field, h] using hu.1.2
  · intro h
    change u.1 = 1 at h
    have hs := drift_sq hH 1 u.2
    have hd := drift_pos hH 1 u.2
    have hl : 3 * u.2 < drift H 1 u.2 := by
      nlinarith [sq_nonneg (3 * u.2 - drift H 1 u.2)]
    dsimp [field]
    rw [h]
    linarith
  · intro h
    change u.2 = 0 at h
    simp [field, h]
  · intro _
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1.1) (sq_nonneg _)

/-- Every strictly concave positive seed extends for all forward distances.
The first two coordinates are the warping slope and the reciprocal warping
radius. The equation holds also at zero for the given smooth extension. -/
theorem exists_forward_curve {H : ℝ} (hH : 0 < H) {u : ℝ × ℝ}
    (hp : 0 < u.1) (hpl : u.1 < 1) (hw : 0 < u.2) (hP : (field H u).1 < 0) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = u ∧ ContDiff ℝ ∞ γ ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt γ (field H (γ t)) t ∧ 0 < (γ t).1 ∧ (γ t).1 ≤ 1 ∧
        0 < (γ t).2 ∧ (field H (γ t)).1 < 0 := by
  obtain ⟨γ, hγ0, hγsmooth, hγ⟩ := ODEInvariant.exists_forward_curve_in_compact
    (contDiff_field hH ∞) (K := Icc ((0, 0) : ℝ × ℝ) (1, u.2)) isCompact_Icc
    (convex_Icc _ _) (fun _ hq => field_mem_posTangentConeAt_rectangle hH hq)
    (p := u) ⟨⟨hp.le, hw.le⟩, hpl.le, le_rfl⟩
  let p : ℝ → ℝ := fun t => (γ t).1
  let w : ℝ → ℝ := fun t => (γ t).2
  let D : ℝ → ℝ := fun t => drift H (p t) (w t)
  let P : ℝ → ℝ := fun t => (field H (γ t)).1
  have hpc : Continuous p := hγsmooth.continuous.fst
  have hwc : Continuous w := hγsmooth.continuous.snd
  have hDc : Continuous D := (contDiff_drift hH ∞).continuous.comp hγsmooth.continuous
  have hPc : Continuous P := ((contDiff_field hH ∞).continuous.comp hγsmooth.continuous).fst
  have hpd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt p (field H (p t, w t)).1 t := by
    simpa [p, w, Function.comp_def] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
  have hwd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt w (field H (p t, w t)).2 t := by
    simpa [p, w, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
  have hp_pos := ODEComparison.pos_on_Ici_of_hasDerivAt_ge_mul (u := p) (a := fun t => -D t)
    hDc.neg hpc.continuousOn (by simpa [p, hγ0] using hp)
    (fun t ht => hpd t ht.le) (by
      intro t ht
      have hwn : 0 ≤ w t := (hγ t ht.le).1.1.2
      change -D t * p t ≤ (2 + p t ^ 2) * w t - D t * p t
      linarith [mul_nonneg (show 0 ≤ 2 + p t ^ 2 by positivity) hwn])
  have hw_pos := ODEComparison.pos_on_Ici_of_hasDerivAt_ge_mul (u := w)
    (a := fun t => -p t * w t) (hpc.neg.mul hwc) hwc.continuousOn
    (by simpa [w, hγ0] using hw) (fun t ht => hwd t ht.le) (by
      intro t _
      change -p t * w t * w t ≤ -p t * w t ^ 2
      rw [pow_two, mul_assoc])
  have hneg := ODEComparison.pos_on_Ici_of_hasDerivAt_ge_mul (u := fun t => -P t)
    (a := fun t => 2 * p t * w t - D t)
    (((continuous_const.mul hpc).mul hwc).sub hDc) hPc.neg.continuousOn
    (by simpa [P, hγ0] using neg_pos.mpr hP)
    (fun t ht => (hasDerivAt_field_fst hH (hpd t ht.le) (hwd t ht.le)).neg) (by
      intro t ht
      have hpt := hp_pos t (Ioi_subset_Ici_self ht)
      have hpt' : p t ≤ 1 := (hγ t ht.le).1.2.1
      have hs : 0 ≤ 1 - p t ^ 2 := by nlinarith [mul_self_le_mul_self hpt.le hpt']
      have hforce : 0 ≤ 2 * p t * (1 - p t ^ 2) * w t ^ 2 :=
        mul_nonneg (mul_nonneg (by positivity) hs) (sq_nonneg _)
      change (2 * p t * w t - D t) * (-P t) ≤
        -((2 * p t * w t - D t) * P t - 2 * p t * (1 - p t ^ 2) * w t ^ 2)
      linarith)
  exact ⟨γ, hγ0, hγsmooth, fun t ht => ⟨(hγ t ht).2, hp_pos t ht,
    (hγ t ht).1.2.1, hw_pos t ht, neg_pos.mp (hneg t ht)⟩⟩

end BryantFour.Phase
