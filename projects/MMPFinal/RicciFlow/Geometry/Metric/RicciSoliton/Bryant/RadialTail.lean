/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.RadialTime
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Genuine radial tail equations from a forward Bryant phase curve -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace BryantPhase

/-- The actual radial tail warping function, controlled only beyond its anchor. -/
def radialWarping (C : ℝ) (γ : ℝ → ℝ × ℝ) (r₀ r : ℝ) : ℝ :=
  radialSpeed C γ (radialInverse C γ r₀ r) / (γ (radialInverse C γ r₀ r)).2

/-- The actual radial derivative of the prospective tail potential. -/
def radialPotentialSlope (C : ℝ) (γ : ℝ → ℝ × ℝ) (r₀ r : ℝ) : ℝ :=
  (2 * (γ (radialInverse C γ r₀ r)).1 - 1) / radialSpeed C γ (radialInverse C γ r₀ r)

/-- Actual chain and quotient derivatives give the three tail formulas from
actual phase derivatives and the reciprocal derivative of the radial inverse. -/
private theorem actual_tail_derivatives {X Y q S : ℝ → ℝ} {r : ℝ}
    (hX : HasDerivAt X (2 * X (S r) ^ 3 - X (S r) + Y (S r) ^ 2) (S r))
    (hY : HasDerivAt Y (Y (S r) * (2 * X (S r) ^ 2 - X (S r))) (S r))
    (hq : HasDerivAt q (2 * X (S r) ^ 2 * q (S r)) (S r))
    (hS : HasDerivAt S (1 / q (S r)) r)
    (hqn : q (S r) ≠ 0) (hYn : Y (S r) ≠ 0) :
    HasDerivAt (fun r => q (S r) / Y (S r)) (X (S r) / Y (S r)) r ∧
    HasDerivAt (fun r => X (S r) / Y (S r))
      ((X (S r) ^ 2 - X (S r) + Y (S r) ^ 2) / (Y (S r) * q (S r))) r ∧
    HasDerivAt (fun r => (2 * X (S r) - 1) / q (S r))
      (2 * (X (S r) ^ 2 - X (S r) + Y (S r) ^ 2) / q (S r) ^ 2) r := by
  refine ⟨?_, ?_, ?_⟩
  · convert ((hq.div hY hYn).comp r hS) using 1
    · rfl
    · field_simp [hqn, hYn]
      ring
  · convert ((hX.div hY hYn).comp r hS) using 1
    · rfl
    · field_simp [hqn, hYn]
      ring
  · convert ((((hX.const_mul 2).sub_const 1).div hq hqn).comp r hS) using 1
    · rfl
    · field_simp [hqn, hYn]
      ring


/-- A true forward phase curve gives smooth positive radial warping and the
actual dimension-three steady radial equations throughout the open tail.
The second derivative is the derivative of the actual first derivative,
transferred through a neighborhood identity. No curvature sign or original-tip
gluing is asserted for a generic admissible phase curve. -/
theorem radial_tail_equations {γ : ℝ → ℝ × ℝ} {C L₀ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hC : 0 < C) (hL₀ : L₀ < 1)
    (hL : ∀ t ∈ Ici (0 : ℝ), energy (γ t) ≤ L₀)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (field (γ t)) t)
    (hY : ∀ t ∈ Ici (0 : ℝ), 0 < (γ t).2) (r₀ : ℝ) :
    let S := radialInverse C γ r₀
    let q := radialSpeed C γ
    let W := radialWarping C γ r₀
    let V := radialPotentialSlope C γ r₀
    ContDiffOn ℝ ∞ W (Ioi r₀) ∧ ContDiffOn ℝ ∞ V (Ioi r₀) ∧
    ∀ r ∈ Ioi r₀, 0 < W r ∧
      HasDerivAt W ((γ (S r)).1 / (γ (S r)).2) r ∧
      HasDerivAt (deriv W)
        (((γ (S r)).1 ^ 2 - (γ (S r)).1 + (γ (S r)).2 ^ 2) /
          ((γ (S r)).2 * q (S r))) r ∧
      HasDerivAt V
        (2 * ((γ (S r)).1 ^ 2 - (γ (S r)).1 + (γ (S r)).2 ^ 2) / q (S r) ^ 2) r ∧
      deriv V r = 2 * deriv (deriv W) r / W r ∧
      1 - deriv W r ^ 2 - W r * deriv (deriv W) r + W r * deriv W r * V r = 0 := by
  let S := radialInverse C γ r₀
  let q := radialSpeed C γ
  let W := radialWarping C γ r₀
  let V := radialPotentialSlope C γ r₀
  obtain ⟨hc, hlo, _, _, _, _, _, _, _, hs, hi, _⟩ :=
    radial_coordinate_and_inverse hγ hC hL₀ hL r₀
  have hqpos (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : 0 < q t := hc.trans_le (hlo t ht)
  have hE : ContDiff ℝ ∞ (fun t => energy (γ t)) :=
    contDiff_const.mul ((hγ.fst.pow 2).add (hγ.snd.pow 2))
  have hqs : ContDiffOn ℝ ∞ q (Ioi 0) := by
    apply ((contDiffOn_const.sub hE.contDiffOn).div_const C).sqrt
    intro t ht
    exact ne_of_gt (div_pos (sub_pos.2 ((hL t (Ioi_subset_Ici_self ht)).trans_lt hL₀)) hC)
  have hmap : MapsTo S (Ioi r₀) (Ioi 0) := fun r hr => (hi r hr).1
  have hqcomp : ContDiffOn ℝ ∞ (fun r => q (S r)) (Ioi r₀) := hqs.comp hs hmap
  have hxcomp : ContDiffOn ℝ ∞ (fun r => (γ (S r)).1) (Ioi r₀) :=
    hγ.fst.contDiffOn.comp hs (fun _ _ => mem_univ _)
  have hycomp : ContDiffOn ℝ ∞ (fun r => (γ (S r)).2) (Ioi r₀) :=
    hγ.snd.contDiffOn.comp hs (fun _ _ => mem_univ _)
  have ht (r : ℝ) (hr : r ∈ Ioi r₀) : S r ∈ Ici (0 : ℝ) := Ioi_subset_Ici_self (hi r hr).1
  have hyne (r : ℝ) (hr : r ∈ Ioi r₀) : (γ (S r)).2 ≠ 0 := ne_of_gt (hY _ (ht r hr))
  have hqne (r : ℝ) (hr : r ∈ Ioi r₀) : q (S r) ≠ 0 := ne_of_gt (hqpos _ (ht r hr))
  have hall (r : ℝ) (hr : r ∈ Ioi r₀) := actual_tail_derivatives
    (X := fun t => (γ t).1) (Y := fun t => (γ t).2) (q := q) (S := S)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (hd _ (ht r hr)))
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (hd _ (ht r hr)))
    (hasDerivAt_radialSpeed hC ((hL _ (ht r hr)).trans_lt hL₀) (hd _ (ht r hr)))
    (hi r hr).2.2 (hqne r hr) (hyne r hr)
  refine ⟨hqcomp.div hycomp hyne,
    ((contDiffOn_const.mul hxcomp).sub contDiffOn_const).div hqcomp hqne, ?_⟩
  intro r hr
  obtain ⟨hw, hww, hv⟩ := hall r hr
  change HasDerivAt W _ r at hw
  change HasDerivAt V _ r at hv
  have he : (fun z => (γ (S z)).1 / (γ (S z)).2) =ᶠ[𝓝 r] deriv W := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with z hz
    exact (hall z hz).1.deriv.symm
  have hw2 : HasDerivAt (deriv W)
      (((γ (S r)).1 ^ 2 - (γ (S r)).1 + (γ (S r)).2 ^ 2) /
        ((γ (S r)).2 * q (S r))) r := hww.congr_of_eventuallyEq he.symm
  refine ⟨div_pos (hqpos _ (ht r hr)) (hY _ (ht r hr)), hw, hw2, hv, ?_, ?_⟩
  · rw [hv.deriv, hw2.deriv]
    change 2 * _ / q (S r) ^ 2 = 2 * (_ / ((γ (S r)).2 * q (S r))) /
      (q (S r) / (γ (S r)).2)
    field_simp [hqne r hr, hyne r hr]
  · rw [hw.deriv, hw2.deriv]
    change 1 - ((γ (S r)).1 / (γ (S r)).2) ^ 2 -
      (q (S r) / (γ (S r)).2) * (_ / ((γ (S r)).2 * q (S r))) +
      (q (S r) / (γ (S r)).2) * ((γ (S r)).1 / (γ (S r)).2) *
      ((2 * (γ (S r)).1 - 1) / q (S r)) = 0
    field_simp [hqne r hr, hyne r hr]
    ring

/-- The literal anchored potential on the radial tail. Its anchor must lie in
that open tail for the differential conclusions below. -/
def radialPotential (C : ℝ) (γ : ℝ → ℝ × ℝ) (r₀ a b r : ℝ) : ℝ :=
  b + ∫ u in a..r, radialPotentialSlope C γ r₀ u

/-- The actual slope primitive produces a smooth anchored potential and both
steady radial equations with the genuine first and second derivatives of that
potential and of the warping function. This is a tail construction, before gluing. -/
theorem radial_potential_equations {γ : ℝ → ℝ × ℝ} {C L₀ r₀ a : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hC : 0 < C) (hL₀ : L₀ < 1)
    (hL : ∀ t ∈ Ici (0 : ℝ), energy (γ t) ≤ L₀)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (field (γ t)) t)
    (hY : ∀ t ∈ Ici (0 : ℝ), 0 < (γ t).2) (ha : a ∈ Ioi r₀) (b : ℝ) :
    let W := radialWarping C γ r₀
    let f := radialPotential C γ r₀ a b
    f a = b ∧ ContDiffOn ℝ ∞ f (Ioi r₀) ∧
    ∀ r ∈ Ioi r₀, HasDerivAt f (radialPotentialSlope C γ r₀ r) r ∧
      deriv (deriv f) r = 2 * deriv (deriv W) r / W r ∧
      1 - deriv W r ^ 2 - W r * deriv (deriv W) r + W r * deriv W r * deriv f r = 0 := by
  let W := radialWarping C γ r₀
  let V := radialPotentialSlope C γ r₀
  let f := radialPotential C γ r₀ a b
  obtain ⟨_, hv, heq⟩ := radial_tail_equations hγ hC hL₀ hL hd hY r₀
  have hf (r : ℝ) (hr : r ∈ Ioi r₀) : HasDerivAt f (V r) r :=
    (intervalIntegral.hasDerivAt_primitive_of_continuousOn isOpen_Ioi
      ordConnected_Ioi ha hr hv.continuousOn).const_add b
  have hfs : ContDiffOn ℝ ∞ f (Ioi r₀) :=
    DifferentialGeometry.Analysis.ODE.contDiffOn_infty_of_hasDerivAt
      (v := fun r _ => V r) isOpen_Ioi
      (fun r hr => (hv.contDiffAt (isOpen_Ioi.mem_nhds hr)).comp
        (r, f r) contDiffAt_fst) hf
  refine ⟨by simp [radialPotential], hfs, ?_⟩
  intro r hr
  have he : V =ᶠ[𝓝 r] deriv f := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with z hz
    exact (hf z hz).deriv.symm
  have hdd := ((heq r hr).2.2.2.1.congr_of_eventuallyEq he.symm).deriv
  refine ⟨hf r hr, ?_, ?_⟩
  · rw [hdd, ← (heq r hr).2.2.2.1.deriv]
    exact (heq r hr).2.2.2.2.1
  · rw [(hf r hr).deriv]
    exact (heq r hr).2.2.2.2.2

end BryantPhase
