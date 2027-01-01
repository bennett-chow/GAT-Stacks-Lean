/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.GaussianBootstrapAlgebra
import RicciFlow.Bamler.Kernel.GaussianProductToPoint

/-!
# Constants for simultaneous Gaussian improvement

The product improvement factor absorbs the actual center-witness loss
uniformly over every scalar-time product bounded below by `-κ`.
Composing this factor with the numerical bootstrap threshold gives a
continuous threshold depending only on dimension, slack, trial width
and scalar deficit. No kernel or geometric seed is chosen here.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The product improvement factor leaves enough coefficient budget to
recover a single-center bound with half of the available width slack. -/
def gaussianImprovementFactor (n : ℕ) (ε κ : ℝ) : ℝ :=
  min (1 / 2) (1 / (2 * gaussianProductToPointCoefficient n (-κ) (ε / 2)))

/-- The factor is positive, at most one half, and absorbs the worst
permitted center-witness coefficient. -/
theorem gaussianImprovementFactor_bounds (n : ℕ) (ε κ : ℝ) :
    0 < gaussianImprovementFactor n ε κ ∧
      gaussianImprovementFactor n ε κ ≤ 1 / 2 ∧
      gaussianImprovementFactor n ε κ *
        gaussianProductToPointCoefficient n (-κ) (ε / 2) ≤ 1 / 2 := by
  have hJ := gaussianProductToPointCoefficient_pos n (-κ) (ε / 2)
  have hp : 0 < gaussianImprovementFactor n ε κ :=
    lt_min (by norm_num) (div_pos one_pos (mul_pos (by norm_num) hJ))
  have hm : gaussianImprovementFactor n ε κ ≤ 1 / 2 := min_le_left _ _
  have hj := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hJ)).mp
    (show gaussianImprovementFactor n ε κ ≤
      1 / (2 * gaussianProductToPointCoefficient n (-κ) (ε / 2)) from min_le_right _ _)
  exact ⟨hp, hm, by nlinarith only [hj]⟩

/-- The same factor controls every scalar-time value above the selected
lower bound; the coefficient cannot increase when that value increases. -/
theorem gaussianImprovementFactor_mul_coefficient_le
    (n : ℕ) (ε : ℝ) {κ u : ℝ} (hu : -κ ≤ u) :
    gaussianImprovementFactor n ε κ *
      gaussianProductToPointCoefficient n u (ε / 2) ≤ 1 / 2 := by
  have h := gaussianImprovementFactor_bounds n ε κ
  exact (mul_le_mul_of_nonneg_left
    (antitone_gaussianProductToPointCoefficient n (ε / 2) hu) h.1.le).trans h.2.2

/-- The chosen factor is jointly continuous in positive slack and the
scalar deficit. The scalar argument itself may have either sign. -/
theorem continuousAt_gaussianImprovementFactor
    (n : ℕ) {ε κ : ℝ} (hε : 0 < ε) :
    ContinuousAt (fun p : ℝ × ℝ => gaussianImprovementFactor n p.1 p.2) (ε, κ) := by
  have hmap : ContinuousAt (fun p : ℝ × ℝ => (-p.2, p.1 / 2)) (ε, κ) := by
    exact continuousAt_snd.neg.prodMk (continuousAt_fst.div_const 2)
  have hJ : ContinuousAt
      (fun p : ℝ × ℝ => gaussianProductToPointCoefficient n (-p.2) (p.1 / 2))
      (ε, κ) :=
    ContinuousAt.comp
      (f := fun p : ℝ × ℝ => (-p.2, p.1 / 2))
      (g := fun p : ℝ × ℝ => gaussianProductToPointCoefficient n p.1 p.2)
      (continuousAt_gaussianProductToPointCoefficient n
        (u := -κ) (ε := ε / 2) (by positivity)) hmap
  have hden : ContinuousAt
      (fun p : ℝ × ℝ => 2 * gaussianProductToPointCoefficient n (-p.2) (p.1 / 2))
      (ε, κ) := continuousAt_const.mul hJ
  have hrecip : ContinuousAt
      (fun p : ℝ × ℝ => 1 / (2 * gaussianProductToPointCoefficient n (-p.2) (p.1 / 2)))
      (ε, κ) :=
    continuousAt_const.div hden
      (mul_pos (by norm_num) (gaussianProductToPointCoefficient_pos n (-κ) (ε / 2))).ne'
  unfold gaussianImprovementFactor
  exact continuousAt_const.min hrecip

/-- The threshold used for simultaneous product and single-center
improvement. It contains no point, metric, time gap or geometric seed. -/
def gaussianImprovementThreshold (n : ℕ) (ε Q κ : ℝ) : ℝ :=
  gaussianProductThreshold n ε Q κ (gaussianImprovementFactor n ε κ)

/-- The simultaneous improvement threshold exceeds one. -/
theorem one_lt_gaussianImprovementThreshold {n : ℕ} {ε Q κ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) :
    1 < gaussianImprovementThreshold n ε Q κ :=
  one_lt_gaussianProductThreshold hn hκ (gaussianImprovementFactor_bounds n ε κ).1

/-- The simultaneous threshold is continuous on the full natural
parameter domain, including scalar deficit zero. -/
theorem continuousOn_gaussianImprovementThreshold {n : ℕ} (hn : 0 < n) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => gaussianImprovementThreshold n p.1 p.2.1 p.2.2)
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2} := by
  let Ω : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2}
  let f := fun p : ℝ × ℝ × ℝ =>
    (p.1, p.2.1, p.2.2, gaussianImprovementFactor n p.1 p.2.2)
  have hf : ContinuousOn f Ω := by
    intro p hp
    have hmap : ContinuousAt (fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) p := by
      exact continuousAt_fst.prodMk continuousAt_snd.snd
    have hα : ContinuousWithinAt
        (fun q : ℝ × ℝ × ℝ => gaussianImprovementFactor n q.1 q.2.2) Ω p :=
      ((continuousAt_gaussianImprovementFactor n (ε := p.1) (κ := p.2.2) hp.1).comp
        (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) hmap).continuousWithinAt
    change ContinuousWithinAt
      (fun q : ℝ × ℝ × ℝ =>
        (q.1, q.2.1, q.2.2, gaussianImprovementFactor n q.1 q.2.2)) Ω p
    exact continuousWithinAt_fst.prodMk
      (continuousWithinAt_snd.fst.prodMk (continuousWithinAt_snd.snd.prodMk hα))
  have hmaps : MapsTo f Ω
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 < p.2.2.2} := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2, (gaussianImprovementFactor_bounds n p.1 p.2.2).1⟩
  change ContinuousOn
    (fun p : ℝ × ℝ × ℝ =>
      gaussianProductThreshold n p.1 p.2.1 p.2.2 (gaussianImprovementFactor n p.1 p.2.2)) Ω
  exact (continuousOn_gaussianProductThreshold hn).comp (f := f) hf hmaps

end RicciFlow.Bamler.HeatKernelBootstrap
