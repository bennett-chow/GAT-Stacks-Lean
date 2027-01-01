/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.DistanceEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Phase.System
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Identifying the physical phase orbit of a smooth positive Bryant cap

On a positive distance interval the two steady equations determine a single
Hamilton constant. Strict concavity and the sign of the potential select the
positive square root in the autonomous equation.
-/

noncomputable section
open Set
open scoped ContDiff
namespace BryantFour.Phase

/-- A classical local soliton in distance coordinates supplies its own positive
Hamilton scale and is a solution of the physical phase field at that scale. -/
theorem exists_energy_of_distance {b F : ℝ → ℝ} {e : ℝ} (he : 0 < e)
    (hb : ContDiffOn ℝ ∞ b (Ioo 0 e)) (hF : ContDiffOn ℝ ∞ F (Ioo 0 e))
    (hs : ∀ r ∈ Ioo 0 e, 0 < b r ∧ 0 < deriv b r ∧ deriv b r < 1 ∧
      deriv (deriv b) r < 0 ∧ deriv F r < 0)
    (heq : ∀ r ∈ Ioo 0 e,
      deriv (deriv F) r = 3 * deriv (deriv b) r / b r ∧
      deriv F r * b r * deriv b r = b r * deriv (deriv b) r - 2 * (1 - deriv b r ^ 2)) :
    ∃ H > 0, ∀ r ∈ Ioo 0 e,
      let u := fun x => (deriv b x, 1 / b x)
      deriv F r = 3 * (u r).1 * (u r).2 - drift H (u r).1 (u r).2 ∧
      HasDerivAt u (field H (u r)) r ∧ (field H (u r)).1 = deriv (deriv b) r ∧
      H - deriv F r ^ 2 = -(deriv (deriv F) r + 3 * deriv F r * deriv b r / b r) := by
  let p := deriv b
  let w := fun x => 1 / b x
  let v := deriv F
  let a := deriv p
  have hacc (r : ℝ) (hr : r ∈ Ioo 0 e) :
      a r = 2 * (1 - p r ^ 2) * w r + v r * p r := by
    obtain ⟨_, ht⟩ := heq r hr
    dsimp [a, p, w, v]
    field_simp [(hs r hr).1.ne']
    linarith
  have hp (r : ℝ) (hr : r ∈ Ioo 0 e) : HasDerivAt p (a r) r :=
    (((hb.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt
  have hw (r : ℝ) (hr : r ∈ Ioo 0 e) : HasDerivAt w (-p r * w r ^ 2) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).div
      (((hb.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt)
      (hs r hr).1.ne'
    convert h using 1
    dsimp [p, w]
    ring
  have hv (r : ℝ) (hr : r ∈ Ioo 0 e) : HasDerivAt v (3 * a r * w r) r := by
    have h := (((hF.deriv_of_isOpen (m := ∞) isOpen_Ioo (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    convert h using 1
    rw [(heq r hr).1]
    dsimp [p, a, w]
    ring
  have hE (r : ℝ) (hr : r ∈ Ioo 0 e) :
      HasDerivAt (fun x => physicalEnergy (p x) (w x) (v x)) 0 r := by
    apply hasDerivAt_physicalEnergy
    · exact (hacc r hr) ▸ hp r hr
    · exact hw r hr
    · exact (hacc r hr) ▸ hv r hr
  let q := e / 2
  have hq : q ∈ Ioo 0 e := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  let H := physicalEnergy (p q) (w q) (v q)
  have hconst (r : ℝ) (hr : r ∈ Ioo 0 e) : physicalEnergy (p r) (w r) (v r) = H :=
    physicalEnergy_constant isOpen_Ioo isPreconnected_Ioo hE hq hr
  have hpos : 0 < H := by
    change 0 < physicalEnergy (p q) (w q) (v q)
    rw [physicalEnergy_eq_trace _ _ _ _ (hacc q hq)]
    obtain ⟨hbq, hpq, _, haq, hvq⟩ := hs q hq
    have hwq : 0 < w q := one_div_pos.mpr hbq
    have h1 : a q * w q < 0 := mul_neg_of_neg_of_pos haq hwq
    have h2 : v q * p q * w q < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hvq hpq) hwq
    nlinarith [sq_nonneg (v q)]
  refine ⟨H, hpos, ?_⟩
  intro r hr
  obtain ⟨hbr, hpr, _, _, hvr⟩ := hs r hr
  have hwr : 0 < w r := one_div_pos.mpr hbr
  have hD : drift H (p r) (w r) = 3 * p r * w r - v r := by
    have hzero : 0 < 3 * p r * w r - v r := by
      change 0 < p r at hpr
      change v r < 0 at hvr
      linarith [mul_pos (mul_pos (show (0 : ℝ) < 3 by norm_num) hpr) hwr]
    have he' := hconst r hr
    dsimp only [physicalEnergy] at he'
    unfold drift
    rw [show H + (3 * p r ^ 2 + 6) * w r ^ 2 = (3 * p r * w r - v r) ^ 2 by linarith,
      Real.sqrt_sq hzero.le]
  have hfst : (field H (p r, w r)).1 = a r := by
    dsimp [field]
    rw [hD, hacc r hr]
    ring
  refine ⟨?_, ?_, hfst, ?_⟩
  · change v r = 3 * p r * w r - drift H (p r) (w r)
    rw [hD]
    ring
  · exact (hfst.symm ▸ hp r hr).prodMk (hw r hr)
  · rw [← hconst r hr, physicalEnergy_eq_trace _ _ _ _ (hacc r hr), (heq r hr).1]
    dsimp [p, a, v, w]
    ring

end BryantFour.Phase
