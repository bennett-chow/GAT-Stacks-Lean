/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelActionAcrossChartChanges
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalRadiusTime

/-! # Persistence of a positive radius under a change of physical clock chart -/
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A common local time modulus propagates across arbitrary changes of chart on
a compact segment, with the original constant and either order of the endpoints. -/
theorem clock_modulus_of_local_comparisons (f : ℝ → ℝ) (L : ℝ) (a b : ℝ)
    (near : ∀ t ∈ uIcc a b, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ x ∈ uIcc a b ∩ U, ∀ y ∈ uIcc a b ∩ U, |f x - f y| ≤ L * |x - y|) :
    |f a - f b| ≤ L * |a - b| := by
  have oriented (s t : ℝ) (le : s ≤ t) (seg : Icc s t = uIcc a b) :
      |f t - f s| ≤ L * (t-s) := by
    have pair (e : ℝ) (sgn : e = 1 ∨ e = -1) :
        e * f s + L*s ≤ e * f t + L*t := by
      apply closedAction_le_of_local_band_comparisons (fun r => e*f r + L*r) le
      intro r hr
      obtain ⟨U,op,atR,law⟩ := near r (seg ▸ hr)
      refine ⟨U,op,atR,?_⟩
      intro x hx y hy xy
      have bound := abs_le.mp (law y ⟨seg ▸ hy.1,hy.2⟩ x ⟨seg ▸ hx.1,hx.2⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr xy)] at bound
      rcases sgn with rfl | rfl <;> dsimp only <;> linarith [bound.1,bound.2]
    exact abs_le.mpr ⟨by linarith [pair 1 (Or.inl rfl)],
      by linarith [pair (-1) (Or.inr rfl)]⟩
  rcases le_total a b with h | h
  · rw [abs_sub_comm (f a),abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr h)]
    exact oriented a b h (uIcc_of_le h).symm
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact oriented b a h (uIcc_of_ge h).symm

/-- If the capped phase starts on its upper plateau, a short clock path with
the dimensional phase modulus keeps the transported original radius above r. -/
theorem transported_radius_gt_of_clock_phase_modulus (R : ℝ → ℝ≥0∞) {r : ℝ} (rp : 0 < r)
    (C s t : ℝ) (start : ENNReal.ofReal (2 * r) ≤ R s) (short : C * |s - t| < 1)
    (law : |characteristicRadiusPhase r (R s) - characteristicRadiusPhase r (R t)| ≤
      C * |s - t|) : ENNReal.ofReal r < R t := by
  by_contra! low
  have small := characteristicRadiusPhase_nonpos_of_radius_le rp low
  rw [characteristicRadiusPhase_eq_one_of_radius_ge rp start] at law
  have upper := (abs_le.mp law).2
  linarith

end RicciFlow.VolumeDichotomy
