/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.LocalizedQuadraticQuotient

/-! # Reflected-clock energy variation and localized quotients -/
noncomputable section
open Set Filter
open scoped Topology
namespace MeasureTheory

/-- Clock reflection negates the energy rate and preserves the two-sided localized limit. -/
theorem reflected_quadratic_time_quotient
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (E F : ℝ × X → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ t, F (t, 0) = 0)
    (hbound : ∀ t x y, |F (t, x) - F (t, y)| ≤
      C * (‖x‖ + ‖y‖) * dist x y)
    (c T : ℝ)
    (hFTC : ∀ (a b : ℝ), a ∈ Icc (c - T) c → b ∈ Icc (c - T) c → ∀ x : X,
      E (b, x) - E (a, x) = ∫ r in a..b, F (r, x)) :
    let Er : ℝ × X → ℝ := fun p => E (c - p.1, p.2)
    let Fr : ℝ × X → ℝ := fun p => -F (c - p.1, p.2)
    Measurable Fr ∧ (∀ t, Fr (t, 0) = 0) ∧
      (∀ t x y, |Fr (t, x) - Fr (t, y)| ≤ C * (‖x‖ + ‖y‖) * dist x y) ∧
      (∀ (a b : ℝ), a ∈ Icc 0 T → b ∈ Icc 0 T → ∀ x : X,
        Er (b, x) - Er (a, x) = ∫ r in a..b, Fr (r, x)) ∧
      ∀ (η : ℝ → ℝ), Continuous η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        ∀ u : Lp X 2 (volume : Measure ℝ),
        (∀ᶠ h : ℝ in 𝓝[≠] 0,
          Integrable (fun t => η t * ((Er (t + h, u t) - Er (t, u t)) / h)) volume) ∧
        Tendsto (fun h : ℝ => ∫ t,
          ‖η t * ((Er (t + h, u t) - Er (t, u t)) / h - Fr (t, u t))‖)
          (𝓝[≠] 0) (𝓝 0) := by
  intro Er Fr
  have hFr : Measurable Fr :=
    (hF.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).neg
  have hFr0 (t : ℝ) : Fr (t, 0) = 0 := by simp only [Fr, hzero, neg_zero]
  have hFrb (t : ℝ) (x y : X) :
      |Fr (t, x) - Fr (t, y)| ≤ C * (‖x‖ + ‖y‖) * dist x y := by
    have he : Fr (t, x) - Fr (t, y) = -(F (c - t, x) - F (c - t, y)) := by
      dsimp only [Fr]
      ring
    rw [he, abs_neg]
    exact hbound (c - t) x y
  have hEr (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x : X) :
      Er (b, x) - Er (a, x) = ∫ r in a..b, Fr (r, x) := by
    have ha' : c - a ∈ Icc (c - T) c := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : c - b ∈ Icc (c - T) c := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    dsimp only [Er, Fr]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun r => F (r, x)) c,
      ← intervalIntegral.integral_symm]
    exact hFTC (c - a) (c - b) ha' hb' x
  refine ⟨hFr, hFr0, hFrb, hEr, ?_⟩
  intro η hη hηc hηs u
  exact localized_quadratic_time_quotient Er Fr hFr hC hFr0 hFrb hEr η hη hηc hηs u

end MeasureTheory
