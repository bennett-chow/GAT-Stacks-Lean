/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.QuadraticSuperposition
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Measure

/-! # Coefficient translations and averaged quadratic corrections -/
noncomputable section
open Filter
open scoped Topology ENNReal
namespace MeasureTheory

private def shift {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}
    (h : ℝ) (u : Lp X p (volume : Measure ℝ)) : Lp X p (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun t => t + h) (measurePreserving_add_right volume h) u

private lemma continuous_shift {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Continuous (fun z : ℝ × Lp X p (volume : Measure ℝ) => shift z.1 z.2) := by
  let g : C(ℝ, C(ℝ, ℝ)) := (ContinuousMap.mk (fun p : ℝ × ℝ => p.2 + p.1)
    (continuous_snd.add continuous_fst)).curry
  exact continuous_snd.compMeasurePreservingLp (g.continuous.comp continuous_fst)
    (fun z => measurePreserving_add_right volume z.1) hp

private lemma shift_ae {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}
    (h : ℝ) (u : Lp X p (volume : Measure ℝ)) :
    shift h u =ᵐ[volume] fun t => u (t + h) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume h)

/-- Measurable coefficient shifts are jointly continuous in L1 and have two-sided average limits. -/
theorem exists_unique_shifted_quadratic_superposition
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (F : ℝ × X → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (hzero : ∀ t, F (t, 0) = 0)
    (hbound : ∀ t x y, |F (t, x) - F (t, y)| ≤
      C * (‖x‖ + ‖y‖) * dist x y) :
    ∃! Q : ℝ × Lp X 2 (volume : Measure ℝ) → Lp ℝ 1 (volume : Measure ℝ),
      Continuous Q ∧
      (∀ h u, Q (h, u) =ᵐ[volume] fun t => F (t + h, u t)) ∧
      (∀ h u v, dist (Q (h, u)) (Q (h, v)) ≤
        C * (‖u‖ + ‖v‖) * dist u v) ∧
      ∀ u, Tendsto (fun h : ℝ => h⁻¹ • ∫ r in (0 : ℝ)..h, Q (r, u))
        (𝓝[≠] 0) (𝓝 (Q (0, u))) := by
  obtain ⟨R, ⟨hRa, hRb, hRc⟩, _hRu⟩ :=
    exists_unique_quadratic_superposition volume F hF hC hzero hbound
  let Q : ℝ × Lp X 2 (volume : Measure ℝ) → Lp ℝ 1 (volume : Measure ℝ) :=
    fun p => shift p.1 (R (shift (-p.1) p.2))
  have hQc : Continuous Q :=
    (continuous_shift (p := 1) (by norm_num)).comp
      (continuous_fst.prodMk (hRc.comp
        ((continuous_shift (p := 2) (by norm_num)).comp
          (continuous_fst.neg.prodMk continuous_snd))))
  have hQa (h : ℝ) (u : Lp X 2 (volume : Measure ℝ)) :
      Q (h, u) =ᵐ[volume] fun t => F (t + h, u t) := by
    have hr := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (hRa (shift (-h) u))
    have hu := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      (shift_ae (-h) u)
    filter_upwards [shift_ae h (R (shift (-h) u)), hr, hu] with t hq hr hu
    change R (shift (-h) u) (t + h) = F (t + h, shift (-h) u (t + h)) at hr
    change shift (-h) u (t + h) = u ((t + h) + -h) at hu
    rw [show Q (h, u) t = R (shift (-h) u) (t + h) from hq, hr, hu]
    simp only [add_neg_cancel_right]
  have hQb (h : ℝ) (u v : Lp X 2 (volume : Measure ℝ)) :
      dist (Q (h, u)) (Q (h, v)) ≤ C * (‖u‖ + ‖v‖) * dist u v := by
    have hs₁ := Lp.isometry_compMeasurePreserving (E := ℝ) (p := 1)
      (measurePreserving_add_right volume h)
    have hs₂ := Lp.isometry_compMeasurePreserving (E := X) (p := 2)
      (measurePreserving_add_right volume (-h))
    change Isometry (shift h : Lp ℝ 1 (volume : Measure ℝ) → _) at hs₁
    change Isometry (shift (-h) : Lp X 2 (volume : Measure ℝ) → _) at hs₂
    change dist (shift h (R (shift (-h) u))) (shift h (R (shift (-h) v))) ≤ _
    rw [hs₁.dist_eq]
    have hb := hRb (shift (-h) u) (shift (-h) v)
    rw [hs₂.dist_eq] at hb
    simpa only [shift, Lp.norm_compMeasurePreserving] using hb
  have hQaAvg (u : Lp X 2 (volume : Measure ℝ)) :
      Tendsto (fun h : ℝ => h⁻¹ • ∫ r in (0 : ℝ)..h, Q (r, u))
        (𝓝[≠] 0) (𝓝 (Q (0, u))) := by
    have hc : Continuous (fun r : ℝ => Q (r, u)) :=
      hQc.comp (continuous_id.prodMk continuous_const)
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 0) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa only [zero_add, intervalIntegral.integral_same, sub_zero] using hd.tendsto_slope_zero
  refine ⟨Q, ⟨hQc, hQa, hQb, hQaAvg⟩, ?_⟩
  intro S hS
  funext p
  exact Lp.ext ((hS.2.1 p.1 p.2).trans (hQa p.1 p.2).symm)

end MeasureTheory
