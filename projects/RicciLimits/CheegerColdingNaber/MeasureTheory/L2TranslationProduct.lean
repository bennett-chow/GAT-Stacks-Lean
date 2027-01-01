/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ClosedBallExt
import CheegerColdingNaber.MeasureTheory.TranslationProduct
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! The metric product is canonical WithLp2, not the maximum product metric.
Closed-ball determination gives translation invariance, then Haar uniqueness
gives the product identity. The geometric translated-ball equality remains an
explicit input, as required by CC I Proposition1.35 pp419–420. -/

noncomputable section
namespace MeasureTheory.Measure
open Set Metric WithLp
open scoped ENNReal
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Translation-invariant closed-ball masses in the Euclidean metric product
give an actual Lebesgue product measure under the canonical underlying equivalence. -/
theorem l2Product_eq_volume_prod_of_translated_closedBall
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (μ : Measure (WithLp 2 (ℝ × Y))) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hball : ∀ t : ℝ, ∀ x : WithLp 2 (ℝ × Y), ∀ r : ℝ, 0 < r →
      μ (closedBall (toLp 2 (x.fst + t, x.snd)) r) = μ (closedBall x r)) :
    ∃ ν : Measure Y, μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod ν := by
  let h := homeomorphProd (2 : ℝ≥0∞) ℝ Y
  let ρ : Measure (ℝ × Y) := μ.map h
  let : IsFiniteMeasureOnCompacts ρ := IsFiniteMeasureOnCompacts.map μ h
  have hinv (t : ℝ) : ρ.map (fun x : ℝ × Y => (t + x.1, x.2)) = ρ := by
    let e : WithLp 2 (ℝ × Y) ≃ᵢ WithLp 2 (ℝ × Y) :=
      (IsometryEquiv.vaddConst t).withLpProdCongr 2 (IsometryEquiv.refl Y)
    have he : μ.map e = μ := map_isometryEquiv_eq_of_closedBall μ e (by
      intro x r hr
      exact hball t x r hr)
    change (μ.map h).map (fun x : ℝ × Y => (t + x.1, x.2)) = μ.map h
    rw [Measure.map_map (by fun_prop) h.continuous.measurable]
    have hc : (fun x : ℝ × Y => (t + x.1, x.2)) ∘ h = h ∘ e := by
      funext x
      change (t + x.fst, x.snd) = (x.fst + t, x.snd)
      rw [add_comm t]
    rw [hc, ← Measure.map_map h.continuous.measurable e.continuous.measurable, he]
  exact ⟨_, eq_volume_prod_of_translation_invariant ρ hinv⟩
end MeasureTheory.Measure
