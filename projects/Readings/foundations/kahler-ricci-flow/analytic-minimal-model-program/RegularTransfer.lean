/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionRatio
import RicciFlow.Analysis.Elliptic.ExceptionalNull
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! # Transport the two smooth measures to regular coordinates -/

open Filter Real Set

namespace MeasureTheory

variable {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
  {κ : X → W} {q : W → Y} {η : X → Y} {τ σ : Measure X}
  {V : Measure W} {r : X → ℝ} {f : W → ℝ}

/-- Pull a density back along the regular lift. The formula for V
already expresses nullity of the exceptional set. -/
theorem transfer_regular_volume (mk : Measurable κ) (mr : Measurable r) (pr : ∀ x, 0 < r x)
    (vol : V = (τ.withDensity (fun x => ENNReal.ofReal (r x))).map κ) (mf : Measurable f) :
    V.withDensity (fun y => ENNReal.ofReal (f y)) =
      (τ.withDensity (fun x => ENNReal.ofReal (r x * f (κ x)))).map κ := by
  rw [vol]
  exact (weighted_ratio_map mk mr mf (Eventually.of_forall pr)
    (Eventually.of_forall fun x => (mul_div_cancel_left₀ (f (κ x)) (pr x).ne').symm)).symm

/-- The measure on the regular locus is determined by the pushforward
identity downstairs. Only the inclusion η must be an embedding. -/
theorem recover_regular_volume (mk : Measurable κ) (mq : Measurable q)
    (inc : MeasurableEmbedding η) (over : ∀ x, q (κ x) = η x)
    (mr : Measurable r) (pr : ∀ x, 0 < r x)
    (vol : V = (τ.withDensity (fun x => ENNReal.ofReal (r x))).map κ) (mf : Measurable f)
    (eq : σ.map η = (V.withDensity (fun y => ENNReal.ofReal (f y))).map q) :
    σ = τ.withDensity (fun x => ENNReal.ofReal (r x * f (κ x))) := by
  rw [transfer_regular_volume mk mr pr vol mf, Measure.map_map mq mk,
    show q ∘ κ = η from funext over] at eq
  exact inc.map_injective eq

/-- Equality of finite weighted measures determines a continuous
positive density everywhere when the base measure has full support. -/
theorem continuous_density_unique [TopologicalSpace X] [OpensMeasurableSpace X]
    [τ.IsOpenPosMeasure] {u v : X → ℝ} (cu : Continuous u) (cv : Continuous v)
    (pu : ∀ x, 0 < u x) (pv : ∀ x, 0 < v x)
    (fin : (τ.withDensity (fun x => ENNReal.ofReal (u x))) univ ≠ ⊤)
    (eq : τ.withDensity (fun x => ENNReal.ofReal (u x)) =
      τ.withDensity (fun x => ENNReal.ofReal (v x))) : u = v := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at fin
  have ae := (withDensity_eq_iff cu.measurable.ennreal_ofReal.aemeasurable
    cv.measurable.ennreal_ofReal.aemeasurable fin).mp eq
  apply (Continuous.ae_eq_iff_eq τ cu cv).mp
  filter_upwards [ae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (pu x).le (pv x).le).mp hx

end MeasureTheory
