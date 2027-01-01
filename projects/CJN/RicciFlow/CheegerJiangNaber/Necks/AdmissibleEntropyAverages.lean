/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.DyadicEntropyAverages
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The source admissible-scale sum and its comparison with the truncated sum. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The original entropy ball average, retained only at admissible center scales.
Extending the radius off the centers only gives an ambient measurable function;
all geometric conclusions use the actual packing measure, supported on centers. -/
def admissibleBallAverage (N : NeckGeometry n k δ η p) (W : ℝ → X → ℝ)
    (s : ℝ) (x : X) : ℝ≥0∞ := by
  classical
  exact if (N.extendedRadius x : ℝ) ≤ s then
    (neckPackingMeasure k N.centers N.radius (ball x s))⁻¹ *
      ∫⁻ y in ball x s, ENNReal.ofReal |W (s ^ 2 / 2) y - W (2 * s ^ 2) y|
        ∂neckPackingMeasure k N.centers N.radius
  else 0

/-- The exact source sum over dyadic scales r_x <= 2^(-i) <= 2^(-5). -/
def admissibleDyadicEnergy (N : NeckGeometry n k δ η p) (W : ℝ → X → ℝ)
    (x : X) : ℝ≥0∞ := ∑' j : ℕ, N.admissibleBallAverage W (dyadicScale (5 + j)) x

theorem measurable_admissibleBallAverage (N : NeckGeometry n k δ η p)
    [SFinite (neckPackingMeasure k N.centers N.radius)]
    {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W)) (s : ℝ) :
    Measurable (N.admissibleBallAverage W s) := by
  classical
  have hslice (t : ℝ) : Measurable (W t) := hW.comp (measurable_const.prodMk measurable_id)
  have hF := ((hslice (s ^ 2 / 2)).sub (hslice (2 * s ^ 2))).abs.ennreal_ofReal
  have hmass := (measurable_measure_openBall (neckPackingMeasure k N.centers N.radius) s).inv
  have havg := hmass.mul (measurable_lintegral_openBall
    (neckPackingMeasure k N.centers N.radius) hF s)
  exact havg.ite (measurableSet_le
    (NNReal.continuous_coe.measurable.comp N.measurable_extendedRadius) measurable_const)
      measurable_const

theorem measurable_admissibleDyadicEnergy (N : NeckGeometry n k δ η p)
    [SFinite (neckPackingMeasure k N.centers N.radius)]
    {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W)) :
    Measurable (N.admissibleDyadicEnergy W) := by
  exact Measurable.tsum (fun j => N.measurable_admissibleBallAverage hW (dyadicScale (5 + j)))

/-- On admissible scales the original and truncated ball averages agree.
Outside those scales the original summand is zero. The identity is needed
only almost everywhere for the actual packing measure, including its atoms. -/
theorem admissibleBallAverage_le_truncatedBallAverage (N : NeckGeometry n k δ η p)
    (W : ℝ → X → ℝ) (hδ : δ ≤ 1 / 4) (x : N.centers) (s : ℝ) :
    N.admissibleBallAverage W s (x : X) ≤ N.truncatedBallAverage W s (x : X) := by
  classical
  by_cases hxs : (N.radius x : ℝ) ≤ s
  · simp only [admissibleBallAverage, N.extendedRadius_center, ite_eq_left hxs,
      truncatedBallAverage]
    apply le_of_eq
    apply congrArg (fun q : ℝ≥0∞ =>
      (neckPackingMeasure k N.centers N.radius (ball (x : X) s))⁻¹ * q)
    apply lintegral_congr_ae
    have hc := (ae_restrict_of_ae N.ae_mem_centers_packingMeasure :
      ∀ᵐ y ∂(neckPackingMeasure k N.centers N.radius).restrict (ball (x : X) s), y ∈ N.centers)
    filter_upwards [hc, ae_restrict_mem isOpen_ball.measurableSet] with y hy hyball
    have hxy : dist (x : X) y ≤ s := by
      simpa only [mem_ball, dist_comm] using (show dist y (x : X) ≤ s from hyball.le)
    exact congrArg ENNReal.ofReal
      (N.truncated_difference_eq_of_near_admissible W hδ x ⟨y, hy⟩ hxs hxy).symm
  · simp only [admissibleBallAverage, N.extendedRadius_center, ite_eq_right hxs, zero_le]

/-- The original source energy is bounded by the full truncated dyadic sum. -/
theorem admissibleDyadicEnergy_le_truncated_sum (N : NeckGeometry n k δ η p)
    (W : ℝ → X → ℝ) (hδ : δ ≤ 1 / 4) (x : N.centers) :
    N.admissibleDyadicEnergy W (x : X) ≤
      ∑' j : ℕ, N.truncatedBallAverage W (dyadicScale (5 + j)) (x : X) :=
  ENNReal.tsum_le_tsum (fun j =>
    N.admissibleBallAverage_le_truncatedBallAverage W hδ x (dyadicScale (5 + j)))

/-- The pointwise source-scale comparison passes through the actual outer
packing average without any assumption that sphere boundaries have zero mass. -/
theorem average_admissibleDyadicEnergy_le_truncated_sum (N : NeckGeometry n k δ η p)
    (W : ℝ → X → ℝ) (hδ : δ ≤ 1 / 4) :
    (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
      (∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy W x
        ∂neckPackingMeasure k N.centers N.radius) ≤
    (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
      (∫⁻ x in N.centers ∩ ball p (15 / 8),
        ∑' j : ℕ, N.truncatedBallAverage W (dyadicScale (5 + j)) x
          ∂neckPackingMeasure k N.centers N.radius) := by
  apply mul_le_mul' le_rfl
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae N.ae_mem_centers_packingMeasure] with x hx
  exact N.admissibleDyadicEnergy_le_truncated_sum W hδ ⟨x, hx⟩

end CheegerJiangNaber.NeckGeometry
