/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.AdmissibleEntropyAverages
import RicciFlow.CheegerJiangNaber.Necks.NormalizedEntropyAverages
import RicciFlow.MeasureTheory.Geometry.SublevelAverage

/-! The actual measurable small-energy set and its retained packing mass.
Geometric splitting and bi-Lipschitz properties are separate conclusions. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The original admissible-scale energy sublevel set in the source buffer. -/
def NeckGeometry.energyGoodSet (N : NeckGeometry n k δ η p) (W : ℝ → X → ℝ)
    (a : ℝ) : Set X :=
  (N.centers ∩ ball p (15 / 8)) ∩ {x | N.admissibleDyadicEnergy W x ≤ ENNReal.ofReal a}

theorem NeckGeometry.measurableSet_energyGoodSet (N : NeckGeometry n k δ η p)
    [SFinite (neckPackingMeasure k N.centers N.radius)]
    {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W)) (a : ℝ) :
    MeasurableSet (N.energyGoodSet W a) :=
  (N.measurable_centers.inter isOpen_ball.measurableSet).inter
    (measurableSet_le (N.measurable_admissibleDyadicEnergy hW) measurable_const)

/-- A sufficiently small actual source average gives both the discarded
and retained mass estimates for its measurable energy sublevel set. There is
no assertion here that energy control alone has already proved a good chart. -/
theorem HasAdmissibleNeckPackingBounds.energyGoodSet_mass_of_average
    {N : NeckGeometry n k δ η p} {B : ℝ} (h : HasAdmissibleNeckPackingBounds N B)
    (hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1)
    {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W))
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (havg : (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
      (∫⁻ x in N.centers ∩ ball p (15 / 8), N.admissibleDyadicEnergy W x
        ∂neckPackingMeasure k N.centers N.radius) ≤ ENNReal.ofReal (a * b)) :
    MeasurableSet (N.energyGoodSet W a) ∧
    neckPackingMeasure k N.centers N.radius
      ((N.centers ∩ ball p (15 / 8)) \ N.energyGoodSet W a) ≤
        ENNReal.ofReal b * neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) ∧
    ENNReal.ofReal (1 - b) *
      neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) ≤
        neckPackingMeasure k N.centers N.radius (N.energyGoodSet W a) := by
  let μ := neckPackingMeasure k N.centers N.radius
  let : SigmaFinite μ := h.sigmaFinite_packingMeasure
  let aNN : ℝ≥0 := ⟨a, ha.le⟩
  have haE : (aNN : ℝ≥0∞) = ENNReal.ofReal a :=
    (ENNReal.ofReal_coe_nnreal (p := aNN)).symm
  have hm := h.averaging_domain_mass hbase
  have hh := measure_sublevel_of_average_le μ
    (N.measurable_centers.inter isOpen_ball.measurableSet) hm.1.ne' hm.2.1.ne
    (N.measurable_admissibleDyadicEnergy hW) (a := aNN) ha (b := ENNReal.ofReal b)
    (by rw [haE, ← ENNReal.ofReal_mul ha.le]; exact havg)
  refine ⟨N.measurableSet_energyGoodSet hW a, ?_⟩
  simpa only [haE, NeckGeometry.energyGoodSet, ENNReal.ofReal_sub 1 hb,
    ENNReal.ofReal_one] using hh

end CheegerJiangNaber
