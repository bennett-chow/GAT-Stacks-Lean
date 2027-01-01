/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SplitLineSpaceTime
import RicciFlow.Bamler.MetricFlow.StarDimensionGeneral
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime

/-! # Every point is regular at almost every interior time of a split limit -/
noncomputable section
open MeasureTheory Set Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} {P : MetricFlow.{u} (Iio h)}

/-- The line and time map has two-dimensional Lebesgue outer measure
controlled by three-dimensional parabolic Hausdorff measure. -/
theorem InteriorGaussianSplit.volume_project_le (L : InteriorGaussianSplit P)
    (S : Set P.SpaceTime) :
    let π := fun w : P.SpaceTime => (L.lineCoordinate w.time w.point,(w.time : ℝ))
    (volume.prod volume) (π '' S) ≤ 4 * P.starHausdorffMeasure 3 S := by
  intro π
  let μ := OuterMeasure.comap π (volume.prod volume).toOuterMeasure
  have hle : μ ≤ (4 : ℝ≥0∞) • P.starHausdorffContent 3 1 := by
    rw [starHausdorffContent, OuterMeasure.smul_boundedBy (by norm_num : (4 : ℝ≥0∞) ≠ ∞),
      OuterMeasure.le_boundedBy]
    intro U
    simp only [Pi.smul_apply, smul_eq_mul, starBallCost, ENNReal.mul_iInf_of_ne
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞)]
    refine le_iInf fun p => le_iInf fun hp => le_iInf fun hU => ?_
    let r := p.2
    let o := π p.1
    have hsub : π '' U ⊆ parabolicProjectionRectangle o r := by
      rintro _ ⟨w,hw,rfl⟩
      apply L.project_parabolicBall p.1 w r hp.2.2
      simpa only [starBall_eq_parabolicBall hp.2.2] using hU hw
    calc
      _ ≤ (volume.prod volume) (parabolicProjectionRectangle o r) := measure_mono hsub
      _ = ENNReal.ofReal (4 * (r : ℝ) ^ 3) := by
        rw [parabolicProjectionRectangle,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith [r.coe_nonneg])]
        congr 1
        ring
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow r.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]
        norm_num [r]
  exact (hle S).trans (mul_le_mul' le_rfl
    (starHausdorffContent_le_starHausdorffMeasure 3 one_pos S))

/-- For any spatial dimension n, the exceptional set where a point lacks an
n-dimensional spacetime chart has null time projection if its parabolic
Minkowski dimension is below three. A full line of bad points occurs at each
exceptional time. No regularity or cylinder assertion about any factor is used. -/
theorem InteriorGaussianSplit.ae_all_hasLocalDimension (L : InteriorGaussianSplit P)
    {H : ℝ≥0} (hP : P.IsHConcentrated H) (n : ℕ)
    (hcodim : P.starMinkowskiDim {w | ¬P.HasLocalDimension w n} < 3) :
    ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ x : P.Slice ⟨t,ht⟩, P.HasLocalDimension ⟨⟨t,ht⟩,x⟩ n := by
  classical
  let S : Set P.SpaceTime := {w | ¬P.HasLocalDimension w n}
  let π := fun w : P.SpaceTime => (L.lineCoordinate w.time w.point,(w.time : ℝ))
  have hzero : P.starHausdorffMeasure 3 S = 0 := starHausdorffMeasure_eq_zero_of_starHausdorffDim_lt
    ((hP.starHausdorffDim_le_starMinkowskiDim S).trans_lt hcodim)
  have hnull : (volume.prod volume) (π '' S) = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa only [hzero,mul_zero] using L.volume_project_le S
  have hpair : ∀ᵐ q ∂(volume.prod volume), q ∉ π '' S := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  obtain ⟨z,hz⟩ := (Measure.ae_ae_of_ae_prod hpair).exists
  filter_upwards [hz] with t ht
  intro hb x
  by_contra hx
  let w : P.SpaceTime := ⟨⟨t,hb⟩,x⟩
  let a := z - L.lineCoordinate w.time w.point
  let e := L.translationIsometry a
  have he := flowIsometry_hasLocalDimension_iff e
    (fun _ ht => isLeftAccumulationTime_of_isOpen isOpen_Iio ht) w n
  have hmem : flowIsometrySpaceTime e w ∈ S := fun hl => hx (he.mpr hl)
  apply ht
  refine ⟨flowIsometrySpaceTime e w,hmem,Prod.ext ?_ rfl⟩
  change L.lineCoordinate w.time ((L.translationIsometry a).slice w.time w.point) = z
  rw [L.translation_lineCoordinate]
  dsimp only [a]
  ring

end RicciFlow.VolumeDichotomy
