/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SplitSingularTimes
import RicciFlow.VolumeDichotomy.FutureContinuousPublishedInputs

/-! # A regular chart at a prescribed time from fourth-power slice mass

The measure is the probability at the chosen individual time. A bound for
that same measure on small parabolic balls and the spacetime codimension
bound imply that the singular set in this slice has zero measure.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A fixed-slice mass bound on star balls controls the slice mass of
every spacetime set by star Hausdorff measure, without measurability of
the set or its slice. -/
theorem slice_measure_le_starHausdorffMeasure {t : I} (μ : Measure (F.Slice t))
    {d δ C : ℝ≥0} (hδ : 0 < δ) (hC : 0 < C)
    (hball : ∀ p : F.SpaceTime × ℝ≥0, F.IsStarCoverBall δ p →
      μ {y | (⟨t,y⟩ : F.SpaceTime) ∈ F.starBall p.1 p.2} ≤ (C : ℝ≥0∞) * (p.2 : ℝ≥0∞) ^ (d : ℝ))
    (S : Set F.SpaceTime) :
    μ {y | (⟨t,y⟩ : F.SpaceTime) ∈ S} ≤ (C : ℝ≥0∞) * F.starHausdorffMeasure d S := by
  let ι : F.Slice t → F.SpaceTime := fun y => ⟨t,y⟩
  let m := OuterMeasure.map ι μ.toOuterMeasure
  have hle : m ≤ (C : ℝ≥0∞) • F.starHausdorffContent d δ := by
    rw [starHausdorffContent,OuterMeasure.smul_boundedBy ENNReal.coe_ne_top,
      OuterMeasure.le_boundedBy]
    intro U
    simp only [Pi.smul_apply,smul_eq_mul,starBallCost,
      ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr hC.ne') ENNReal.coe_ne_top]
    refine le_iInf fun p => le_iInf fun hp => le_iInf fun hU => ?_
    change μ (ι ⁻¹' U) ≤ _
    exact (measure_mono (preimage_mono hU)).trans (hball p hp)
  exact (hle S).trans (mul_le_mul' le_rfl (starHausdorffContent_le_starHausdorffMeasure d hδ S))

/-- The fourth-power parabolic ball bound removes the singular set from
the chosen slice measure, even when that measure has no full-support hypothesis. -/
theorem ae_regular_of_slice_star_mass {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hcodim : F.starMinkowskiDim {w | ¬F.HasLocalDimension w 4} ≤ 2)
    (t : I) (μ : Measure (F.Slice t))
    {δ C : ℝ≥0} (hδ : 0 < δ) (hC : 0 < C)
    (hball : ∀ p : F.SpaceTime × ℝ≥0, F.IsStarCoverBall δ p →
      μ {y | (⟨t,y⟩ : F.SpaceTime) ∈ F.starBall p.1 p.2} ≤ (C : ℝ≥0∞) * (p.2 : ℝ≥0∞) ^ (4 : ℝ)) :
    ∀ᵐ x ∂μ, F.HasLocalDimension ⟨t,x⟩ 4 := by
  let S : Set F.SpaceTime := {w | ¬F.HasLocalDimension w 4}
  have hd : F.starHausdorffDim S < (4 : ℝ≥0) :=
    (hF.starHausdorffDim_le_starMinkowskiDim S).trans_lt (hcodim.trans_lt (by norm_num))
  have hz := starHausdorffMeasure_eq_zero_of_starHausdorffDim_lt hd
  have hb := slice_measure_le_starHausdorffMeasure (F := F) μ (d := 4) hδ hC hball S
  rw [hz,mul_zero] at hb
  rw [ae_iff]
  exact nonpos_iff_eq_zero.mp hb

/-- A probability measure satisfying the small-ball bound charges a
four-dimensional regular chart in this exact slice. -/
theorem exists_regularChart_of_slice_star_mass {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hcodim : F.starMinkowskiDim {w | ¬F.HasLocalDimension w 4} ≤ 2)
    (t : I) (μ : Measure (F.Slice t)) [IsProbabilityMeasure μ]
    {δ C : ℝ≥0} (hδ : 0 < δ) (hC : 0 < C)
    (hball : ∀ p : F.SpaceTime × ℝ≥0, F.IsStarCoverBall δ p →
      μ {y | (⟨t,y⟩ : F.SpaceTime) ∈ F.starBall p.1 p.2} ≤ (C : ℝ≥0∞) * (p.2 : ℝ≥0∞) ^ (4 : ℝ)) :
    ∃ φ : F.RegularChart, φ.dim = 4 ∧ (t : ℝ) ∈ φ.openTimes ∧ Nonempty φ.Carrier := by
  classical
  have hx := (ae_regular_of_slice_star_mass hF hcodim t μ hδ hC hball).exists
  obtain ⟨x,φ,hφ,hT,⟨⟨y,s⟩,he⟩⟩ := hx
  have hs : (s : ℝ) = (t : ℝ) := congrArg (fun z : F.SpaceTime => (z.time : ℝ)) he
  exact ⟨φ,hφ,⟨hs ▸ s.property,hT⟩,⟨y⟩⟩

end RicciFlow.VolumeDichotomy
