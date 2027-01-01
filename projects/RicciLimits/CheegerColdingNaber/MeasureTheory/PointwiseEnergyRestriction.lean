/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzRestriction
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import CheegerColdingNaber.MeasureTheory.ConditionalMap

/-! Squared upper-slope energy under an actual isometric restriction. -/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory
namespace Metric

/-- The intrinsic squared upper-slope integral does not increase when pulled
back by an isometry, with the same measure transported by that isometry. -/
theorem integral_pointwise_energy_comp_isometry_le
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (F : Y → ℝ) {A : ℝ≥0}
    (hF : LipschitzWith A F) {e : X → Y} (he : Isometry e) :
    (∫ x, (pointwiseLipschitz (F ∘ e) x).toReal ^ 2 ∂μ) ≤
      ∫ y, (pointwiseLipschitz F y).toReal ^ 2 ∂μ.map e := by
  have hFI : LipschitzWith A (F ∘ e) := by
    simpa only [mul_one] using hF.comp he.lipschitzWith
  have hm := hF.measurable_pointwiseLipschitz_toReal.pow_const 2
  have hi := (hF.pointwiseLipschitz_perturbed_energy (μ.map e) zero_lt_one).2.2.2.1
  have hiI := (hFI.pointwiseLipschitz_perturbed_energy μ zero_lt_one).2.2.2.1
  have hi' := (integrable_map_measure hm.aestronglyMeasurable
    he.continuous.measurable.aemeasurable).mp hi
  rw [integral_map he.continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_mono hiI hi'
  intro x
  have hfinite : pointwiseLipschitz F (e x) ≠ ⊤ :=
    ne_of_lt ((hF.pointwiseLipschitz_le _).trans_lt ENNReal.coe_lt_top)
  have hh := ENNReal.toReal_mono hfinite
    (pointwiseLipschitz_comp_isometry_le F he x)
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hh 2
/-- The intrinsic energy on a closed inner subspace is bounded by the original
intrinsic energy conditioned on the corresponding open ball. -/
theorem integral_pointwise_energy_closedBall_restriction_le
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) {S : Set Z} (hS : MeasurableSet S)
    (hμS : ∀ᵐ x ∂μ, x ∈ S) (z : S) (r : ℝ) (F : Z → ℝ) {A : ℝ≥0}
    (hF : LipschitzWith A (F ∘ (Subtype.val : S → Z))) :
    let T := S ∩ closedBall (z : Z) r
    (∫ x : T, (pointwiseLipschitz (F ∘ (Subtype.val : T → Z)) x).toReal ^ 2
      ∂((μ[|ball (z : Z) r]).comap Subtype.val)) ≤
      ∫ x : S, (pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) x).toReal ^ 2
        ∂(μ.comap Subtype.val)[|ball z r] := by
  let T := S ∩ closedBall (z : Z) r
  let j : T → S := Set.inclusion inter_subset_left
  have hj : Isometry j := fun _ _ => rfl
  have hT : MeasurableSet T := hS.inter measurableSet_closedBall
  have hcondT : ∀ᵐ x ∂μ[|ball (z : Z) r], x ∈ T := by
    have hh : ∀ᵐ x ∂μ[|ball (z : Z) r], x ∈ S :=
      Measure.ae_smul_measure (ae_restrict_of_ae hμS) _
    filter_upwards [hh, ProbabilityTheory.ae_cond_mem (μ := μ)
      (s := ball (z : Z) r) measurableSet_ball] with x hx hy
    exact ⟨hx, (show dist x (z : Z) < r from hy).le⟩
  have hmap : ((μ[|ball (z : Z) r]).comap (Subtype.val : T → Z)).map j =
      (μ.comap (Subtype.val : S → Z))[|ball z r] := by
    apply (MeasurableEmbedding.subtype_coe hS).map_injective
    rw [Measure.map_map measurable_subtype_coe hj.continuous.measurable]
    change ((μ[|ball (z : Z) r]).comap (Subtype.val : T → Z)).map Subtype.val = _
    rw [map_comap_subtype_coe hT, Measure.restrict_eq_self_of_ae_mem hcondT]
    rw [← (isometry_subtype_coe : Isometry (Subtype.val : S → Z)).preimage_ball]
    rw [ProbabilityTheory.map_cond_preimage _ measurable_subtype_coe measurableSet_ball,
      map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem hμS]
  have hh := integral_pointwise_energy_comp_isometry_le
    ((μ[|ball (z : Z) r]).comap (Subtype.val : T → Z))
    (F ∘ (Subtype.val : S → Z)) hF hj
  rw [hmap] at hh
  exact hh
end Metric
