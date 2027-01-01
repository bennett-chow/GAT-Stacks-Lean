/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBeta
import HarmonicMaps.Geometry.AffineDistance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Joint measurability of the actual Jones number

Genuine affine anchors and normal orthogonal projections form a subspace
of a second-countable parameter space. Competitor costs are continuous in
those parameters and jointly measurable in center and radius; a countable
dense reduction identifies the existing plane infimum. Nonpositive radii
and nonexistent ranks retain the conventions of the actual definition.
-/

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private abbrev JonesPlaneParameter (k : ℕ) :=
  {p : E × (E →L[ℝ] E) // ∃ P : Submodule ℝ E,
    Module.finrank ℝ P = k ∧ p.2 = Pᗮ.starProjection}

private def affineResidualSq (p : E × (E →L[ℝ] E)) (y : E) : ℝ :=
  ‖p.2 (y - p.1)‖ ^ 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_affineResidualSq :
    Continuous (fun w : (E × (E →L[ℝ] E)) × E =>
      affineResidualSq w.1 w.2) := by
  unfold affineResidualSq
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem affineResidualSq_bound
    (p : E × (E →L[ℝ] E)) (x : E) (r : ℝ) {y : E}
    (hy : y ∈ ball x r) :
    affineResidualSq p y ≤
      (‖p.2‖ * (|r| + ‖x‖ + ‖p.1‖)) ^ 2 := by
  have hdist : ‖y - x‖ ≤ |r| := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hy).le.trans (le_abs_self r)
  have hy' : ‖y‖ ≤ |r| + ‖x‖ := by
    calc
      ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ |r| + ‖x‖ := by linarith only [hdist]
  have hnorm : ‖p.2 (y - p.1)‖ ≤ ‖p.2‖ * (|r| + ‖x‖ + ‖p.1‖) := by
    calc
      ‖p.2 (y - p.1)‖ ≤ ‖p.2‖ * ‖y - p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖y‖ + ‖p.1‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (|r| + ‖x‖ + ‖p.1‖) :=
        mul_le_mul_of_nonneg_left (by linarith only [hy']) (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private def affinePlaneCost (μ : Measure E) (p : E × (E →L[ℝ] E))
    (z : E × ℝ) : ℝ≥0∞ :=
  ∫⁻ y in ball z.1 z.2, ENNReal.ofReal (affineResidualSq p y) ∂μ

private theorem integrable_affineResidualSq (μ : Measure E)
    [IsLocallyFiniteMeasure μ] (p : E × (E →L[ℝ] E)) (z : E × ℝ) :
    Integrable (affineResidualSq p) (μ.restrict (ball z.1 z.2)) := by
  let : IsFiniteMeasure (μ.restrict (ball z.1 z.2)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hc : Continuous (affineResidualSq p) :=
    continuous_affineResidualSq.comp (continuous_const.prodMk continuous_id)
  refine Integrable.of_bound hc.aestronglyMeasurable
    ((‖p.2‖ * (|z.2| + ‖z.1‖ + ‖p.1‖)) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  rw [Real.norm_of_nonneg (show 0 ≤ affineResidualSq p y from sq_nonneg _)]
  exact affineResidualSq_bound p z.1 z.2 hy

private theorem continuous_affinePlaneCost (μ : Measure E)
    [IsLocallyFiniteMeasure μ] (z : E × ℝ) :
    Continuous (fun p : E × (E →L[ℝ] E) => affinePlaneCost μ p z) := by
  let ν : Measure E := μ.restrict (ball z.1 z.2)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hreal : Continuous (fun p : E × (E →L[ℝ] E) =>
      ∫ y, affineResidualSq p y ∂ν) := by
    apply continuous_iff_continuousAt.mpr
    intro p₀
    let C : ℝ := (‖p₀.2‖ + 1) * (|z.2| + ‖z.1‖ + ‖p₀.1‖ + 1)
    have hnear : ∀ᶠ p : E × (E →L[ℝ] E) in 𝓝 p₀,
        ‖p.1‖ < ‖p₀.1‖ + 1 ∧ ‖p.2‖ < ‖p₀.2‖ + 1 := by
      have hfst : ∀ᶠ p : E × (E →L[ℝ] E) in 𝓝 p₀,
          ‖p.1‖ < ‖p₀.1‖ + 1 :=
        (continuous_fst.norm.tendsto p₀).eventually
          (eventually_lt_nhds (by linarith))
      have hsnd : ∀ᶠ p : E × (E →L[ℝ] E) in 𝓝 p₀,
          ‖p.2‖ < ‖p₀.2‖ + 1 :=
        (continuous_snd.norm.tendsto p₀).eventually
          (eventually_lt_nhds (by linarith))
      exact hfst.and hsnd
    refine continuousAt_of_dominated (bound := fun _ : E => C ^ 2) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun p =>
        (continuous_affineResidualSq.comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hnear] with p hp
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hb : ‖p.2‖ * (|z.2| + ‖z.1‖ + ‖p.1‖) ≤ C := by
        dsimp only [C]
        apply mul_le_mul hp.2.le
        · linarith [hp.1]
        · positivity
        · positivity
      rw [Real.norm_of_nonneg (show 0 ≤ affineResidualSq p y from sq_nonneg _)]
      exact (affineResidualSq_bound p z.1 z.2 hy).trans
        (pow_le_pow_left₀ (by positivity) hb 2)
    · exact Eventually.of_forall fun y =>
        (continuous_affineResidualSq.comp
          (continuous_id.prodMk continuous_const)).continuousAt
  have heq : (fun p : E × (E →L[ℝ] E) => affinePlaneCost μ p z) =
      fun p => ENNReal.ofReal (∫ y, affineResidualSq p y ∂ν) := by
    funext p
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_affineResidualSq μ p z)
      (Eventually.of_forall fun y => sq_nonneg _)).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp hreal

private theorem measurable_affinePlaneCost (μ : Measure E) [SFinite μ]
    (p : E × (E →L[ℝ] E)) : Measurable (affinePlaneCost μ p) := by
  let S : Set ((E × ℝ) × E) := {w | dist w.2 w.1.1 < w.1.2}
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_snd.dist continuous_fst.fst) continuous_fst.snd).measurableSet
  have hf : Measurable (fun w : (E × ℝ) × E =>
      ENNReal.ofReal (affineResidualSq p w.2)) := by
    have hc : Continuous (fun w : (E × ℝ) × E => affineResidualSq p w.2) :=
      continuous_affineResidualSq.comp (continuous_const.prodMk continuous_snd)
    exact hc.measurable.ennreal_ofReal
  have hi := (hf.indicator hS).lintegral_prod_right' (ν := μ)
  have heq : (fun z : E × ℝ => ∫⁻ y, S.indicator
      (fun w : (E × ℝ) × E => ENNReal.ofReal (affineResidualSq p w.2)) (z, y) ∂μ) =
      affinePlaneCost μ p := by
    funext z
    change (∫⁻ y, S.indicator _ (z, y) ∂μ) =
      ∫⁻ y in ball z.1 z.2, ENNReal.ofReal (affineResidualSq p y) ∂μ
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro y
    simp only [S, Set.indicator, Set.mem_ofPred_eq, Metric.mem_ball]
  rwa [heq] at hi

omit [BorelSpace E] in
private theorem iInf_affinePlaneCost_eq (μ : Measure E) (k : ℕ) (z : E × ℝ) :
    (⨅ (Q : AffineSubspace ℝ E) (_ : (Q : Set E).Nonempty)
      (_ : FiniteDimensional ℝ Q.direction) (_ : Module.finrank ℝ Q.direction = k),
        ∫⁻ y in ball z.1 z.2, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ) =
    ⨅ p : JonesPlaneParameter (E := E) k, affinePlaneCost μ p.val z := by
  classical
  apply le_antisymm
  · refine le_iInf fun p => ?_
    obtain ⟨P, hP, hp⟩ := p.property
    let Q : AffineSubspace ℝ E := AffineSubspace.mk' p.val.1 P
    have hne : (Q : Set E).Nonempty := ⟨p.val.1, AffineSubspace.self_mem_mk' _ _⟩
    have hdim : Module.finrank ℝ Q.direction = k := by
      dsimp only [Q]
      rw [AffineSubspace.direction_mk']
      exact hP
    refine iInf_le_of_le Q (iInf_le_of_le hne
      (iInf_le_of_le (inferInstance : FiniteDimensional ℝ Q.direction)
        (iInf_le_of_le hdim ?_)))
    apply le_of_eq
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (infDist y (AffineSubspace.mk' p.val.1 P : Set E) ^ 2) =
      ENNReal.ofReal (‖p.val.2 (y - p.val.1)‖ ^ 2)
    rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal, hp]
  · refine le_iInf fun Q => le_iInf fun hne => le_iInf fun hfd =>
      le_iInf fun hdim => ?_
    obtain ⟨a, ha⟩ := hne
    let : Nonempty Q := ⟨⟨a, ha⟩⟩
    let : FiniteDimensional ℝ Q.direction := hfd
    let p : JonesPlaneParameter (E := E) k :=
      ⟨(a, Q.directionᗮ.starProjection), Q.direction, hdim, rfl⟩
    refine (iInf_le (fun p : JonesPlaneParameter (E := E) k =>
      affinePlaneCost μ p.val z) p).trans ?_
    apply le_of_eq
    apply lintegral_congr
    intro y
    rw [Q.infDist_eq_norm_starProjection_orthogonal ha y]
    rfl

/-- The actual squared Jones number is jointly Borel measurable in its center
and radius for a locally finite measure on a finite-dimensional real inner
product space. All ranks and real radii use the existing extended-value
definition; no affine-plane choice or measurability premise is required. -/
theorem Measure.measurable_jonesBetaSq (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (k : ℕ) : Measurable (fun z : E × ℝ => μ.jonesBetaSq k z.1 z.2) := by
  have hm : ∀ p : JonesPlaneParameter (E := E) k,
      Measurable (fun z => affinePlaneCost μ p.val z) :=
    fun p => measurable_affinePlaneCost μ p.val
  have hc : ∀ z : E × ℝ, UpperSemicontinuous
      (fun p : JonesPlaneParameter (E := E) k => affinePlaneCost μ p.val z) :=
    fun z => ((continuous_affinePlaneCost μ z).comp continuous_subtype_val).upperSemicontinuous
  have hi : Measurable (fun z : E × ℝ =>
      ⨅ p : JonesPlaneParameter (E := E) k, affinePlaneCost μ p.val z) := by
    convert measurable_iInf_of_upperSemicontinuous hm hc using 1
    ext z
    exact iInf_apply.symm
  have heq : (fun z : E × ℝ => μ.jonesBetaSq k z.1 z.2) =
      fun z => (ENNReal.ofReal z.2)⁻¹ ^ (k + 2) *
        ⨅ p : JonesPlaneParameter (E := E) k, affinePlaneCost μ p.val z := by
    funext z
    rw [Measure.jonesBetaSq, iInf_affinePlaneCost_eq]
  rw [heq]
  exact (measurable_snd.ennreal_ofReal.inv.pow_const (k + 2)).mul hi

end MeasureTheory
