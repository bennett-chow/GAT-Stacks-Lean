/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.VolumeDichotomy.ClosedConjugateEquationForPoleMixtures

/-! # Every conjugate law on the same chart from the ordinary later-pole densities -/
noncomputable section
open Set Function MeasureTheory Bamler Bamler.MetricFlow
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- The original conjugate law has the real integral of the ordinary densities
against its own later distribution as a density on every specified earlier slice.
The integral is finite at almost every spatial point for that particular slice. -/
theorem conjugate_law_on_chart_from_ordinary_later_poles
    {I : Set ℝ} (F : MetricFlow I) (law : F.ConjugateHeatFlow) (s t : I) (prior : s ≤ t)
    {Y : Type*} [MeasurableSpace Y] (j : Y → F.Slice s) (emb : MeasurableEmbedding j)
    (ν : Measure Y) [SFinite ν] (k : F.Slice t → Y → ℝ)
    (joint : Measurable (uncurry k)) (pos : ∀ p y, 0 ≤ k p y)
    (density : ∀ p, (F.kernel s t prior p).comap j =
      ν.withDensity (fun y => ENNReal.ofReal (k p y))) :
    let m := (law.probability t).toMeasure
    (∀ᵐ y ∂ν, Integrable (fun p => k p y) m) ∧
      (law.probability s).toMeasure.comap j =
        ν.withDensity (fun y => ENNReal.ofReal (∫ p, k p y ∂m)) := by
  intro m
  let : IsProbabilityMeasure m := (law.probability t).property
  let η := (law.probability s).toMeasure
  let : IsProbabilityMeasure η := (law.probability s).property
  let d (p : F.Slice t) (y : Y) := ENNReal.ofReal (k p y)
  let a (y : Y) := ∫⁻ p, d p y ∂m
  have md : Measurable (uncurry d) := joint.ennreal_ofReal
  have eqLaw : η.comap j = ν.withDensity a := by
    ext U hU
    rw [emb.comap_apply,withDensity_apply _ hU]
    change (law.probability s).toMeasure (j '' U) = _
    rw [law.reproduction s t prior,Measure.bind_apply (emb.measurableSet_image' hU)
      (F.kernel s t prior).aemeasurable]
    calc
      _ = ∫⁻ p, ∫⁻ y in U, d p y ∂ν ∂m := by
        apply lintegral_congr
        intro p
        rw [← emb.comap_apply (F.kernel s t prior p) U,density,withDensity_apply _ hU]
      _ = _ := lintegral_lintegral_swap (μ := m) (ν := ν.restrict U) md.aemeasurable
  have total : ∫⁻ y, a y ∂ν < ⊤ := by
    have same := congrArg (fun b : Measure Y => b univ) eqLaw
    rw [emb.comap_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at same
    exact same.symm.trans_lt (measure_lt_top _ _)
  have finite := ae_lt_top (md.lintegral_prod_left (μ := m)) total.ne
  have integrable : ∀ᵐ y ∂ν, Integrable (fun p => k p y) m := by
    filter_upwards [finite] with y hy
    refine ⟨joint.of_uncurry_right.aestronglyMeasurable,?_⟩
    change (∫⁻ p, ‖k p y‖ₑ ∂m) < ⊤
    have norm (p : F.Slice t) : ‖k p y‖ₑ = d p y := Real.enorm_of_nonneg (pos p y)
    simpa only [norm] using hy
  refine ⟨integrable,eqLaw.trans (withDensity_congr_ae ?_)⟩
  filter_upwards [integrable] with y hy
  exact (ofReal_integral_eq_lintegral_ofReal hy (.of_forall fun p => pos p y)).symm

end RicciFlow.VolumeDichotomy
