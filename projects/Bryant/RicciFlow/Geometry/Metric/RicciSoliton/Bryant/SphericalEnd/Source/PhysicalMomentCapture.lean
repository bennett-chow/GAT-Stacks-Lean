/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalSlabMoment
import RicciFlow.MeasureTheory.MetricVariance

/-! # Uniform capture of a source set of fixed positive mass near the physical mark -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- A single radius, chosen before the measure and the positive-mass set, makes
every such set meet the ball of the marked point. Only an actual second moment
and a lower mass threshold enter the radius. -/
theorem exists_radius_inter_of_moment {V : ℝ} (hV : 0 ≤ V) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ D > (0 : ℝ), ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) (z : X) (U : Set X),
      metricVariance (Measure.dirac z) μ ≤ ENNReal.ofReal V → δ ≤ μ U →
      (ball z D ∩ U).Nonempty := by
  obtain ⟨q,_,hq₀,hqδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hq := ENNReal.ofReal_pos.mp hq₀
  let D := Real.sqrt ((V+1)/q)
  have hrad : 0 < D := Real.sqrt_pos.mpr (div_pos (by linarith) hq)
  have he : ENNReal.ofReal V < ENNReal.ofReal q * ENNReal.ofReal D ^ 2 := by
    rw [← ENNReal.ofReal_pow hrad.le,← ENNReal.ofReal_mul hq.le,
      show D^2 = (V+1)/q from Real.sq_sqrt (div_nonneg (by linarith) hq.le)]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg hV |>.mpr
    field_simp
    nlinarith
  refine ⟨D,hrad,fun {X} _ _ _ μ z U hm hU => ?_⟩
  have ht := (measure_compl_ball_le_metricVariance_div μ z hrad).trans
    (ENNReal.div_le_div_right hm _)
  have hlt : ENNReal.ofReal V / ENNReal.ofReal D^2 < ENNReal.ofReal q :=
    (ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by finiteness))).mpr he
  by_contra hn
  have hsub : U ⊆ (ball z D)ᶜ := fun x hx hb => hn ⟨x,hb,hx⟩
  exact (ht.trans_lt (hlt.trans hqδ)).not_ge (hU.trans (measure_mono hsub))

end BryantBlueprint.SphericalEnd
