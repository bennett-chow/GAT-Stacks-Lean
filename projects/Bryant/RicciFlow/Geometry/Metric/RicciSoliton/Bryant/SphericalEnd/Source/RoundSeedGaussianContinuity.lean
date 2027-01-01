/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedGaussianMoments

/-! # Continuous variation of the translated round Gaussian measures -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal ENNReal
namespace BryantBlueprint

theorem roundShiftedLaw_eq_map (t m : ℝ) (ht : t < 0) :
    roundShiftedLaw t m = Measure.map
      (fun x : RoundCylinder => (x.1, Real.sqrt (-2 * t) * x.2 + m))
        (roundShiftedLaw (-1 / 2) 0) := by
  let A := (volume : Measure (Euc 4)).toSphere
  let η := (A univ)⁻¹ • A
  let σ := Real.sqrt (-2 * t)
  have hval : NNReal.mk (σ ^ 2) (sq_nonneg _) = Real.toNNReal (-2 * t) := by
    ext
    exact (Real.sq_sqrt (by linarith)).trans (Real.coe_toNNReal _ (by linarith)).symm
  have hσ : Measurable (fun z : ℝ => σ * z) := measurable_const.mul measurable_id
  change η.prod (gaussianReal m (Real.toNNReal (-2 * t))) =
    Measure.map (Prod.map (id : RoundLink → RoundLink) (fun z => σ * z + m))
      (η.prod (gaussianReal 0 (Real.toNNReal (-2 * (-1 / 2 : ℝ)))))
  norm_num only [show (-2 * (-1 / 2 : ℝ)) = 1 by norm_num, Real.toNNReal_one]
  rw [← Measure.map_prod_map _ _ measurable_id (hσ.add_const _), Measure.map_id]
  have he : (fun z : ℝ => σ * z + m) = (fun z : ℝ => z + m) ∘ (σ * ·) := rfl
  have hm : Measurable (fun z : ℝ => z + m) := (continuous_id.add_const m).measurable
  rw [he, ← Measure.map_map hm hσ, gaussianReal_map_const_mul,
    gaussianReal_map_add_const, hval, mul_zero, zero_add, mul_one]

/-- The variance changes continuously in weak integrals, via dilation of one fixed
probability space carrying the angular Haar law and the unit normal. -/
theorem continuous_integral_roundShiftedLaw (m : ℝ) {f : RoundCylinder → ℝ}
    (hf : Continuous f) (hK : HasCompactSupport f) :
    Continuous fun t : Iio (0 : ℝ) => ∫ x, f x ∂roundShiftedLaw t m := by
  let μ := roundShiftedLaw (-1 / 2) 0
  have hμ : μ = cylinderConjugate (-1 / 2) := rfl
  let : IsProbabilityMeasure μ := hμ.symm ▸ inferInstanceAs (IsProbabilityMeasure
    (cylinderConjugate (-1 / 2)))
  let j (t : Iio (0 : ℝ)) (x : RoundCylinder) := (x.1, Real.sqrt (-2 * (t : ℝ)) * x.2 + m)
  have hj (t : Iio (0 : ℝ)) : Measurable (j t) :=
    measurable_fst.prodMk ((measurable_const.mul measurable_snd).add_const m)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuous hf
  have hc : Continuous fun t : Iio (0 : ℝ) => ∫ x, f (j t x) ∂μ := by
    apply continuous_of_dominated (bound := fun _ => A) (fun t =>
      (hf.measurable.comp (hj t)).aestronglyMeasurable) (fun t => Eventually.of_forall fun x =>
        hA (j t x)) (integrable_const _)
    exact Eventually.of_forall fun x => hf.comp (by dsimp [j]; fun_prop)
  apply hc.congr
  intro t
  rw [roundShiftedLaw_eq_map _ _ t.2, integral_map (hj t).aemeasurable
    hf.measurable.aestronglyMeasurable]

end BryantBlueprint
