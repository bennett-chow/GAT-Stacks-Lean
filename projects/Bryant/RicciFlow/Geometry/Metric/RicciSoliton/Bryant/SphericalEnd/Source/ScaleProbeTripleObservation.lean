/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTriangle
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeObservation
import RicciFlow.MeasureTheory.Measure.SupportOpenPositive

/-! # Observations of a triangular metric pattern by three independent draws

Full support and the openness of the strict distance window turn a
single realized triple into a strictly positive integral. Absent triples
give an identically zero integral regardless of the probability law.
-/
open Set MeasureTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
theorem continuous_tripleDistances :
    Continuous (fun z : ℝ × Triple X => tripleDistances z.1 z.2) := by
  unfold tripleDistances; fun_prop

/-- Integral of the test on the three pair distances. -/
def tripleDistanceProbe (φ : Triple ℝ →ᵇ ℝ) (c : ℝ) (μ : ProbabilityMeasure X) : ℝ :=
  ∫ z : Triple X, φ (tripleDistances c z) ∂(μ.prod (μ.prod μ))

theorem abs_tripleDistanceProbe_le (φ : Triple ℝ →ᵇ ℝ) (c : ℝ) (μ : ProbabilityMeasure X) :
    |tripleDistanceProbe φ c μ| ≤ ‖φ‖ := by
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) (ae_of_all _ fun _ => φ.norm_coe_le_norm _)).trans_eq (by simp)

theorem tripleDistanceProbe_zero_of_no_pattern (D : ℝ≥0) (c : ℝ) (μ : ProbabilityMeasure X)
    (hz : ∀ z : Triple X, triangleWindowTest D (tripleDistances c z) = 0) :
    tripleDistanceProbe (triangleWindowTest D) c μ = 0 := by
  simp [tripleDistanceProbe, hz]

variable [BorelSpace X] [SecondCountableTopology X]

theorem tripleDistanceProbe_pos_of_pattern (D : ℝ≥0) (c : ℝ) (μ : ProbabilityMeasure X)
    (hs : (μ : Measure X).support = univ)
    (z : Triple X) (hz : 0 < triangleWindowTest D (tripleDistances c z)) :
    0 < tripleDistanceProbe (triangleWindowTest D) c μ := by
  let : (μ : Measure X).IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr hs
  let H := fun x : Triple X => triangleWindowTest D (tripleDistances c x)
  have hH : Continuous H := (triangleWindowTest D).continuous.comp
    (continuous_tripleDistances.comp (continuous_const.prodMk continuous_id))
  change 0 < ∫ z : Triple X, H z ∂(μ : Measure X).prod ((μ : Measure X).prod μ)
  apply integral_pos_of_integrable_nonneg_nonzero hH _
    (fun z => triangleWindowTest_nonneg D _) hz.ne'
  exact Integrable.of_bound hH.aestronglyMeasurable _
    (ae_of_all _ fun _ => (triangleWindowTest D).norm_coe_le_norm _)

theorem continuous_tripleDistanceProbe (φ : Triple ℝ →ᵇ ℝ) :
    Continuous fun p : ℝ × ProbabilityMeasure X => tripleDistanceProbe φ p.1 p.2 := by
  let H := φ.compContinuous ⟨fun z : ℝ × Triple X => tripleDistances z.1 z.2,
    continuous_tripleDistances⟩
  have hd : Continuous (fun p : ℝ × ProbabilityMeasure X => diracProba p.1) :=
    continuous_diracProba.comp continuous_fst
  have h₂ : Continuous (fun p : ℝ × ProbabilityMeasure X => p.2.prod p.2) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_snd.prodMk continuous_snd)
  have hp : Continuous (fun p : ℝ × ProbabilityMeasure X => p.2.prod (p.2.prod p.2)) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_snd.prodMk h₂)
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction H).comp
    (ProbabilityMeasure.continuous_prod.comp (hd.prodMk hp))
  convert h using 1
  ext p
  have hm : Measurable (Prod.mk p.1 : Triple X → ℝ × Triple X) := by fun_prop
  change _ = ∫ z, H z ∂(Measure.dirac p.1).prod (p.2.prod (p.2.prod p.2))
  rw [Measure.dirac_prod, integral_map hm.aemeasurable H.continuous.aestronglyMeasurable]
  rfl

/-- Threefold product law after applying a measurable map to every sample. -/
theorem tripleProbe_eq_integral_of_marginal {T : Type*} [MeasurableSpace T]
    (φ : Triple ℝ →ᵇ ℝ) (c : ℝ) (μ : ProbabilityMeasure X) (q : Measure T)
    [IsProbabilityMeasure q] {p : T → X} (hp : Measurable p) (hm : q.map p = μ) :
    tripleDistanceProbe φ c μ = ∫ z : Triple T,
      φ (tripleDistances c (p z.1, p z.2.1, p z.2.2)) ∂q.prod (q.prod q) := by
  let H : Triple X →ᵇ ℝ := φ.compContinuous ⟨tripleDistances c,
    continuous_tripleDistances.comp (continuous_const.prodMk continuous_id)⟩
  change (∫ z, H z ∂(μ : Measure X).prod ((μ : Measure X).prod μ)) = _
  rw [← hm, Measure.map_prod_map q q hp hp, Measure.map_prod_map q (q.prod q) hp (hp.prodMap hp),
    integral_map (hp.prodMap (hp.prodMap hp)).aemeasurable H.continuous.aestronglyMeasurable]
  rfl

end
end BryantBlueprint.SphericalEnd
