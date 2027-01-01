/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatHeightMean
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.StationaryOverlap

/-! # Quantitative H-center localization from a physical mean identity -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Topology
open scoped ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd

/-- An integrable, possibly unbounded Lipschitz test differs from its
averaged value by at most its Lipschitz constant times the first distance moment. -/
theorem abs_integral_sub_le_of_wasserstein_dirac {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ProbabilityMeasure X) (z : X) (f : X → ℝ) {B : ℝ≥0} (hB : LipschitzWith B f)
    (hi : Integrable f (μ : Measure X)) {C : ℝ} (hC : 0 ≤ C)
    (hW : wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure μ ≤ ENNReal.ofReal C) :
    |(∫ y, f y ∂(μ : Measure X)) - f z| ≤ (B : ℝ) * C := by
  rw [wassersteinOnePrimal_dirac] at hW
  have h := enorm_integral_le_lintegral_enorm (μ := (μ : Measure X)) (fun y => f y - f z)
  rw [integral_sub hi (integrable_const (f z)),integral_const,probReal_univ,smul_eq_mul,
    one_mul] at h
  have hb : (∫⁻ y, ‖f y - f z‖ₑ ∂(μ : Measure X)) ≤
      (B:ℝ≥0∞) * (∫⁻ y, edist z y ∂(μ : Measure X)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono
    intro y
    calc
      ‖f y - f z‖ₑ = edist (f y) (f z) := by rw [edist_dist,Real.dist_eq,Real.enorm_eq_ofReal_abs]
      _ ≤ (B:ℝ≥0∞) * edist z y := by simpa only [edist_comm z y] using hB y z
  have hm : (B:ℝ≥0∞)*(∫⁻ y, edist z y ∂(μ : Measure X)) ≤ (B:ℝ≥0∞)*ENNReal.ofReal C := by
    gcongr
  have hp := h.trans (hb.trans hm)
  rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul B.coe_nonneg] at hp
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg B.coe_nonneg hC)).mp hp

universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates X G)

/-- The expected potential centers every H-center up to its sharp first
distance moment, with an additional Lipschitz term for arbitrary nearby points. -/
theorem abs_height_sub_mean_le_at_heat_center (f : X → ℝ) (hf : Continuous f)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (p : X)
    {B : ℝ≥0} (hB : LipschitzWith B (f ∘ (e (pastSliceTime t s)).symm))
    (hi : Integrable f (backwardProbabilityIn e t p s : Measure X)) {m : ℝ}
    (hm : ∫ y, f y ∂(backwardProbabilityIn e t p s : Measure X) = m)
    {H : ℝ≥0} (z : G.Slice (pastSliceTime t s))
    (hz : G.IsHCenter H (pastSliceTime t s) t s.property.le (e t p) z) (y : X) :
    |f y - m| ≤ (B:ℝ) * (dist (e (pastSliceTime t s) y) z + Real.sqrt ((H:ℝ)*((t:ℝ)-s))) := by
  let b := pastSliceTime t s
  let u := f ∘ (e b).symm
  let ν := G.kernelProbability b t s.property.le (e t p)
  have him : Integrable u (ν : Measure (G.Slice b)) :=
    (integrable_map_measure hf.aestronglyMeasurable (e b).symm.continuous.aemeasurable).mp hi
  have hmean : (∫ x, u x ∂(ν : Measure (G.Slice b))) = m := by
    change (∫ x, f x ∂((ν : Measure (G.Slice b)).map (e b).symm)) = m at hm
    rwa [integral_map (e b).symm.continuous.aemeasurable hf.aestronglyMeasurable] at hm
  have hc := abs_integral_sub_le_of_wasserstein_dirac ν z u hB him (Real.sqrt_nonneg _)
    (G.wassersteinOnePrimal_le_of_isHCenter b t s.property.le hz)
  rw [hmean,abs_sub_comm] at hc
  have hloc := hB.dist_le_mul (e b y) z
  change dist (f ((e b).symm (e b y))) (u z) ≤ _ at hloc
  rw [(e b).symm_apply_apply,Real.dist_eq] at hloc
  have hh := abs_sub_le (f y) (u z) m
  change |u z - m| ≤ (B:ℝ)*Real.sqrt ((H:ℝ)*((t:ℝ)-s)) at hc
  change |f y-u z| ≤ (B:ℝ)*dist (e b y) z at hloc
  change _ ≤ (B:ℝ)*(dist (e b y) z+_)
  linarith only [hh,hloc,hc]

end BryantBlueprint.SphericalEnd
