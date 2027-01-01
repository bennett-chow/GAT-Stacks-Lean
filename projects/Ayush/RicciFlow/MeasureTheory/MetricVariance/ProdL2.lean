/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Independent-pair variance on Euclidean products

On `WithLp 2 (X × Y)` the squared distance is the sum of the squared factor distances. So
for probability measures the independent-pair variance of product measures is the sum of the
factor variances, including infinite values.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

/-- The squared extended Euclidean product distance is the sum of the squared factor distances. -/
theorem WithLp.edist_sq_prod {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (x y : WithLp 2 (X × Y)) :
    edist x y ^ 2 = edist x.fst y.fst ^ 2 + edist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_edist_eq_add (p := 2) (by norm_num) x y]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem lintegral_comp_fst_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p.1 ∂(μ.prod ν) = ∫⁻ x, g x ∂μ := by
  rw [← lintegral_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private theorem lintegral_comp_snd_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [SFinite ν] {g : Y → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, g p.2 ∂(μ.prod ν) = ∫⁻ y, g y ∂ν := by
  rw [← lintegral_map hg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- Independent-pair variance of product probabilities on the Euclidean product is the sum of the
factor variances, including infinite values. -/
theorem metricVariance_prod_withLp {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    metricVariance ((μ₁.prod μ₂).map (MeasurableEquiv.toLp 2 (X × Y)))
        ((ν₁.prod ν₂).map (MeasurableEquiv.toLp 2 (X × Y))) =
      metricVariance μ₁ ν₁ + metricVariance μ₂ ν₂ := by
  have he := (MeasurableEquiv.toLp 2 (X × Y)).measurable
  have hE₁ : Measurable fun p : X × X => edist p.1 p.2 ^ 2 := measurable_edist.pow_const 2
  have hE₂ : Measurable fun p : Y × Y => edist p.1 p.2 ^ 2 := measurable_edist.pow_const 2
  unfold metricVariance
  rw [lintegral_map (by
    exact (measurable_edist.pow_const 2).lintegral_prod_right'
      (f := fun p : WithLp 2 (X × Y) × WithLp 2 (X × Y) => edist p.1 p.2 ^ 2)) he]
  have hinner (a : X × Y) :
      ∫⁻ w, edist (MeasurableEquiv.toLp 2 (X × Y) a) w ^ 2
          ∂(ν₁.prod ν₂).map (MeasurableEquiv.toLp 2 (X × Y)) =
        ∫⁻ y, edist a.1 y ^ 2 ∂ν₁ + ∫⁻ y, edist a.2 y ^ 2 ∂ν₂ := by
    rw [lintegral_map (by fun_prop) he]
    simp only [WithLp.edist_sq_prod]
    rw [lintegral_add_left (by fun_prop)]
    change ∫⁻ b, (fun y => edist a.1 y ^ 2) b.1 ∂(ν₁.prod ν₂) +
      ∫⁻ b, (fun y => edist a.2 y ^ 2) b.2 ∂(ν₁.prod ν₂) = _
    rw [lintegral_comp_fst_prod ν₁ ν₂ (g := fun y => edist a.1 y ^ 2) (by fun_prop),
      lintegral_comp_snd_prod ν₁ ν₂ (g := fun y => edist a.2 y ^ 2) (by fun_prop)]
  simp only [hinner]
  rw [lintegral_add_left (by
    exact (hE₁.lintegral_prod_right' (f := fun p : X × X => edist p.1 p.2 ^ 2)).comp
      measurable_fst)]
  change ∫⁻ a, (fun x => ∫⁻ y, edist x y ^ 2 ∂ν₁) a.1 ∂(μ₁.prod μ₂) +
    ∫⁻ a, (fun x => ∫⁻ y, edist x y ^ 2 ∂ν₂) a.2 ∂(μ₁.prod μ₂) = _
  rw [lintegral_comp_fst_prod μ₁ μ₂ (g := fun x => ∫⁻ y, edist x y ^ 2 ∂ν₁)
      (hE₁.lintegral_prod_right' (f := fun p : X × X => edist p.1 p.2 ^ 2)),
    lintegral_comp_snd_prod μ₁ μ₂ (g := fun x => ∫⁻ y, edist x y ^ 2 ∂ν₂)
      (hE₂.lintegral_prod_right' (f := fun p : Y × Y => edist p.1 p.2 ^ 2))]

end MeasureTheory
