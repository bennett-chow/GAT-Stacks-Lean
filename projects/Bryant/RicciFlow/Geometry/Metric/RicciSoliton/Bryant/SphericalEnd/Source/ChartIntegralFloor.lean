/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartDensityFloor
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartWeightedIntegral

/-! # Source volume error estimates on the selected regular charts

Bamler II, Theorems 9.12(d) and 9.21(a), identify the positive density
of the actual conjugate probability in smooth source charts. A single
constant controls the original unweighted integral on the chart image of a
fixed compact region, for every nonnegative measurable error on the slice.
-/
noncomputable section
open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf borelSpace_borelOf
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- The global weighted error bounds the unweighted error on every sufficiently
late chart image by the same positive coefficient, at the given strict time. -/
theorem ConvergenceChart.exists_eventual_unweighted_integral_bound (hS : Setting P C J H)
    (K : ConvergenceChart P C J) {t : ℝ} (ht : t ∈ interior K.lim.times)
    {L : Set K.lim.Carrier} (hL : IsCompact L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ htₙ : t ∈ (K.chart n).times,
      ∀ (e : (P (some n)).flow.Slice ⟨t,(K.chart n).times_subset htₙ⟩ → ℝ≥0∞), Measurable e →
      ENNReal.ofReal c * ∫⁻ x in K.toCarrier n '' L, e ((K.chart n).slice ⟨t,htₙ⟩ x)
        ∂(riemannianVolumeMeasure (𝓡 (K.chart n).dim) (K.chart n).Carrier ((K.chart n).metric t)) ≤
        ∫⁻ y, e y ∂((P (some n)).conjugate.probability
          ⟨t,(K.chart n).times_subset htₙ⟩).toMeasure := by
  obtain ⟨c,hc,_,hfloor⟩ := K.exists_eventual_density_floor hS ht hL
  refine ⟨c,hc,?_⟩
  have hnh := mem_interior_iff_mem_nhds.mp ht
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnh
  obtain ⟨a',ha',hat⟩ := exists_between hab.1
  obtain ⟨b',htb,hb'⟩ := exists_between hab.2
  filter_upwards [hfloor,K.eventually_embedding] with n hn hn'
  let φ := K.chart n
  have htφ : t ∈ φ.times := hn'.1 (interior_subset ht)
  have hop : t ∈ φ.openTimes :=
    ⟨htφ,mem_nhdsWithin_of_mem_nhds (mem_of_superset hnh hn'.1)⟩
  have hb : b' ∈ (P (some n)).times := φ.times_subset (hn'.1 (hsub ⟨hab.1.trans htb,hb'⟩))
  have ha : a' ∈ (P (some n)).times := φ.times_subset (hn'.1 (hsub ⟨ha',hat.trans hab.2⟩))
  have hterm : ¬ IsGreatest (P (some n)).times t := fun h => (not_le_of_gt htb) (h.2 hb)
  refine ⟨htφ,?_⟩
  intro e he
  have hacc := isLeftAccumulationTime_of_ordConnected (hS.ordConnected_times (some n))
    ⟨t,φ.times_subset htφ⟩ ⟨⟨a',ha⟩,hat⟩
  apply BryantBlueprint.SphericalEnd.mul_setLIntegral_le_of_comap_density
    (φ.measurableEmbedding_slice htφ hacc) _ _ _
    (ENNReal.measurable_ofReal.comp (continuous_nonterminalDensity
      (hS.ordConnected_times (some n)) (P (some n)).conjugate φ hop hterm).measurable)
    (comap_eq_withDensity_nonterminalDensity (hS.ordConnected_times (some n))
      (P (some n)).conjugate φ hop hterm)
    (hL.image hn'.2.2.contMDiff.continuous).measurableSet _ e he
  rintro _ ⟨x,hx,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have ht' : t ∈ (K.chart n).times := htφ
  simpa only [SmoothConvergence.pullFun, dite_eq_left ht'] using hn x hx

end Bamler.MetricFlow.SmoothConvergence
