/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Analysis.Heat.Evolving.LocalPairing

/-! # The compact heat-operator pairing against the actual chart measures

On a compact subband, differentiating an integral against a genuine conjugate
flow gives the integral of the heat operator against the same slice measures.
This is the regular-chart integration step in Bamler III v2, Theorem 15.28(d).
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
universe u

open Classical in
/-- Differentiation uses the pulled measures of the specified conjugate
flow throughout the chart. Both sides may be evaluated without choosing
a version of its density. -/
theorem closedRegularChart_hasDerivAt_actual_pairing {I : Set ℝ} (F : MetricFlow.{u} I)
    (φ : F.RegularChart) {l r : ℝ} (hJ : Ioo l r ⊆ φ.times)
    (μ : (F.restrict (hJ.trans φ.times_subset)).ConjugateHeatFlow)
    {a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (hab : a ≤ b)
    (v : ℝ → φ.Carrier → ℝ) {K : Set φ.Carrier} (hK : IsCompact K)
    (hv : ContMDiffOn (𝓘(ℝ).prod (𝓡 φ.dim)) 𝓘(ℝ) 1
      (fun p : ℝ × φ.Carrier => v p.1 p.2) (Ioo a b ×ˢ univ))
    (hs : ∀ t ∈ Ioo a b, ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (v t))
    (hzero : ∀ t ∈ Ioo a b, ∀ x ∉ K, v t x = 0) {t : ℝ} (ht : t ∈ Ioo a b) :
    let ν (s : ℝ) : Measure φ.Carrier := if h : s ∈ Ioo l r then
      Measure.comap (φ.slice ⟨s, hJ h⟩) (μ.probability ⟨s, h⟩).toMeasure else 0
    HasDerivAt (fun s => ∫ x, v s x ∂ν s) (∫ x, heatOperator φ.metric v t x ∂ν t) t := by
  intro ν
  let := borelSpace_borelOf φ.Carrier
  have right (s : ℝ) (hs : s ∈ Ioo l r) : ∃ q ∈ Ioo l r, s < q := by
    obtain ⟨q, hsq, hqr⟩ := exists_between hs.2
    exact ⟨q, ⟨hs.1.trans hsq, hqr⟩, hsq⟩
  obtain ⟨k, hk, hm, hPDE⟩ := φ.conjugate (Ioo l r) hJ ordConnected_Ioo right μ
  have hflow := hPDE a ha b hb hab
  have hall : Icc a b ⊆ Ioo l r := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt hb.2⟩
  have pair (q : ℝ) (hq : q ∈ Icc a b) (f : φ.Carrier → ℝ) :
      (∫ x, f x ∂ν q) = ∫ x, f x * k q x ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier
        (φ.metric q) := by
    have hin := hall hq
    simp only [ν, dite_eq_left hin, hm q hin]
    rw [integral_withDensity_eq_integral_toReal_smul
      (hflow.sliceSmooth q hq).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [ENNReal.toReal_ofReal (hk q hin x), smul_eq_mul, mul_comm]
  rw [pair t (Ioo_subset_Icc_self ht)]
  apply (hasDerivAt_integral_mul_of_isConjugateHeatOn hab
    ((φ.isRicciFlowOn.locallySmooth a (hJ ha) b (hJ hb) hab).metricFamilySmoothOn hab)
    hK hv hs hzero hflow
    ht).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with q hq
  exact pair q hq (v q)

end RicciFlow.VolumeDichotomy
