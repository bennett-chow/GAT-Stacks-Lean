/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.NormalizedProduct

/-!
# Uniform local measure bounds under weak convergence

Portmanteau and a finite cover make upper ball-measure bounds uniform over compact
sets of centers. For a normalized Lebesgue interval limit this yields uniform
strip bounds. The varying measures themselves may have atoms or singular parts.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ProbabilityTheory
namespace MeasureTheory

/-- An upper bound on enlarged limit balls passes to all centers in a compact
set at once, with any strict margin in the measure bound. -/
theorem FiniteMeasure.eventually_closedBall_measure_lt_uniform_on_compact
    {Ω ι : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {l : Filter ι} {μs : ι → FiniteMeasure Ω} {μ : FiniteMeasure Ω}
    (hconv : Tendsto μs l (𝓝 μ)) {K : Set Ω} (hK : IsCompact K)
    (r : ℝ) {η : ℝ} (hη : 0 < η) {B C : ℝ≥0∞} (hBC : B < C)
    (hbound : ∀ x ∈ K, (μ : Measure Ω) (closedBall x (r + η)) ≤ B) :
    ∀ᶠ i in l, ∀ x ∈ K, (μs i : Measure Ω) (closedBall x r) < C := by
  obtain ⟨t, htK, htfin, htcover⟩ := hK.finite_cover_balls hη
  have hpoint (x : Ω) (hx : x ∈ t) :
      ∀ᶠ i in l, (μs i : Measure Ω) (closedBall x (r + η)) < C := by
    exact eventually_lt_of_limsup_lt
      ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hconv isClosed_closedBall).trans_lt
        ((hbound x (htK hx)).trans_lt hBC))
  filter_upwards [(eventually_all_finite htfin).mpr hpoint] with i hi x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (htcover hx)
  have hsub : closedBall x r ⊆ closedBall y (r + η) := by
    intro z hz
    exact (dist_triangle z x y).trans (add_le_add hz hxy.le)
  exact (measure_mono hsub).trans_lt (hi y hyt)

/-- Weak convergence to a normalized interval measure yields uniform strip
bounds on each compact set of centers, with any positive additive error. -/
theorem FiniteMeasure.eventually_interval_measure_lt_uniform_on_compact
    {ι : Type*} {l : Filter ι} {μs : ι → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (hconv : Tendsto μs l (𝓝 μ)) (a L : ℝ) (hL : 0 < L)
    (hμ : (μ : Measure ℝ) = volume[|Ioo (a - L) (a + L)])
    {K : Set ℝ} (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, (μs i : Measure ℝ) (closedBall x r) <
      ENNReal.ofReal (r / L + ε) := by
  let η := L * ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηratio : η / L = ε / 2 := by dsimp [η]; field_simp
  apply FiniteMeasure.eventually_closedBall_measure_lt_uniform_on_compact hconv hK r hη
    (B := ENNReal.ofReal ((r + η) / L))
  · apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r / L + ε)).mpr
    rw [add_div, hηratio]
    linarith
  · intro x _
    have hvolume : volume (Ioo (a - L) (a + L)) = ENNReal.ofReal (2 * L) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [hμ, ProbabilityTheory.cond, hvolume, Measure.smul_apply]
    calc
      _ ≤ (ENNReal.ofReal (2 * L))⁻¹ * volume (closedBall x (r + η)) :=
        mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
      _ = ENNReal.ofReal ((r + η) / L) := by
        rw [Real.volume_closedBall, mul_comm, ← div_eq_mul_inv,
          ← ENNReal.ofReal_div_of_pos (by positivity : 0 < 2 * L)]
        congr 1
        field_simp
/-- Under weak convergence to an actual conditioned product measure, longitudinal
strip bounds are eventually uniform over all centers in a compact set. -/
theorem FiniteMeasure.eventually_product_strip_measure_lt_uniform_on_compact
    {Y ι : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (S : Set Y) (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤)
    {l : Filter ι} {μs : ι → FiniteMeasure (ℝ × Y)} {μ : FiniteMeasure (ℝ × Y)}
    (hconv : Tendsto μs l (𝓝 μ)) (a L : ℝ) (hL : 0 < L)
    (hμ : (μ : Measure (ℝ × Y)) = (volume.prod ν)[|Ioo (a - L) (a + L) ×ˢ S])
    {K : Set ℝ} (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ K,
      (μs i : Measure (ℝ × Y)) {z | |z.1 - t| ≤ r} < ENNReal.ofReal (r / L + ε) := by
  have hmap := FiniteMeasure.tendsto_map_of_tendsto_of_continuous μs μ hconv continuous_fst
  have hμmap : (μ.map Prod.fst : Measure ℝ) = volume[|Ioo (a - L) (a + L)] := by
    rw [FiniteMeasure.toMeasure_map, hμ]
    exact ProbabilityTheory.map_fst_cond_prod volume ν _ S hS0 hSfin
  have hbound := FiniteMeasure.eventually_interval_measure_lt_uniform_on_compact
    hmap a L hL hμmap hK r hr hε
  filter_upwards [hbound] with i hi t ht
  have hh := hi t ht
  rw [FiniteMeasure.map_apply' _ measurable_fst.aemeasurable
    isClosed_closedBall.measurableSet] at hh
  simpa only [preimage_ofPred_eq, closedBall, Real.dist_eq] using hh
end MeasureTheory
