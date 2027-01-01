/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Measure.IntrinsicBallDyadicVolume
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.EMetricSpace.Defs

/-!
# Physical volume at dense completed centers

A continuous dense intrinsic-isometric marking transports the regular-center bound
with its exact constant. Completeness of the target is not needed for this step.
-/
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same physical pushforward measure has the exact regular-center lower bound
at every target center of a continuous dense intrinsic-isometric marking. -/
theorem intrinsic_pushforward_ball_volume_lower (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)] {S q : ℝ} (hS : 0 < S) (hq : 1 < q)
    (hrec : ∀ (p : M) (r : ℝ), 0 < r → r ≤ 1 →
      Real.rpow ((riemannianVolumeMeasure I M g)
        {z | riemannianEDistOf g p z < ENNReal.ofReal (r / 2)}).toReal (1 / q) ≤
        (5 * S / r ^ 2) * ((riemannianVolumeMeasure I M g)
          {z | riemannianEDistOf g p z < ENNReal.ofReal r}).toReal)
    {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ι : M → Y) (hι : Continuous ι) (hdense : DenseRange ι)
    (hdist : ∀ x z : M, edist (ι x) (ι z) = riemannianEDistOf g x z) :
    let μ := riemannianVolumeMeasure I M g
    let ν := Measure.map ι μ
    IsFiniteMeasure ν ∧ ν univ = μ univ ∧
      ∀ (y : Y) (r : ℝ), 0 < r → r ≤ 1 →
        ENNReal.ofReal
          ((Real.rpow (5 * S) (-(q / (q - 1))) *
            Real.rpow 2 (-(2 * q / (q - 1) ^ 2))) * Real.rpow r (2 * q / (q - 1))) ≤
          ν (Metric.eball y (ENNReal.ofReal r)) := by
  let μ := riemannianVolumeMeasure I M g
  let ν := Measure.map ι μ
  have hm : Measurable ι := hι.measurable
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  · intro y r hr hr1
    let c := Real.rpow (5 * S) (-(q / (q - 1))) *
      Real.rpow 2 (-(2 * q / (q - 1) ^ 2))
    let N := 2 * q / (q - 1)
    have hsmall (s : ℝ) (hs : 0 < s) (hsr : s < r) :
        c * Real.rpow s N ≤ (ν (Metric.eball y (ENNReal.ofReal r))).toReal := by
      obtain ⟨p, hp⟩ := hdense.exists_mem_open Metric.isOpen_eball
        ⟨y, Metric.mem_eball_self (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsr))⟩
      have hsub : {z | riemannianEDistOf g p z < ENNReal.ofReal s} ⊆
          ι ⁻¹' Metric.eball y (ENNReal.ofReal r) := by
        intro z hz
        change edist (ι z) y < ENNReal.ofReal r
        calc
          edist (ι z) y ≤ edist (ι z) (ι p) + edist (ι p) y := edist_triangle _ _ _
          _ < ENNReal.ofReal s + ENNReal.ofReal (r - s) :=
            ENNReal.add_lt_add (by rwa [edist_comm, hdist]) hp
          _ = ENNReal.ofReal r := by
            rw [← ENNReal.ofReal_add hs.le (sub_nonneg.mpr hsr.le)]
            congr 1
            ring
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
      have h := intrinsic_ball_volume_lower_of_dyadic_recurrence g hS hq hrec p hs
        (hsr.le.trans hr1)
      change ENNReal.ofReal (c * Real.rpow s N) ≤ _ at h
      refine h.trans ?_
      change μ {z | riemannianEDistOf g p z < ENNReal.ofReal s} ≤
        (μ.map ι) (Metric.eball y (ENNReal.ofReal r))
      rw [Measure.map_apply hm Metric.isOpen_eball.measurableSet]
      exact measure_mono hsub
    have hcont : ContinuousAt (fun s : ℝ => c * Real.rpow s N) r := by
      simpa only [Real.rpow_eq_pow] using
        (Real.continuousAt_rpow_const r N (.inl hr.ne')).const_mul c
    have ht : Tendsto (fun s : ℝ => c * Real.rpow s N) (𝓝[<] r)
        (𝓝 (c * Real.rpow r N)) := hcont.tendsto.mono_left inf_le_left
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    exact le_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin,
        (show Ioi (0 : ℝ) ∈ 𝓝[<] r from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr))]
        with s hs₁ hs₂
      exact hsmall s hs₂ hs₁)

end DifferentialGeometry.Geometry.Measure
