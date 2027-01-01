/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularHeatInitialData
import RicciFlow.VolumeDichotomy.ClosedRegularHeatTrace

/-! # Classical evolution of regular initial data on the original transition kernels

Bamler III v2, Theorem 15.28(d), subtracts the heat evolution of the bounded
regular initial trace before the weighted energy argument.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} (F : MetricFlow.{u} (Iio h))

/-- On every later regular chart the original transition integrals of the
zero-extended trace solve the classical heat equation. -/
theorem regularTraceKernelEvolution_has_chart (s : Iio h) (u : F.Slice s → ℝ)
    (hu : ContinuousOn u {x | F.HasLocalDimension ⟨s, x⟩ 4})
    {C : ℝ} (hC : ∀ x, F.HasLocalDimension ⟨s, x⟩ 4 → |u x| ≤ C)
    (w : F.SpaceTime) (hsw : s < w.time) (hw : F.HasLocalDimension w 4) :
    HasFourRegularHeatChart F s (regularTraceKernelEvolution F s u) w := by
  classical
  obtain ⟨φ, hd, htimes, hwφ⟩ := hw
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds w.time.2)] at htimes
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem htimes (Ioi_mem_nhds (show (s : ℝ) < w.time from hsw)))
  let J := Ioo l r
  have hφ : J ⊆ φ.times := fun t ht => (hsub ht).1
  have hs (t : ℝ) (ht : t ∈ J) : (s : ℝ) ≤ t := (hsub ht).2.le
  obtain ⟨c, hlc, hcw⟩ := exists_between hl
  obtain ⟨d, hwd, hdr⟩ := exists_between hr
  have hcd := hcw.trans hwd
  have hband (t : ℝ) (ht : t ∈ Icc c d) : t ∈ J :=
    ⟨hlc.trans_le ht.1, ht.2.trans_lt hdr⟩
  let U := {x : F.Slice s | F.HasLocalDimension ⟨s, x⟩ 4}
  have hmU : MeasurableSet U := (isOpen_four_regular_slice F s).measurableSet
  let f := U.indicator u
  have hm : Measurable f := hu.measurable_piecewise continuous_const.continuousOn hmU
  have hb (x : F.Slice s) : ‖f x‖ ≤ |C| := by
    by_cases hx : x ∈ U
    · simpa only [f, indicator_of_mem hx, Real.norm_eq_abs] using (hC x hx).trans (le_abs_self C)
    · simp [f, hx]
  let I := Iio h ∩ Ici (s : ℝ)
  let hI : I ⊆ Iio h := inter_subset_left
  let s₀ : I := ⟨s, s.2, self_mem_Ici⟩
  let q (t : I) : s₀ ≤ t := t.2.2
  let A := heatFlowOfInitial (F.restrict hI) s₀ q f hm |C| hb
  let hj : J ⊆ I := fun t ht => ⟨φ.times_subset (hφ ht), hs t ht⟩
  let V := A.restrict (F.restrict hI) hj
  let v (t : ℝ) (x : φ.Carrier) := if ht : t ∈ J then
    V.value ⟨t, ht⟩ (φ.slice ⟨t, hφ ht⟩ x) else 0
  have hcJ := hband c ⟨le_rfl, hcd.le⟩
  have hdJ := hband d ⟨hcd.le, le_rfl⟩
  refine ⟨φ, hd, hwφ, c, d, hcd.le, fun t ht => hφ (hband t ht), v, (hsub hcJ).2,
    ⟨hcw, hwd⟩, ?_, ?_⟩
  · intro t ht x
    have ht' := hband t ht
    have st : s ≤ (φ.toSpaceTime (x, ⟨t, hφ ht'⟩)).time := hs t ht'
    simp only [v, dite_eq_left ht', regularTraceKernelEvolution, dite_eq_left st]
    change (∫ y, f y ∂F.kernel s _ (hs t ht') _) = _
    exact integral_indicator (f := u) hmU
  · apply φ.heat J hφ ordConnected_Ioo _ V _ v _ c hcJ d hdJ hcd.le
    · intro t ht
      obtain ⟨b, hlb, hbt⟩ := exists_between ht.1
      exact ⟨b, ⟨hlb, hbt.trans ht.2⟩, hbt⟩
    · refine ⟨|C|, fun t x => ?_⟩
      let μ := F.kernel s ⟨t, (hj t.2).1⟩ (hs t t.2) x
      let : IsProbabilityMeasure μ := (F.kernelProbability s _ (hs t t.2) x).property
      change |∫ y, f y ∂μ| ≤ |C|
      simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hb))
    · intro t ht x
      simp [v, ht]

/-- The canonical evolution of the original bounded regular trace has both
the right trace and the classical heat equation on the four-dimensional regular part. -/
theorem regularTraceKernelEvolution_classical {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (s : Iio h) (u : F.Slice s → ℝ) (hu : ContinuousOn u {x | F.HasLocalDimension ⟨s, x⟩ 4})
    {C : ℝ} (hb : ∀ x, F.HasLocalDimension ⟨s, x⟩ 4 → |u x| ≤ C) :
    ClassicalHeatOnFourRegularPart F s (regularTraceKernelEvolution F s u) := by
  apply classicalHeatOnFourRegularPart_of_initial_trace
  · intro x hx
    exact (regularTraceKernelEvolution_continuousWithinAt_initial F hH s u hu hb x hx).mono
      (fun _ h => h.1)
  · exact regularTraceKernelEvolution_has_chart F s u hu hb

end RicciFlow.VolumeDichotomy
