/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWeakChart

/-! # Weighted chart identity for an arbitrary earlier-slice observable -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] borelOf

/-- Cutting an observable down by a chart test and integrating against the
physical transition law gives precisely the local adjoint density pairing. -/
theorem integral_chart_weight_mul (hI : I.OrdConnected) (hl : ∀ t ∈ I, ∃ r ∈ I, r < t)
    (φ : F.RegularChart) (x : F.SpaceTime) (s : I) (hs : (s : ℝ) ∈ φ.openTimes)
    (hsx : s < x.time) (χ : φ.Carrier → ℝ) (U : F.Slice s → ℝ) :
    let e := φ.slice ⟨s,hs.1⟩
    let k := φ.chartValue (F.regularPartHeatKernel x) s
    (∫ y, Function.extend e χ 0 y * U y ∂F.kernel s x.time hsx.le x.point) =
      ∫ z, k z * (χ z * U (e z)) ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s) := by
  intro e k
  have := borelSpace_borelOf φ.Carrier
  let μ := F.kernel s x.time hsx.le x.point
  let m := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)
  let f := fun y => Function.extend e χ 0 y * U y
  have he : MeasurableEmbedding e := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s,hs.1⟩
    (isLeftAccumulationTime_of_leftOpen hI hl s.property)
  have hzero (y) (hy : y ∉ range e) : f y = 0 := by
    simp only [f,Function.extend_apply' _ _ _ hy,Pi.zero_apply,zero_mul]
  have hval (z) : f (e z) = χ z * U (e z) := by simp only [f,he.injective.extend_apply]
  have htk := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 s.property x.time.property hsx
  have hkd : k = φ.kernelDensity x s := funext (chartValue_regularPartHeatKernel hI hl φ x hs hsx)
  have hk : Continuous k := hkd ▸ φ.continuous_kernelDensity x htk
  have hn (z) : 0 ≤ k z := hkd ▸ φ.kernelDensity_nonneg x htk z
  have hd : μ.comap e = m.withDensity (fun z => ENNReal.ofReal (k z)) :=
    (φ.comap_kernel_eq_withDensity_kernelDensity x htk).trans (by rw [hkd])
  change (∫ y, f y ∂μ) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,← he.map_comap μ,he.integral_map,hd]
  simp only [hval]
  refine (integral_withDensity_eq_integral_toReal_smul (μ := m)
    (f := fun z => ENNReal.ofReal (k z)) (ENNReal.measurable_ofReal.comp hk.measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change (ENNReal.ofReal (k z)).toReal * _ = _
    rw [ENNReal.toReal_ofReal (hn z)])

end BryantBlueprint
