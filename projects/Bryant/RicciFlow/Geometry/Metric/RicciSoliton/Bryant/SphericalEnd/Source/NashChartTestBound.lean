/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashChartMeasurable

/-! # The actual past probability dominates every nonnegative regular chart test -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] borelOf

/-- Embedded chart integrals of a bounded nonnegative potential test are
bounded by the full metric flow expectation on that same earlier slice. -/
theorem chart_potential_test_le (hI : I.OrdConnected)
    (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (φ : F.RegularChart) (x : F.SpaceTime)
    (s : I) (hs : (s : ℝ) ∈ φ.openTimes) (hsx : s < x.time)
    (n : ℕ) (τ : ℝ) (ψ : BoundedPotentialTest) :
    let u := fun y : F.Slice s => F.regularPartHeatKernel x ⟨s,y⟩
    let k := φ.chartValue (F.regularPartHeatKernel x) s
    (∫ z, k z * ψ.test (perelmanPotential n τ k z)
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)) ≤
      ∫ y, ψ.test (perelmanPotential n τ u y) ∂F.kernel s x.time hsx.le x.point := by
  intro u k
  have := borelSpace_borelOf φ.Carrier
  let μ := F.kernel s x.time hsx.le x.point
  let ν := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)
  let e := φ.slice ⟨s,hs.1⟩
  have he := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s,hs.1⟩
    (isLeftAccumulationTime_of_leftOpen hI hl s.property)
  let w := fun y => ψ.test (perelmanPotential n τ u y)
  have hm : Measurable (perelmanPotential n τ u) := (Real.measurable_log.comp
    ((measurable_regularPartHeatKernel_slice hI hl x s hsx).div_const _)).neg
  obtain ⟨C,hC⟩ := ψ.bounded
  have hi : Integrable w μ := Integrable.of_bound
    (ψ.continuous.measurable.comp hm).aestronglyMeasurable C (Eventually.of_forall fun y => by
      change ‖ψ.test _‖ ≤ C
      rw [Real.norm_eq_abs,abs_of_nonneg (ψ.nonneg _)]
      exact hC _)
  have hk (z) : k z = u (e z) := φ.chartValue_of_mem _ hs.1 z
  have hkm : Measurable k := by
    change Measurable (fun z => k z)
    simp only [hk]
    exact (measurable_regularPartHeatKernel_slice hI hl x s hsx).comp he.measurable
  have hkr := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2 s.property x.time.property hsx
  have hkn (z) : 0 ≤ k z := by
    rw [show k z = _ from chartValue_regularPartHeatKernel hI hl φ x hs hsx z]
    exact φ.kernelDensity_nonneg x hkr z
  have hrho : μ.comap e = ν.withDensity (fun z => ENNReal.ofReal (k z)) := by
    have hh := comap_kernel_eq_withDensity_regularPartHeatKernel hI hl φ x hs hsx
    rw [show k = fun z => F.regularPartHeatKernel x (φ.toSpaceTime (z,⟨s,hs.1⟩)) from
      funext fun z => φ.chartValue_of_mem _ hs.1 z]
    exact hh
  calc
    _ = ∫ z, w (e z) ∂ν.withDensity (fun z => ENNReal.ofReal (k z)) := by
      rw [integral_withDensity_eq_integral_toReal_smul (μ := ν)
        (f := fun z => ENNReal.ofReal (k z)) (ENNReal.measurable_ofReal.comp hkm)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun z => w (e z))]
      apply integral_congr_ae
      filter_upwards [] with z
      change k z * _ = (ENNReal.ofReal (k z)).toReal * _
      rw [ENNReal.toReal_ofReal (hkn z)]
      simp only [w,perelmanPotential,hk]
    _ = ∫ y in range e, w y ∂μ := by
      rw [← hrho,← he.map_comap μ,he.integral_map]
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => ψ.nonneg _)

end BryantBlueprint
