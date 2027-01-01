/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWeakPoleTests
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Weak point source for the intrinsic density on a single regular chart

The test is extended by zero off the chart image. Only its continuity at the
pole is needed in spacetime. The image may omit positive past probability.
-/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] borelOf

private theorem integral_extend_comap_zero {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {e : X → Y} (he : MeasurableEmbedding e) (μ : Measure Y)
    (f : X → ℝ) :
    (∫ y, Function.extend e f 0 y ∂μ) = ∫ z, f z ∂μ.comap e := by
  let g := Function.extend e f (0 : Y → ℝ)
  have hz : ∀ y ∉ range e, g y = 0 := fun y hy => Function.extend_apply' _ _ _ hy
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← he.map_comap μ,
    he.integral_map]
  simp only [g,he.injective.extend_apply]

/-- Bamler II, Theorem 9.12(f)'s intrinsic heat density attains its genuine
terminal Dirac mass locally on an arbitrary regular chart of an H-concentrated
flow. A bounded continuous chart test suffices. -/
theorem tendsto_regularChart_heat_test {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (φ : F.RegularChart)
    (p : φ.Carrier) (T : φ.times) {ι : Type*} {l : Filter ι} (r : ι → φ.times)
    (hr : ∀ i, (r i : ℝ) ∈ φ.openTimes) (hlt : ∀ i, r i < T)
    (ht : Tendsto (fun i => (r i : ℝ)) l (𝓝 (T : ℝ))) (f : φ.Carrier → ℝ)
    (hf : Continuous f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    let x := φ.toSpaceTime (p,T)
    Tendsto (fun i => ∫ z, φ.chartValue (F.regularPartHeatKernel x) (r i) z * f z
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (r i))) l (𝓝 (f p)) := by
  classical
  intro x
  have := borelSpace_borelOf φ.Carrier
  let w := Function.extend φ.toSpaceTime (fun q => f q.1) (0 : F.SpaceTime → ℝ)
  have won (q) : w (φ.toSpaceTime q) = f q.1 := φ.injective_toSpaceTime.extend_apply _ _ _
  have hcx : ContinuousAt w x := by
    rw [← φ.isOpenEmbedding_toSpaceTime.continuousAt_iff]
    simpa only [Function.comp_def,won] using (hf.comp continuous_fst).continuousAt (x := (p,T))
  have hb (z) : |w z| ≤ C := by
    by_cases hz : z ∈ range φ.toSpaceTime
    · obtain ⟨q,rfl⟩ := hz
      rw [won]
      exact hC _
    · rw [show w z = 0 from Function.extend_apply' _ _ _ hz,abs_zero]
      exact (abs_nonneg _).trans (hC p)
  let s (i : ι) : I := ⟨r i,φ.times_subset (r i).2⟩
  have he (i : ι) := φ.measurableEmbedding_slice_of_leftAccumulation (r i)
    (isLeftAccumulationTime_of_leftOpen hI hl (s i).property)
  have hslice (i : ι) (y : F.Slice (s i)) :
      w ⟨s i,y⟩ = Function.extend (φ.slice (r i)) f 0 y := by
    by_cases hy : y ∈ range (φ.slice (r i))
    · obtain ⟨z,rfl⟩ := hy
      exact (won (z,r i)).trans ((φ.injective_slice _).extend_apply _ _ _).symm
    · have hz : (⟨s i,y⟩ : F.SpaceTime) ∉ range φ.toSpaceTime :=
        fun ⟨q,hq⟩ => hy ⟨q.1,(φ.eq_slice_of_toSpaceTime_eq hq).2⟩
      rw [Function.extend_apply' _ _ _ hy]
      exact Function.extend_apply' _ _ _ hz
  have htest := tendsto_integral_kernel_to_pole hF x
    (isLeftAccumulationTime_of_leftOpen hI hl x.time.property) s (fun i => (hlt i).le)
    ht w hcx hb (fun i => by
      simp only [hslice]
      exact (he i).measurable_extend hf.measurable measurable_const)
  rw [won (p,T)] at htest
  apply htest.congr
  intro i
  let μ := F.kernel (s i) x.time (hlt i).le x.point
  let m := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric (r i))
  let k := φ.chartValue (F.regularPartHeatKernel x) (r i)
  have hk := φ.mem_kernelTimes_of_mem_nhdsWithin hI (hr i).2 (s i).property x.time.property (hlt i)
  have hkd : k = φ.kernelDensity x (r i) :=
    funext (chartValue_regularPartHeatKernel hI hl φ x (hr i) (hlt i))
  have hkc : Continuous k := hkd ▸ φ.continuous_kernelDensity x hk
  have hkn (y) : 0 ≤ k y := hkd ▸ φ.kernelDensity_nonneg x hk y
  have hrho : μ.comap (φ.slice (r i)) = m.withDensity (fun z => ENNReal.ofReal (k z)) :=
    φ.comap_kernel_eq_withDensity_kernelDensity x hk |>.trans (by rw [hkd])
  change (∫ y, w ⟨s i,y⟩ ∂μ) = ∫ z, k z * f z ∂m
  simp only [hslice]
  rw [integral_extend_comap_zero (he i),hrho]
  refine (integral_withDensity_eq_integral_toReal_smul (μ := m)
    (ENNReal.measurable_ofReal.comp hkc.measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun y => by
    change (ENNReal.ofReal (k y)).toReal * _ = _
    rw [ENNReal.toReal_ofReal (hkn y)])

end BryantBlueprint
