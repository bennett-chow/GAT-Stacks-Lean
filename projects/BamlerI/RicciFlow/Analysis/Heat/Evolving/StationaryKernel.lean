/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Analysis.Heat.Evolving.KernelUniformBound
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import RicciFlow.Analysis.Integration.Measure.SmoothCompactSeparation
import DifferentialGeometry.Analysis.Heat.Kernel.PointwiseForcing
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity

/-!
# Stationary evolving kernels and the spectral heat kernel

Smooth initial data identify the two constructions by actual heat uniqueness
and smooth test separation. The fixed metric then supplies a uniform bound with
the physical dimensional time power, including dimension one. Its constant may
depend on the metric and the finite time horizon.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem translated_scalarHeatFlow_isHeatSolution
    (g : SmoothRiemannianMetric I M) (F : SmoothScalar g)
    {s b : ℝ} (hsb : s ≤ b) :
    IsHeatSolution (fun _ => g) s b F.toFun
      (fun r x => scalarHeatFlow g (smoothToLp g F) (r - s) x) := by
  have hu := scalarHeatFlow_isHeatOnStationary_smoothInitial g F (sub_nonneg.mpr hsb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hu.jointCont.comp
      (show ContinuousOn (fun p : ℝ × M => (p.1 - s, p.2))
        (Icc s b ×ˢ (univ : Set M)) from
          ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn)
      (fun p hp => ⟨⟨sub_nonneg.mpr hp.1.1, sub_le_sub_right hp.1.2 s⟩, hp.2⟩)
  · intro r hr
    exact (hu.sliceSmooth (r - s)
      ⟨sub_nonneg.mpr hr.1.le, sub_le_sub_right hr.2.le s⟩).of_le (by simp)
  · intro r hr x
    have hd := (hu.equation (r - s)
      ⟨sub_pos.mpr hr.1, sub_lt_sub_right hr.2 s⟩ x).comp r
        ((hasDerivAt_id r).sub_const s)
    simpa only [Function.comp_def, id_eq, sliceLaplacian, laplacianAt, stationaryMetricFamily,
      ← LeviCivita_eq_leviCivitaConnectionOfMetric, zero_mul, add_zero, mul_one] using! hd
  · intro x
    simpa only [sub_self] using scalarHeatFlow_smoothInitial_zero_apply g F x

/-- Every supplied full heat kernel for a stationary metric equals the spectral
heat kernel at the actual time gap. The assertion includes both outer slab
endpoints and imposes no connectedness beyond the supplied kernel contract. -/
theorem IsEvolvingHeatKernel.eq_heatKernel_of_stationary
    (g : SmoothRiemannianMetric I M) {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel (fun _ => g) a b K)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    K x t y s = heatKernel g (t - s) x y := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  apply congrFun (RicciFlow.Analysis.Integration.Measure.eq_of_smooth_compact_integral_tests
    (I := I) (μ := riemannianVolumeMeasure I M g)
    (hK.smooth.continuous_earlier has hst htb x)
    (heatKernel_right_contMDiff g (sub_pos.mpr hst) x).continuous ?_) y
  intro φ hφ _
  let F : SmoothScalar g := ⟨φ, hφ⟩
  have hu := hK.uniqueContinuousData s ⟨has, hst.trans_le htb⟩ φ hφ.continuous
    _ (translated_scalarHeatFlow_isHeatSolution g F (hst.le.trans htb))
    t ⟨hst.le, htb⟩ x
  calc
    _ = scalarHeatFlow g (smoothToLp g F) (t - s) x := by
      simpa only [kernelEvolution, ite_eq_right hst.ne', sliceVolume] using hu.symm
    _ = _ := (integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow
      g F (sub_pos.mpr hst) x).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [CompactSpace M] in
private theorem stationary_locallySmooth (g : SmoothRiemannianMetric I M) (a b : ℝ) :
    MetricFamilyLocallySmoothOn (fun _ => g) a b := by
  intro p _
  exact ⟨univ, univ_mem, fun z => g.inner z.2,
    (g.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩

end RicciFlow.Analysis.Heat.Evolving

namespace DifferentialGeometry.Analysis.HeatEquation

open RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- On a fixed compact connected smooth metric and any finite time horizon, the
actual spectral heat kernel has one upper bound with the physical dimensional
time power. The constant is chosen before the positive time and both poles.
No Sobolev dimension, curvature bound, or supplied kernel bound is required. -/
theorem heatKernel_exists_uniform_power_bound
    (g : SmoothRiemannianMetric I M) (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ x y : M,
      heatKernel g t x y ≤ C * t ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
  let b := max T 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg := RicciFlow.Analysis.Heat.Evolving.stationary_locallySmooth g 0 b
  have hK := isEvolvingHeatKernel_compactHeatKernel (fun _ => g) hb hg
  obtain ⟨C, hC, hbound⟩ := hK.exists_uniform_normalized_bound hb hg
  refine ⟨C + 1, by positivity, ?_⟩
  intro t ht htT x y
  have htb : t ≤ b := htT.trans (le_max_left _ _)
  have he := hK.eq_heatKernel_of_stationary g le_rfl ht htb x y
  have hnorm := hbound 0 t le_rfl ht htb x y
  rw [he, sub_zero] at hnorm
  have hp := Real.rpow_pos_of_pos ht ((Module.finrank ℝ E : ℝ) / 2)
  have hle : heatKernel g t x y ≤ (C + 1) / t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ ≤ |heatKernel g t x y| * t ^ ((Module.finrank ℝ E : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hp.le
      _ ≤ C := by simpa only [mul_comm] using hnorm
      _ ≤ C + 1 := le_add_of_nonneg_right zero_le_one
  simpa only [Real.rpow_neg ht.le, div_eq_mul_inv] using hle

end DifferentialGeometry.Analysis.HeatEquation
