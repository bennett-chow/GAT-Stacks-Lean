/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Analysis.Heat.Evolving.KernelLocalIsometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm

/-! # Literal almost-static tests under an actual metric covering pullback

The actual supplied lifted kernel pushes forward to the actual base kernel by
heat uniqueness. The Ricci norm and scalar are the genuine local pullbacks.
Consequently the printed almost-static test transports with the SAME tolerance,
including its unnormalized scalar mean. Kernel existence is not assumed proved
by this transport theorem.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [CompactSpace M] [CompactSpace N] in
private theorem ricci_normSq_localPullMetric
    (g : SmoothRiemannianMetric I M) (π : N → M)
    (hπ : IsLocalDiffeomorph I I ∞ π) (y : N) :
    normSq0S (localPullMetric g π hπ) y 2 (metricRicciAt (localPullMetric g π hπ) y) =
      normSq0S g (π y) 2 (metricRicciAt g (π y)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Geometry.Tensor.normSq0S_iterCov_localPullMetric g π hπ
    (metricRicci (localPullMetric g π hπ)) (metricRicci g)
    (fun z v => Geometry.Tensor.metricRicciAt_localPullMetric g π hπ z v) 0 y

/-- The actual integrated Ricci energy is unchanged under the metric pullback,
with the same physical time band, radius and supplied pole kernels. -/
theorem staticRicciEnergy_localPullback
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (π : N → M) (hπ : IsLocalDiffeomorph I I ∞ π)
    {K : KernelFunction M} {KLift : KernelFunction N} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hLift : IsEvolvingHeatKernel (S.localPullback π hπ).base.metric a b KLift)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (q : N) :
    staticRicciEnergy (S.localPullback π hπ).base.metric KLift T ε r q =
      staticRicciEnergy S.base.metric K T ε r (π q) := by
  unfold staticRicciEnergy
  congr 1
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have htT := ht.2.trans_lt (splitting_time_order (T := T) hε.1 hε.2 hr).2
  have hmap := hK.map_conjugateKernelMeasure_of_local_isometry hLift (has.trans ht.1)
    htT hTb hπ.contMDiff (hπ.isLocalDiffeomorphOn univ)
    (fun s _ => localPullMetric_inner (S.base.metric s) π hπ) q
  have hc : Continuous (fun x => normSq0S (S.base.metric t) x 2
      (metricRicciAt (S.base.metric t) x)) :=
    (Tensor.RSTensor.normSq0S_smooth (S.base.metric t) (metricRicci (S.base.metric t))).continuous
  calc
    _ = ∫⁻ y, ENNReal.ofReal (normSq0S (S.base.metric t) (π y) 2
        (metricRicciAt (S.base.metric t) (π y))) ∂_ := by
      apply lintegral_congr
      intro y
      rw [SolutionOn.localPullback_metric, ricci_normSq_localPullMetric]
    _ = _ := by
      dsimp only
      rw [← hmap]
      exact (lintegral_map (ENNReal.continuous_ofReal.comp hc).measurable
        hπ.contMDiff.continuous.measurable).symm

/-- The literal almost-static predicate lifts without changing the tolerance.
The lifted source is the actual canonical metric pullback on the ENTIRE original
carrier, and its full supplied kernel is explicit. -/
theorem IsAlmostStatic.localPullback
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    (π : N → M) (hπ : IsLocalDiffeomorph I I ∞ π)
    {K : KernelFunction M} {KLift : KernelFunction N} {a b T ε r : ℝ} {q : N}
    (h : IsAlmostStatic S K T ε r (π q))
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hLift : IsEvolvingHeatKernel (S.localPullback π hπ).base.metric a b KLift)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b) :
    IsAlmostStatic (S.localPullback π hπ) KLift T ε r q := by
  refine ⟨h.epsilon_pos, h.epsilon_lt_one, h.radius_pos, h.time_domain, ?_, ?_, ?_⟩
  · rw [staticRicciEnergy_localPullback S π hπ hK hLift has hTb
      ⟨h.epsilon_pos, h.epsilon_lt_one⟩ h.radius_pos q]
    exact h.ricci_energy
  · intro t ht
    have htT := ht.2.trans_lt
      (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
    have hmap := hK.map_conjugateKernelMeasure_of_local_isometry hLift (has.trans ht.1)
      htT hTb hπ.contMDiff (hπ.isLocalDiffeomorphOn univ)
      (fun s _ => localPullMetric_inner (S.base.metric s) π hπ) q
    have heq : (∫ y, metricScalarAt ((S.localPullback π hπ).base.metric t) y
        ∂conjugateKernelMeasure (S.localPullback π hπ).base.metric KLift T q t) =
        ∫ x, metricScalarAt (S.base.metric t) x
          ∂conjugateKernelMeasure S.base.metric K T (π q) t := by
      simp only [SolutionOn.localPullback_metric, metricScalarAt_localPull]
      rw [← hmap]
      exact (integral_map hπ.contMDiff.continuous.measurable.aemeasurable
        (metricScalar_smooth (S.base.metric t)).continuous.aestronglyMeasurable).symm
    rw [heq]
    exact h.scalar_upper t ht
  · intro t ht y
    simpa only [SolutionOn.localPullback_metric, metricScalarAt_localPull] using
      h.scalar_lower t ht (π y)

end RicciFlow.Bamler.Structure
