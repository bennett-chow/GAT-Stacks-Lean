/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionCongr
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionCriterion
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScalingRegularity
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionScaling
import RicciFlow.Geometry.Metric.Family.Scaling

/-! # Parabolic scaling of the full original heat-kernel contract

The density is the literal existing rescaledKernel. Its actual integral
evolutions solve the transformed heat equation; canonical uniqueness then
gives all kernel laws on the physical domain, including endpoint laws.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The original local metric-extension hypothesis is preserved at both
endpoints by positive parabolic scaling, even on a degenerate slab. -/
theorem MetricFamilyLocallySmoothOn.rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {a b c : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hc : 0 < c) (t₀ : ℝ) :
    MetricFamilyLocallySmoothOn (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) := by
  have htime (r : ℝ) : t₀ + c * (r - t₀) / c = r := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  apply RicciFlow.Geometry.Metric.Family.LocallySmoothOn.scale_reparametrize
    hg hc (contDiff_const.add (contDiff_id.div_const c))
  intro t ht
  constructor
  · rw [← htime a]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right ht.1 hc.le)
  · rw [← htime b]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right ht.2 hc.le)

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The literal parabolically rescaled density satisfies all fifteen
fields of the original heat-kernel contract on the transformed slab.
No Ricci equation or additional analytic-output contract is assumed. -/
theorem IsEvolvingHeatKernel.rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (hc : 0 < c) (t₀ : ℝ) :
    IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀))
      (rescaledKernel (Module.finrank ℝ E) K c t₀) := by
  have htime (r : ℝ) : t₀ + c * (r - t₀) / c = r := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hback (r : ℝ) : c * (t₀ + r / c - t₀) = r := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  have hsmooth := kernelSmoothOn_parabolic_rescale hK.smooth (Module.finrank ℝ E) c hc t₀
  apply isEvolvingHeatKernel_of_continuousEarlier_of_solvesContinuousData
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hab t₀) hc) (hg.rescaled hc t₀)
  · intro s t has hst htb x
    exact (hsmooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  · intro s hs φ hφ
    have hsold : t₀ + s / c ∈ Ico a b := by
      constructor
      · rw [← htime a]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hs.1 hc.le)
      · rw [← htime b]
        exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right hs.2 hc)
    have hu := (hK.solvesContinuousData _ hsold φ hφ).rescaled hc t₀
    rw [hback] at hu
    apply hu.congr hs.2.le
    intro t _ x
    have he := kernelEvolution_rescaled g K hc t₀ (t₀ + s / c) (t₀ + t / c) φ x
    simpa only [hback] using he

end RicciFlow.Analysis.Heat.Evolving
