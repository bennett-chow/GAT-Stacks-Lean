/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectContinuity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # The actual kernel's intrinsic shrinking-soliton defect -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Squared norm of `Ric + Hess f - g/(2τ)` for the canonical kernel
potential, measured by the actual earlier-slice metric. -/
def kernelSolitonDefectSq (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s T : ℝ) (p x : M) : ℝ :=
  normSq0S (g s) x 2 (metricRicciAt (g s) x +
    hessTensorAt (g s) (kernelPotential g K s T p) x -
      (1 / (2 * (T - s))) • metricTensor0S (g s) x)

omit [T2Space M] [CompactSpace M] in
/-- The actual defect square is nonnegative. -/
theorem kernelSolitonDefectSq_nonneg (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s T : ℝ) (p x : M) : 0 ≤ kernelSolitonDefectSq g K s T p x :=
  normSq0S_nonneg _ _ _ _

variable [I.Boundaryless]

/-- On every closed time band strictly before the pole, the actual soliton
defect square is jointly continuous, including the earliest slab face. -/
theorem kernelSolitonDefectSq_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) :
    ContinuousOn (fun q : ℝ × M ↦ kernelSolitonDefectSq S.family.metric K q.1 T p q.2)
      (Icc s d ×ˢ univ) := by
  have htime : Icc s d ⊆ Ico a T := fun _ ht ↦ ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hm := hg.contMDiffOn.mono (prod_mono
    (show Icc s d ⊆ Icc a b from fun _ ht ↦ ⟨(htime ht).1, (htime ht).2.le.trans hTb⟩)
    Subset.rfl)
  have hmetric := hS.smoothMetric.metricTensor_cont.mono hcarrier
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x ↦ metricRicciAt (S.family.metric t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono (prod_mono htime Subset.rfl)
  exact ricciHessian_shift_sq_continuousOn S.family.metric (uniqueDiffOn_Icc hsd)
    hm hmetric hRic (fun t ↦ kernelPotential S.family.metric K t T p) hf
    (fun t ↦ 1 / (2 * (T - t)))
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun t ht ↦ mul_ne_zero (by norm_num) (sub_pos.mpr (ht.2.trans_lt hdT)).ne'))

end RicciFlow.Bamler.Entropy
