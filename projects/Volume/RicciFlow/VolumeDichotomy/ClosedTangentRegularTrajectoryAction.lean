/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution

/-! # The actual kernel-potential differential estimate along a backward curve

This is the differential input to Bamler III, arXiv v2, Lemma `Lem_LL_in_XX`,
equation `eq_K_lower_lem`. The derivative is with respect to the earlier physical
time; its minus sign converts it to backward age. The vector is the backward
curve velocity. The estimate uses the actual kernel, its proved evolution and
Perelman's proved Harnack sign, without assuming a heat-kernel lower bound.
-/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy
variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual closed-source Ricci kernel satisfies the curve-action differential
inequality at every interior earlier time and for every actual tangent vector.
No independent potential evolution or Harnack hypothesis is introduced. -/
theorem kernelPotential_backward_directional_action_inequality
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hs : s ∈ Ioo a T) (hTb : T ≤ b) (p x : M) (v : TangentSpace I x) :
    let F := kernelPotential S.base.metric K s T p
    2 * (T - s) * (-deriv (fun r => kernelPotential S.base.metric K r T p x) s +
        (S.base.metric s).inner x (gradientFun (S.base.metric s) F x) v) + F x ≤
      (T - s) * (metricScalarAt (S.base.metric s) x + (S.base.metric s).inner x v v) := by
  intro F
  have hτ : 0 < T - s := sub_pos.mpr hs.2
  have bracket := kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK
    hs.1.le hs.2 hTb p x
  change (T - s) * (2 * laplacian (LeviCivita (S.base.metric s)) (S.base.metric s) F x -
    normGradSqFun (S.base.metric s) F x + metricScalarAt (S.base.metric s) x) +
      F x - (Module.finrank ℝ E : ℝ) ≤ 0 at bracket
  have hd := kernelPotential_earlier_hasDerivAt S hS hflow hg hK hs hTb p x
  let G := gradientFun (S.base.metric s) F x
  have young : 2 * (S.base.metric s).inner x G v ≤
      normGradSqFun (S.base.metric s) F x + (S.base.metric s).inner x v v := by
    change 2 * (S.base.metric s).inner x G v ≤
      (S.base.metric s).inner x G G + (S.base.metric s).inner x v v
    have sq := metric_inner_self_nonneg (S.base.metric s) x (v - G)
    simp only [map_sub, sub_apply] at sq
    rw [(S.base.metric s).symm x v G] at sq
    linarith only [sq]
  have dimension : 2 * (T - s) *
      ((Module.finrank ℝ E : ℝ) / (2 * (T - s))) = (Module.finrank ℝ E : ℝ) := by
    field_simp [hτ.ne']
  rw [hd.deriv]
  dsimp only [sliceLaplacian]
  nlinarith only [bracket, dimension, mul_nonneg hτ.le (sub_nonneg.mpr young)]

end RicciFlow.VolumeDichotomy
