/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatBochner
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Manifold.ChartJetTimeDerivative

/-! # Joint smoothness of the actual heat Hessian square under Ricci flow -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The intrinsic Hessian square of an actual smooth Ricci-flow heat solution
is jointly smooth on the open time slab. Its coordinate formula is
identified with the intrinsic tensor norm through the scalar Bochner identity. -/
theorem contMDiffOn_heat_hessianFrobeniusSq
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartHessFrobeniusSq (g p.1) (u p.1) p.2)
      (Ioo a b ×ˢ univ) := by
  let F := fun r => normGradSqFun (g r) (u r)
  have hg := hflow.metric_local_extension.contMDiffOn.mono
    (prod_mono_left Ioo_subset_Icc_self)
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry F) (Ioo a b ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hg hu
  have hL := contMDiffOn_laplacian_of_joint_metric_within_normed g hg hF
  have hD : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => F r p.2) p.1) (Ioo a b ×ˢ univ) :=
    contMDiffOn_infty.mpr fun n =>
      ChartedSpace.contMDiffOn_time_derivative isOpen_Ioo n (hF.of_le (by simp))
  apply ((hL.sub hD).div_const 2).congr
  intro p hp
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.1) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨hp.1, mem_univ y⟩)
  have hm (v z : TangentSpace I p.2) :
      HasDerivAt (fun r => (g r).inner p.2 v z)
        (-2 * metricRicciAt (g p.1) p.2 (vec2 v z)) p.1 := by
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact (hflow.equation p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 v z).hasDerivAt
      (Icc_mem_nhds hp.1.1 hp.1.2)
  have hb := heat_norm_gradient_evolution_ricci isOpen_Ioo hp.1 g
    (hu.of_le (by simp)) hs p.2 hm (heq p.1 hp.1)
  have hh := hessSec_normSq (g p.1) hs p.2
  change normSq0S (g p.1) p.2 2
    (hessianSec (metricCov (g p.1)) (metricCov_smooth (g p.1)) (u p.1) hs p.2) = _ at hh
  rw [hh] at hb
  change deriv (fun r => F r p.2) p.1 -
    laplacian (LeviCivita (g p.1)) (g p.1) (F p.1) p.2 =
      -2 * chartHessFrobeniusSq (g p.1) (u p.1) p.2 at hb
  change chartHessFrobeniusSq (g p.1) (u p.1) p.2 = _
  linarith only [hb]

end RicciFlow.Geometry.Operator
