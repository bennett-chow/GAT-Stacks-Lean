/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ClosedDistanceSupport
import RicciFlow.Analysis.Parabolic.QuarticBarrier

/-!
# Actual distance cutoffs on closed Ricci-flow time slabs

The local Ricci upper bound produces the upper support; no support or heat
operator inequality is assumed of the actual distance. Tests are from past
times, including the closed terminal endpoint.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff

namespace DifferentialGeometry.PDE.RicciFlow
open Bundle RicciFlow.Analysis.Heat.Evolving
open Geometry.Riemannian Geometry.Curvature Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
theorem distance_quarticCutoff_barrier_subsolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b R A w K : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (O : M) (hR : 0 < R) (hRA : R ≤ A) (hw : 0 < w) (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal R →
        ∀ v : TangentSpace I y, ricciTensor (S.base.metric t) y v v ≤
          K * (S.base.metric t).inner y v v) :
    let B := 2*(Module.finrank ℝ E-1 : ℝ)*Analysis.CutoffProfile.derivBound^2/R+K*R
    let C := (B*w+3)^2/(2*w^2)
    IsBarrierHeatSubsolutionOn S.base.metric
      (fun s y => Real.exp (-C*(s-a)) *
        Real.quarticCutoff (((riemannianEDistOf (S.base.metric s) O y).toReal-A)/w)) a b ∧
    IsViscosityHeatSubsolutionOn S.base.metric
      (fun s y => Real.exp (-C*(s-a)) *
        Real.quarticCutoff (((riemannianEDistOf (S.base.metric s) O y).toReal-A)/w)) a b := by
  let B := 2*(Module.finrank ℝ E-1 : ℝ)*Analysis.CutoffProfile.derivBound^2/R+K*R
  have hn : 0 ≤ (Module.finrank ℝ E-1 : ℝ) := by
    have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn' : (1:ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hdjoint := hg.continuousOn_distance hab.le
  have hd : ContinuousOn (fun p : ℝ × M =>
      (riemannianEDistOf (S.base.metric p.1) O p.2).toReal) (Icc a b ×ˢ univ) :=
    hdjoint.comp (f := fun p : ℝ × M => (p.1,O,p.2)) (by fun_prop) (fun p hp => ⟨hp.1,mem_univ _⟩)
  have hbar : IsBarrierHeatSubsolutionOn S.base.metric
      (fun s y => Real.exp (-((B*w+3)^2/(2*w^2))*(s-a)) *
        Real.quarticCutoff (((riemannianEDistOf (S.base.metric s) O y).toReal-A)/w)) a b := by
    apply isBarrierHeatSubsolutionOn_quarticCutoff S.base.metric _ hw hB hd
    intro t ht x hx _
    obtain ⟨ρ, hjoint, hρx, _, hupper, _, _, _, _, hunit, hbound⟩ :=
      exists_joint_distance_upper_support_Icc_of_ricci_le_on_ball S hS hab hslab hreg hg
        ht O hR hK (hRic t ht) x (hRA.trans hx)
    refine ⟨ρ, hjoint, hρx, hunit, hbound, ?_⟩
    have hsnd : Tendsto (Prod.snd : ℝ × M → M)
        (𝓝[{p | p.1 ∈ Icc a b}] (t, x)) (𝓝 x) :=
      continuous_snd.continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [hsnd.eventually hupper, self_mem_nhdsWithin] with p hp htime
    exact hp p.1 htime
  exact ⟨hbar, hbar.isViscosityHeatSubsolutionOn⟩

theorem distance_quarticCutoff_subsolution
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b R A w K : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (O : M) (hR : 0 < R) (hRA : R ≤ A) (hw : 0 < w) (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ y : M,
      riemannianEDistOf (S.base.metric t) O y < ENNReal.ofReal R →
        ∀ v : TangentSpace I y, ricciTensor (S.base.metric t) y v v ≤
          K * (S.base.metric t).inner y v v) :
    let B := 2*(Module.finrank ℝ E-1 : ℝ)*Analysis.CutoffProfile.derivBound^2/R+K*R
    let C := (B*w+3)^2/(2*w^2)
    IsViscosityHeatSubsolutionOn S.base.metric
      (fun s y => Real.exp (-C*(s-a)) *
        Real.quarticCutoff (((riemannianEDistOf (S.base.metric s) O y).toReal-A)/w)) a b := by
  exact (distance_quarticCutoff_barrier_subsolution S hS hab hslab hreg hg O
    hR hRA hw hK hRic).2
end DifferentialGeometry.PDE.RicciFlow
