/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.ParallelLineSplitting

/-! # The common-section dual hypothesis follows from the genuine Ricci flow equation -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Ricci annihilation of a common field makes its metric dual exactly independent of time. -/
theorem centeredLimit_flow_dual_eq_of_Ricci_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : Set ℝ} (hTopen : IsOpen T) (hTc : IsPreconnected T) (hT : T ⊆ D.regular)
    (V : (y : M) → TangentSpace I y) {U : Set M}
    (hRic : ∀ t ∈ T, ∀ y ∈ U, ∀ w : TangentSpace I y,
      ricciTensor (S.base.metric t) y (V y) w = 0)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) {y : M} (hy : y ∈ U)
    (w : TangentSpace I y) :
    (S.base.metric t).inner y (V y) w = (S.base.metric t₀).inner y (V y) w := by
  have hd (r : ℝ) (hr : r ∈ T) :
      HasDerivAt (fun s => (S.base.metric s).inner y (V y) w) 0 r := by
    have hh := metricDerivAt S hS ⟨r, hT hr⟩ y (V y) w
    simpa only [SolutionOn.family_metric, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, hRic r hr y hy w, mul_zero] using hh
  exact hTopen.is_const_of_deriv_eq_zero hTc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) ht ht₀

end RicciFlow.VolumeDichotomy
