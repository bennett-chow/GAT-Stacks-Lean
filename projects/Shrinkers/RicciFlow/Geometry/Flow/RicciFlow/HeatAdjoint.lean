/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatAdjoint
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-!
# The actual Ricci-flow heat adjoint

The Ricci equation gives volume rate `-R`, so the evolving-volume heat adjoint
is `-∂t - Δ + R`. If the scalar test is supported in the regular time interval,
this equality holds everywhere: its value is zero at all other times. No PDE
extension, test differentiability, compactness or sign assumption is needed
for this algebraic specialization.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Geometry.Flow
open RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The actual Ricci equation identifies the volume rate at a regular time. -/
theorem heatAdjoint_eq_ricci_at
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (ζ : ℝ → M → ℝ) (x : M) :
    heatAdjoint S.base.metric ζ t x = -deriv (fun s => ζ s x) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (ζ t) x +
        metricScalarAt (S.base.metric t) x * ζ t x := by
  have hpde : ∀ (y : M) (v w : TangentSpace I y),
      HasDerivAt (fun s => (S.base.metric s).inner y v w)
        (-2 * ricciTensor (S.base.metric t) y v w) t := by
    intro y v w
    have hd := metricDerivAt S hS ⟨t, ht⟩ y v w
    change HasDerivAt (fun s => (S.base.metric s).inner y v w)
      (-2 * S.ricciAt t y (vec2 v w)) t at hd
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hd
  unfold heatAdjoint
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow S.base.metric hpde x]
  ring

/-- Supported tests give the Ricci adjoint formula at every time without extending the PDE. -/
theorem heatAdjoint_eq_ricci_of_support
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {ζ : ℝ → M → ℝ} (hζs : tsupport (Function.uncurry ζ) ⊆ D.regular ×ˢ univ)
    (t : ℝ) (x : M) :
    heatAdjoint S.base.metric ζ t x = -deriv (fun s => ζ s x) t -
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (ζ t) x +
        metricScalarAt (S.base.metric t) x * ζ t x := by
  by_cases ht : t ∈ D.regular
  · exact heatAdjoint_eq_ricci_at S hS ht ζ x
  · have hz : ζ t x = 0 := by
      by_contra hn
      have hs : (t, x) ∈ tsupport (Function.uncurry ζ) :=
        subset_tsupport (Function.uncurry ζ)
          (show (t, x) ∈ Function.support (Function.uncurry ζ) from hn)
      exact ht (hζs hs).1
    simp only [heatAdjoint, hz, mul_zero, sub_zero, add_zero]


end RicciFlow.Geometry.Flow
