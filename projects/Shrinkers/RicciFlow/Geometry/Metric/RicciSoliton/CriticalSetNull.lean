/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.CriticalSetNull
import RicciFlow.Analysis.Manifold.Coarea.NullCriticalDistribution
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # The critical-level measure boundary for normalized shrinkers

At a critical point the normalization gives R=f, while the trace soliton
equation gives Δf=dim/2-R. Thus critical points above height dim/2 have
nonzero Laplacian and zero ambient volume. Coarea then gives absolute
continuity of the actual potential's volume distribution above that height.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Critical points above half the dimension have zero Riemannian volume in
an actual normalized shrinking gradient Ricci soliton. -/
theorem normalizedGradientRicciSoliton_volume_critical_above_half_dim_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {x | ((n + 1 : ℕ) : ℝ) / 2 < f x ∧ mfderiv I 𝓘(ℝ, ℝ) f x = 0} = 0 := by
  apply measure_mono_null _
    (RicciFlow.Analysis.Manifold.volume_critical_nonzero_laplacian_eq_zero g f.contMDiff)
  intro x hx
  refine ⟨hx.2, ?_⟩
  intro hlap
  have hnorm := hsol.2.2 x
  rw [normGradSqFun_eq_zero_iff.mpr hx.2, add_zero] at hnorm
  have htrace := gradientRicciSoliton_trace hsol.2.1 x
  have hident : laplacian (LeviCivita g) g f x = ΔG g f x := by
    convert laplacian_levi_eq g f.contMDiff x using 1
    congr 1
  rw [← hident] at htrace
  rw [hlap, add_zero, mul_one, finrank_euclideanSpace_fin] at htrace
  exact (ne_of_gt hx.1) (hnorm.symm.trans htrace)

/-- The potential's actual volume distribution above half the dimension is
absolutely continuous with respect to Lebesgue measure. Properness is not
needed for this measure statement; finiteness on compact bands is separate. -/
theorem normalizedGradientRicciSoliton_map_volume_above_half_dim_absolutelyContinuous
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) :
    ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
      {x | ((n + 1 : ℕ) : ℝ) / 2 < f x}).map f ≪ volume := by
  apply RicciFlow.Analysis.Manifold.Coarea.map_volume_restrict_absolutelyContinuous_of_critical_null
    g f.contMDiff (isOpen_lt continuous_const f.contMDiff.continuous).measurableSet
  exact normalizedGradientRicciSoliton_volume_critical_above_half_dim_eq_zero hsol

end DifferentialGeometry.Geometry
