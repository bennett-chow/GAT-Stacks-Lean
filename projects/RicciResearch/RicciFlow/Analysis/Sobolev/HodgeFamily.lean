/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.HodgeOneForm
import RicciFlow.Geometry.Connection.CovariantDifferenceFamily
import RicciFlow.Geometry.Flow.RicciFlow.CoefficientRegularity

/-!
# Operator-norm continuity of the geometric Hodge coefficients

The intrinsic connection and curvature coefficients supply continuous
operators on fixed background Sobolev spaces. All time continuity is relative
to the given set, so the result applies directly on closed time slabs.
-/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Geometry.Connection RicciFlow.Geometry.Hodge RicciFlow.Geometry.Flow
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The complete first-order connection correction is continuous in operator
norm from H^(n+1) to H^n, including all supplied time endpoints. -/
theorem covariantLowerOrderHs_continuousOn_of_joint
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (p n : ℕ) :
    ContinuousOn (fun t => covariantLowerOrderHs g0 (g t) p n) S := by
  have hB (q m : ℕ) : ContinuousOn
      (fun t => appHs g0 q (q + 1) m (covariantDifferenceCoefficient g0 (g t) q)) S :=
    appHs_continuousOn_of_joint g0 q (q + 1) m _
      (covariantDifferenceFib_jointContMDiffOn g0 g hS hg q)
  have hT : ContinuousOn
      (fun t => appHs g0 (p + 2) p n (secondMetricCometricDoubleTraceField g0 (g t) p)) S :=
    appHs_continuousOn_of_joint g0 (p + 2) p n _
      (RicciFlow.Geometry.Metric.cometricDoubleTraceFib_jointContMDiffOn g hg p)
  unfold covariantLowerOrderHs
  dsimp only
  fun_prop

/-- For a smooth Ricci flow, the full Hodge lower-order coefficient is
operator-norm continuous on the entire time set, including closed endpoints. -/
theorem hodgeOneFormLowerOrderHs_continuousOn_of_flow
    (g0 : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S))
    (hflow : ∀ r ∈ S, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) S r) (n : ℕ) :
    ContinuousOn (fun t => hodgeOneFormLowerOrderHs g0 (g t) n) S := by
  have hL := covariantLowerOrderHs_continuousOn_of_joint g0 g hS hg 1 n
  have hR : ContinuousOn (fun t => appHs g0 1 1 n (ricciCovectorCoefficient g0 (g t))) S :=
    appHs_continuousOn_of_joint g0 1 1 n _
      (ricciCovectorFib_jointContMDiffOn_of_flow g hS hg hflow)
  exact hL.sub (hR.clm_comp continuousOn_const)

end RicciFlow.Analysis.Sobolev
