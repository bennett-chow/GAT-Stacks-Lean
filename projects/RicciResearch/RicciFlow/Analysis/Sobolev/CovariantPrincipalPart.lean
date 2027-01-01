/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantJetOperator
import RicciFlow.Geometry.Metric.CometricFamily
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricFamilyRegularity
import DifferentialGeometry.Geometry.Operator.MetricTraceOrthonormalFrame

/-!
# The evolving metric in the principal part of a tensor operator

With a fixed background connection, the principal part is the trace of its
second covariant derivative using the evolving inverse metric. This file
constructs that Sobolev operator and proves its continuity in the evolving
metric. Connection-difference and curvature terms are lower-order and are
not included in this principal part.
-/

noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The coefficient's double contraction is the intrinsic metric trace on
its first two covariant slots. -/
theorem cometricDoubleTraceFib_eq_metricTrace
    (g : SmoothRiemannianMetric I M) (p : ℕ) (x : M)
    (A : Tensor0SSpace (p + 2) I x) (slots : Fin p → TangentSpace I x) :
    cometricDoubleTraceFib g p x A slots = metricTraceFirstTwo0SAt g A slots := by
  rw [cometricDoubleTraceFib_eq_orthoFrame_diag g p x
    (mem_smoothOrthoFrameNeighborhood_self x),
    metricTraceFirstTwo0SAt_eq_sum_smoothOrthoFrame]
  rw [Tensor0SSpace.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Trace of the fixed background Hessian using the second metric. -/
def covariantPrincipalPartHs (g0 g1 : SmoothRiemannianMetric I M) (p n : ℕ) :
    TensorHs g0 0 p ((n : ℝ) + 2) →L[ℝ] TensorHs g0 0 p (n : ℝ) :=
  covariantJetOperatorHs g0 p p 2 n (secondMetricCometricDoubleTraceField g0 g1 p)

/-- The principal part agrees with the smooth coefficient applied to the
actual second covariant derivative on the dense smooth core. -/
theorem covariantPrincipalPartHs_apply_ccTensorToHs
    (g0 g1 : SmoothRiemannianMetric I M) (p n : ℕ) (W : SmoothCcTensor g0 0 p) :
    covariantPrincipalPartHs g0 g1 p n (ccTensorToHs g0 p ((n : ℝ) + 2) W) =
      ccTensorToHs g0 p (n : ℝ)
        (operatorFieldApply g0 (p + 2) p (secondMetricCometricDoubleTraceField g0 g1 p)
          (iteratedCovGrad g0 0 p 2 W)) :=
  covariantJetOperatorHs_apply_ccTensorToHs g0 p p 2 n _ W

/-- Joint metric smoothness on any time set gives operator-norm continuity
of the principal part on that set, including its closed endpoints. -/
theorem covariantPrincipalPartHs_continuousOn_of_joint
    (g0 : SmoothRiemannianMetric I M) (p n : ℕ)
    (g : ℝ → SmoothRiemannianMetric I M) {S : Set ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (univ ×ˢ S)) :
    ContinuousOn (fun t => covariantPrincipalPartHs g0 (g t) p n) S := by
  apply covariantJetOperatorHs_continuousOn
  exact RicciFlow.Geometry.Metric.cometricDoubleTraceFib_jointContMDiffOn g hg p

/-- On each regular time interval, the evolving inverse metric gives a
continuous principal operator between fixed background Sobolev spaces. -/
theorem covariantPrincipalPartHs_continuousOn
    (g0 : SmoothRiemannianMetric I M) (p n : ℕ)
    {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun t => covariantPrincipalPartHs g0 (g t) p n) D.regular := by
  apply covariantPrincipalPartHs_continuousOn_of_joint
  exact (hg.metricCLMSection_contMDiffOn Subset.rfl).comp
    (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun q hq => ⟨hq.2, hq.1⟩)

/-- The principal perturbation tends to zero in operator norm when the
moving metric approaches the reference time in a smooth metric family. -/
theorem covariantPrincipalPartHs_sub_tendsto_zero
    (p n : ℕ) {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g) {t : ℝ} (ht : t ∈ D.regular) :
    Tendsto (fun q => covariantPrincipalPartHs (g t) (g q) p n -
      covariantPrincipalPartHs (g t) (g t) p n) (𝓝 t) (𝓝 0) := by
  have hc := ((covariantPrincipalPartHs_continuousOn (g t) p n g hg) t ht).continuousAt
    (D.regular_isOpen.mem_nhds ht)
  simpa only [sub_self] using hc.tendsto.sub
    (tendsto_const_nhds (x := covariantPrincipalPartHs (g t) (g t) p n))

end RicciFlow.Analysis.Sobolev
