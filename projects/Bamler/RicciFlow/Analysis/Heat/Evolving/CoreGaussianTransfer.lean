/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelCorePullback
import RicciFlow.Geometry.Metric.Distance.BallPairSeparation

/-! # Gaussian bounds on the actual original geometry of a retained core -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A Gaussian bound for the actual cap kernel transfers to the original
reference distance and original reference-ball volumes. Only the two displayed
balls must lie in the retained source; no global cap Ricci bound is assumed. -/
theorem ClosedKernelCore.gaussian_bound_on_original_geometry
    (A : ClosedKernelCore.{u} J g a b L C)
    (j : A.N → M × ℝ) (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j)
    (c : ℝ) (hgraph : ∀ x : A.source, j (A.core x).val = (x.val, c))
    (hinduced : ∀ t, A.metric t = immersionInducedMetric
      ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ s t : ℝ) (x y : A.source) {r B D : ℝ} (hB : 0 ≤ B) (hD : 0 < D)
    (hxball : riemannianBallOf (g σ) x.val r ⊆ A.source)
    (hyball : riemannianBallOf (g σ) y.val r ⊆ A.source)
    (hbound : A.kernel (A.core x).val t (A.core y).val s ≤
      B / Real.sqrt
        ((riemannianVolumeMeasure J A.N (A.metric σ)).real
          (riemannianBallOf (A.metric σ) (A.core x).val r) *
        (riemannianVolumeMeasure J A.N (A.metric σ)).real
          (riemannianBallOf (A.metric σ) (A.core y).val r)) *
      Real.exp (-(riemannianEDistOf (A.metric σ) (A.core x).val (A.core y).val).toReal ^ 2 / D)) :
    A.pullbackKernel x.val t y.val s ≤
      B / Real.sqrt
        ((riemannianVolumeMeasure I M (g σ)).real (riemannianBallOf (g σ) x.val r) *
        (riemannianVolumeMeasure I M (g σ)).real (riemannianBallOf (g σ) y.val r)) *
      Real.exp (-(riemannianEDistOf (g σ) x.val y.val).toReal ^ 2 / D) := by
  rw [A.pullbackKernel_eq]
  have hxv := (A.reference_ball_geometry j hj c hgraph hinduced σ x hxball).2
  have hyv := (A.reference_ball_geometry j hj c hgraph hinduced σ y hyball).2
  have hdist : riemannianEDistOf (g σ) x.val y.val ≤
      riemannianEDistOf (A.metric σ) (A.core x).val (A.core y).val := by
    have hh := riemannianEDistOf_fst_le_immersionInducedMetric_prod (g σ)
      (euclideanMetric (E := ℝ)) hj.isImmersion (A.core x).val (A.core y).val
    rw [hgraph x, hgraph y, ← hinduced σ] at hh
    exact hh
  have hdreal := ENNReal.toReal_mono
    (riemannianEDistOf_ne_top (A.metric σ) (A.core x).val (A.core y).val) hdist
  have hsquare : (riemannianEDistOf (g σ) x.val y.val).toReal ^ 2 ≤
      (riemannianEDistOf (A.metric σ) (A.core x).val (A.core y).val).toReal ^ 2 :=
    sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg |>.mpr hdreal
  have he : Real.exp
      (-(riemannianEDistOf (A.metric σ) (A.core x).val (A.core y).val).toReal ^ 2 / D) ≤
      Real.exp (-(riemannianEDistOf (g σ) x.val y.val).toReal ^ 2 / D) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsquare) hD.le)
  simp only [Measure.real, hxv, hyv] at hbound ⊢
  exact hbound.trans (mul_le_mul_of_nonneg_left he (div_nonneg hB (Real.sqrt_nonneg _)))

end RicciFlow.Analysis.Heat.Evolving
