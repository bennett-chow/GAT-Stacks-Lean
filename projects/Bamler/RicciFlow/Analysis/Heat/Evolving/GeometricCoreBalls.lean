/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelCore
import RicciFlow.Geometry.Metric.CoreBallVolume
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Reference balls and volumes for the same retained closed kernel cores -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The retained product embedding proves both exact ambient ball equality
and equality of the original canonical reference-ball volumes. -/
theorem ClosedKernelCore.reference_ball_geometry
    (A : ClosedKernelCore.{u} J g a b L C)
    (j : A.N → M × ℝ) (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j)
    (c : ℝ) (hgraph : ∀ x : A.source, j (A.core x).val = (x.val, c))
    (hinduced : ∀ t, A.metric t = immersionInducedMetric
      ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (t : ℝ) (p : A.source) {r : ℝ}
    (hball : riemannianBallOf (g t) p.val r ⊆ A.source) :
    riemannianBallOf (A.metric t) (A.core p).val r =
      (fun x : A.source => (A.core x).val) ''
        {x : A.source | x.val ∈ riemannianBallOf (g t) p.val r} ∧
    riemannianVolumeMeasure J A.N (A.metric t)
        (riemannianBallOf (A.metric t) (A.core p).val r) =
      riemannianVolumeMeasure I M (g t) (riemannianBallOf (g t) p.val r) := by
  have hc (x y : A.N) : riemannianEDistOf (g t) (j x).1 (j y).1 ≤
      riemannianEDistOf (A.metric t) x y := by
    rw [hinduced t]
    exact riemannianEDistOf_fst_le_immersionInducedMetric_prod (g t)
      (euclideanMetric (E := ℝ)) hj.isImmersion x y
  exact ⟨riemannianBallOf_eq_core_image_of_product_sheet (g t) (A.metric t)
      A.source A.target A.core (A.pullback t) hj.contMDiff.continuous
      hj.isEmbedding.injective c hgraph hc p hball,
    volume_riemannianBallOf_eq_of_product_sheet (g t) (A.metric t)
      A.source A.target A.core (A.pullback t) hj.contMDiff.continuous
      hj.isEmbedding.injective c hgraph hc p hball⟩

end RicciFlow.Analysis.Heat.Evolving
