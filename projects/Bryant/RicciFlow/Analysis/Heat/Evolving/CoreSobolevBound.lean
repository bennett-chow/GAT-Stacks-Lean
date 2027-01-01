/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GeometricCoreBalls
import RicciFlow.Geometry.Metric.CoreSobolevTransfer

/-! # The original local Sobolev bound on a retained reference ball -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric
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
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original ball Sobolev inequality transfers to the actual retained cap
ball, preserving the coefficient and its canonical reference volume exactly. -/
theorem ClosedKernelCore.sobolev_bound_on_reference_ball
    (A : ClosedKernelCore.{u} J g a b L C)
    (j : A.N → M × ℝ) (hj : IsSmoothEmbedding J (I.prod 𝓘(ℝ, ℝ)) ∞ j)
    (c : ℝ) (hgraph : ∀ x : A.source, j (A.core x).val = (x.val, c))
    (hinduced : ∀ v, A.metric v = immersionInducedMetric
      ((g v).prod (euclideanMetric (E := ℝ))) hj.isImmersion)
    (σ : ℝ) (x : A.source) {r S : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (hn : 2 < n)
    (hball : riemannianBallOf (g σ) x.val (2 * r) ⊆ A.source)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf (g σ) x.val (2 * r) →
      (∫ z, |f z| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))
        ∂riemannianVolumeMeasure I M (g σ)) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure I M (g σ)).real
          (riemannianBallOf (g σ) x.val r)) ^ (2 / (n : ℝ))) *
        ((∫ z, (g σ).inner z (gradientFun (g σ) f z)
          (gradientFun (g σ) f z) ∂riemannianVolumeMeasure I M (g σ)) +
          (r ^ 2)⁻¹ * ∫ z, f z ^ 2 ∂riemannianVolumeMeasure I M (g σ))) :
    ∀ f : A.N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ riemannianBallOf (A.metric σ) (A.core x).val (2 * r) →
      (∫ z, |f z| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))
        ∂riemannianVolumeMeasure J A.N (A.metric σ)) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      (S * r ^ 2 /
        ((riemannianVolumeMeasure J A.N (A.metric σ)).real
          (riemannianBallOf (A.metric σ) (A.core x).val r)) ^ (2 / (n : ℝ))) *
        ((∫ z, (A.metric σ).inner z (gradientFun (A.metric σ) f z)
          (gradientFun (A.metric σ) f z) ∂riemannianVolumeMeasure J A.N (A.metric σ)) +
          (r ^ 2)⁻¹ * ∫ z, f z ^ 2 ∂riemannianVolumeMeasure J A.N (A.metric σ)) := by
  have hballs := (A.reference_ball_geometry j hj c hgraph hinduced σ x hball).1
  have hsmall : riemannianBallOf (g σ) x.val r ⊆ A.source :=
    (riemannianBallOf_mono (g σ) x.val (by linarith : r ≤ 2 * r)).trans hball
  have hvol := (A.reference_ball_geometry j hj c hgraph hinduced σ x hsmall).2
  have hreal := congrArg ENNReal.toReal hvol
  change (riemannianVolumeMeasure J A.N (A.metric σ)).real
    (riemannianBallOf (A.metric σ) (A.core x).val r) =
    (riemannianVolumeMeasure I M (g σ)).real (riemannianBallOf (g σ) x.val r) at hreal
  rw [hreal]
  apply sobolev_inequality_on_core_image (g σ) (A.metric σ) A.source A.target A.core
    (A.pullback σ) (S := riemannianBallOf (g σ) x.val (2 * r))
  · rw [hballs]
    rintro _ ⟨z, _, rfl⟩
    exact (A.core z).property
  · intro y hy
    rw [hballs] at hy
    obtain ⟨z, hz, he⟩ := hy
    have heq : A.core z = y := Subtype.ext he
    rw [← heq, A.core.symm_apply_apply]
    exact hz
  · have hnR : (2 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (by positivity) (sub_pos.mpr hnR)
  · exact hsob

end RicciFlow.Analysis.Heat.Evolving
