/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallWeakGradientCompactTest
import CheegerColdingNaber.MeasureTheory.MeanSquareWeakTests
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Weak gradient limits against compact tests with strongly convergent Laplacians. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Strong Laplacian convergence of compact smooth tests transports the actual
weak gradient pairing of any bounded scalar-weak sequence with a global L2
weak gradient. The source functions need not vanish outside the ball. -/
theorem tendsto_compact_test_weak_gradient_pairing
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (u : ∀ i, M i → ℝ) (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i))
    (huc : ∀ i, HasCompactSupport (u i))
    (huB : ∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) R)
    {Z : Type*} [TopologicalSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) R, Z)) (L : C(Z, ℝ))
    (v : ∀ i, M i → ℝ) (G : ∀ i, ∀ x : M i, TangentSpace I x)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, HasWeakRiemannianGradLp (g i) (v i) (G i)) →
    (∀ i, MemLp (v i) 2 (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, MemLp (fun x => Real.sqrt ((g i).inner x (G i x) (G i x))) 2
      (riemannianVolumeMeasure I (M i) (g i))) →
    Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
      (laplacian (LeviCivita (g i)) (g i) (u i) x - L (e i x)) ^ 2
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
      atTop (𝓝 0) →
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _),
    (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) R => v i x) →
    (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
    (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
      atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
      (g i).inner x (G i x) (gradFun (g i) (u i) x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
      atTop (𝓝 (-∫ y, f y * L (j y) ∂μ)) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hweak hv hGmem hLap b hb hbNorm hbTests
  obtain ⟨B, hB⟩ := hbNorm
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let a (i : ℕ) : C(K i, ℝ) := ⟨fun x =>
    laplacian (LeviCivita (g i)) (g i) (u i) x,
    (((contMDiffOn_laplacian_leviCivita (g i) isOpen_univ
      (hu i).contMDiffOn).continuousOn.mono (subset_univ _)).domRestrict)⟩
  have hproduct := tendsto_integral_mul_of_mean_square_and_scalar_tests
    (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR)
    e a L hLap b μ j f hB hbTests
  apply hproduct.neg.congr'
  apply Eventually.of_forall
  intro i
  have hgreen := (integral_ballProbability_weak_gradient_compact_test_eq_neg_laplacian
    (g i) (hg i) (o i) hR (hu i) (huc i) (huB i) (hweak i) (hv i) (hGmem i)).2.2
  have hright : (∫ x, b i x * a i x
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) =
      ∫ x : K i, v i x * laplacian (LeviCivita (g i)) (g i) (u i) x
        ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) := by
    apply integral_congr_ae
    filter_upwards [hb i] with x hx
    rw [hx]
    rfl
  exact (congrArg Neg.neg hright).trans hgreen.symm
end DifferentialGeometry
