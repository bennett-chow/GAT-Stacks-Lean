/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.CompactTestWeakGradientLimit
import CheegerColdingNaber.Analysis.Sobolev.BallH1WeakEnergyBound
import CheegerColdingNaber.Geometry.Metric.WeakGradientDualLower

/-! Compact tests give dual lower energy bounds for canonical global H1 sequences. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection Analysis.Parabolic.TensorSpectral
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A compact smooth comparison sequence with convergent energy and strongly
convergent Laplacian gives a dual lower bound for any bounded scalar-weak
canonical global H1 sequence. No zero-boundary or exterior-energy hypothesis
is imposed on the source, and the scalar limit is arbitrary. -/
theorem eventually_compact_test_h1_dual_energy_ge
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) (a : ∀ i, TensorH1Compl (g i) 0 0)
    (u : ∀ i, M i → ℝ) (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i))
    (huc : ∀ i, HasCompactSupport (u i))
    (huB : ∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) R)
    {Z : Type*} [TopologicalSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) R, Z)) (L : C(Z, ℝ))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ)
    (A : ℝ) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
      (laplacian (LeviCivita (g i)) (g i) (u i) x - L (e i x)) ^ 2
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
      atTop (𝓝 0) →
    Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
      (g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
      atTop (𝓝 A) →
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _),
    (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) R => tensorH1ScalarLpNoncompact (g i) (a i) x) →
    (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
    (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
      atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      2 * (-∫ y, f y * L (j y) ∂μ) - A - ε ≤
        ‖tensorCovGradL2Compl (g i) 0 0 (a i)‖ ^ 2 /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hLap henergy b hb hbNorm hbTests
  let v (i : ℕ) : M i → ℝ := tensorH1ScalarLpNoncompact (g i) (a i)
  choose G hweak hGmem hGI hbound using fun i =>
    tensorH1_exists_normalized_ball_weak_energy_bound (g i) (hg i) (o i) hR (a i)
  have hv (i : ℕ) : MemLp (v i) 2 (riemannianVolumeMeasure I (M i) (g i)) :=
    Lp.memLp _
  have hdir := tendsto_compact_test_weak_gradient_pairing M g hg o hR
    u hu huc huB e L v G μ j f hweak hv hGmem hLap b hb hbNorm hbTests
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  have huI (i : ℕ) : Integrable (fun x : K i =>
      (g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x))
      (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) :=
    (((contMDiffOn_inner_gradFun (g i) isOpen_univ (hu i).contMDiffOn
      (hu i).contMDiffOn).continuousOn.mono (subset_univ _)).domRestrict)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcrossI (i : ℕ) := (integral_ballProbability_weak_gradient_compact_test_eq_neg_laplacian
    (g i) (hg i) (o i) hR (hu i) (huc i) (huB i) (hweak i) (hv i) (hGmem i)).1
  have hlower := eventually_integral_metric_energy_ge_of_dual_pairing M g (X := fun i => K i)
    (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
    (fun _ => Subtype.val) G (fun i => gradFun (g i) (u i)) hGI huI hcrossI henergy hdir
  intro ε hε
  filter_upwards [hlower ε hε] with i hi
  exact hi.trans (hbound i)
end DifferentialGeometry
