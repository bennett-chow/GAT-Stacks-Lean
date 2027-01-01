/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.MixedGradientWeakLimit
import CheegerColdingNaber.Analysis.Elliptic.OriginalRadiusGradientExcess

/-! Original harmonic balls produce actual mixed-gradient weak limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original B8 harmonic hypotheses supply the vanishing gradient excess used
to extract sharp scalar weak limits of all mixed gradients on B1. No pointwise
gradient bound, source L2 representative, or weak-limit coefficient is assumed. -/
theorem exists_original_harmonic_mixed_gradient_weak_limits
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {ι : Type*} [Countable ι] (q : ∀ i, ι → M i → ℝ) (v : ∀ i, M i → ℝ)
    (hq : ∀ i α, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (q i α) (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) 8 →
      laplacian (LeviCivita (g i)) (g i) (q i α) x = 0)
    (hv : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i) (riemannianBallOf (g i) (o i) 2))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) 1, Z))
    {ν : ProbabilityMeasure Z} {A : ℝ} (hA : 0 ≤ A) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i α, IntegrableOn (fun x => (normGradSqFun (g i) (q i α) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α, (∫ x in riemannianBallOf (g i) (o i) 8,
      (normGradSqFun (g i) (q i α) x - 1) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map
      (e i)) atTop (𝓝 ν) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ((∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (v i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) 1)) ≤ A + ε) →
    ∃ (σ : ℕ → ℕ) (w : ι → Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧
      (∀ α, ‖w α‖ ^ 2 ≤ A) ∧
      ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
        ∫ x : riemannianClosedBallOf (g (σ i)) (o (σ i)) 1,
          (g (σ i)).inner x (gradFun (g (σ i)) (q (σ i) α) x)
            (gradFun (g (σ i)) (v (σ i)) x) * T (e (σ i) x)
          ∂(riemannianBallProbability (g (σ i)) (hg (σ i)) (o (σ i)) 1
            zero_lt_one : Measure _)) atTop (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ henergy
  have hex (α : ι) := exists_nonneg_original_radius_gradient_excess
    M g hg o hn (fun _ => 4) (by norm_num) κ hκ hκzero
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num,
      show (4 : ℝ) ^ 2 = 16 by norm_num] using hRic)
    (fun i => q i α)
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using fun i => hq i α)
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using fun i => hharm i α)
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using fun i => hGi i α)
    (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using fun i => hG i α)
  choose b _ hbzero hb using hex
  apply exists_mixed_gradient_weak_limits_of_energy_bound M g hg o zero_lt_one q v
    (fun i α => (hq i α).mono (fun x hx => hx.trans_le
      (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) * 1 ≤ 8))))
    (by simpa only [mul_one] using hv)
    (B := fun i α => 1 + b α i) ?_ ?_ e hA hμ henergy
  · intro i α x hx
    exact (hb α i x (hx.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).mpr
        (by norm_num : (1 : ℝ) < 4)))).1
  · intro α
    simpa only [add_zero] using tendsto_const_nhds.add (hbzero α)
end DifferentialGeometry
