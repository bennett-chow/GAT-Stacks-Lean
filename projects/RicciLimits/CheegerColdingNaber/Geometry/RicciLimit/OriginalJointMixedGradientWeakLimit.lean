/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.MixedGradientJointWeakLimit
import CheegerColdingNaber.Analysis.Elliptic.OriginalVectorOperatorLimit

/-! Original harmonic Gram control gives sharp joint mixed-gradient weak energy. -/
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

/-- Original B2 harmonic Gram hypotheses give canonical mixed-gradient weak
limits with joint energy bounded by the source recovery energy. The sharp
operator bound is derived from the original errors, not supplied. -/
theorem exists_original_harmonic_joint_mixed_gradient_weak_limits
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)))
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k)) (v : ∀ i, M i → ℝ)
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0)
    (hv : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v i) (riemannianBallOf (g i) (o i) 2))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) 1, Z))
    {ν : ProbabilityMeasure Z} {A : ℝ} (hA : 0 ≤ A) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i α β, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 2,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map
      (e i)) atTop (𝓝 ν) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ((∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (v i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) 1)) ≤ A + ε) →
    ∃ (σ : ℕ → ℕ) (w : Fin k → Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧
      (∑ α, ‖w α‖ ^ 2 ≤ A) ∧
      ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
        ∫ x : riemannianClosedBallOf (g (σ i)) (o (σ i)) 1,
          (g (σ i)).inner x (gradFun (g (σ i)) (fun y => q (σ i) y α) x)
            (gradFun (g (σ i)) (v (σ i)) x) * T (e (σ i) x)
          ∂(riemannianBallProbability (g (σ i)) (hg (σ i)) (o (σ i)) 1
            zero_lt_one : Measure _)) atTop (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ henergy
  let : ∀ i, RiemannianBundle (TangentSpace I : M i → Type _) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  have hop := eventually_original_vector_operator_le_one_add M g hg o hn k
    δ hδ hδzero hRic q hq hharm hGi hG
  exact exists_mixed_gradient_weak_limits_with_joint_energy M g hg o zero_lt_one q v
    (by simpa only [mul_one] using hq) (by simpa only [mul_one] using hv)
    e hA hop hμ henergy
end DifferentialGeometry
