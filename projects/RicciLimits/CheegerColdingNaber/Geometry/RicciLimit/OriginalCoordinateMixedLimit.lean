/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalJointWeakGreen
import CheegerColdingNaber.MeasureTheory.CoordinateGreenRigidity
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Sharp coordinate energy gives all-index mixed-gradient limits without injectivity. -/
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

/-- For a smooth interior coordinate function, sharp source energy and the
actual limit first variations identify every mixed-gradient weak sublimit.
Thus all ambient tests converge along every original index, without assuming
that the limit coordinate map is injective. -/
theorem tendsto_original_coordinate_mixed_gradients_all_indices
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
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hvc : ∀ i, HasCompactSupport (v i))
    (hvs : ∀ i, tsupport (v i) ⊆ riemannianBallOf (g i) (o i) 1)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) 1, Z))
    {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - F (e i x)‖ < ε)
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (j : Y → Z) (hj : Continuous j) (f : Lp ℝ 2 μ)
    {ν : ProbabilityMeasure Z} (hmap : MeasurePreserving j μ (ν : Measure Z))
    (p : Y) (r : ℝ)
    (hfirst : ∀ η : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 1 η →
      (∀ᵐ x ∂μ, r ≤ dist x p → η (F (j x)) = 0) →
      ∀ α : Fin k, (∫ x, fderiv ℝ η (F (j x)) (EuclideanSpace.single α 1) ∂μ) = 0)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hzero : ∀ᵐ x ∂μ, r ≤ dist x p → ψ (F (j x)) = 0)
    (hf : f =ᵐ[μ] fun x => ψ (F (j x))) :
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
          (riemannianBallOf (g i) (o i) 1)) ≤ (∫ z, ∑ α : Fin k,
          (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)) + ε) →
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) 1
      zero_lt_one : Measure _),
    (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) 1 => v i x) →
    (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
    (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i =>
      ∫ x : riemannianClosedBallOf (g i) (o i) 1,
        (g i).inner x (gradFun (g i) (fun y => q i y α) x)
          (gradFun (g i) (v i) x) * T (e i x)
        ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ z, fderiv ℝ ψ (F z) (EuclideanSpace.single α 1) * T z
        ∂(ν : Measure Z))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ henergy b hb hbNorm hbTests α T
  let A := ∫ z, ∑ β : Fin k,
    (fderiv ℝ ψ (F z) (EuclideanSpace.single β 1)) ^ 2 ∂(ν : Measure Z)
  have hA : 0 ≤ A := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨σ, w, _, hw, hweak, hgreen⟩ :=
    exists_original_joint_weak_coefficients_with_coordinate_green
      (fun i => M (ns i)) (fun i => g (ns i)) (fun i => hg (ns i)) (fun i => o (ns i)) hn k
      (fun i => δ (ns i)) (fun i => hδ (ns i)) (hδzero.comp hns) (fun i => hRic (ns i))
      (fun i => q (ns i)) (fun i => v (ns i)) (fun i => hq (ns i))
      (fun i => hharm (ns i)) (fun i => hv (ns i)) (fun i => hvc (ns i))
      (fun i => hvs (ns i)) (fun i => e (ns i)) hF
      (fun ε hε => hns.eventually (hclose ε hε)) μ j f hA
      (fun i => hGi (ns i)) (fun i => hG (ns i)) (hμ.comp hns)
      (fun ε hε => hns.eventually (henergy ε hε)) (fun i => b (ns i))
      (fun i => hb (ns i))
      (by obtain ⟨B, hB⟩ := hbNorm; exact ⟨B, hns.eventually hB⟩)
      (fun S => (hbTests S).comp hns)
  have heq := coordinate_green_coefficients_eq_of_first_variation (ν : Measure Z) μ j hj
    hmap ⟨F, hF⟩ p r hfirst hψ hzero f hf w hw hgreen
  have hint : (∫ z, w α z * T z ∂(ν : Measure Z)) =
      ∫ z, fderiv ℝ ψ (F z) (EuclideanSpace.single α 1) * T z ∂(ν : Measure Z) := by
    rw [heq α]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (ν : Measure Z) (𝕜 := ℝ)
      ⟨fun z => fderiv ℝ ψ (F z) (EuclideanSpace.single α 1),
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hF⟩] with z hz
    exact congrArg (fun a : ℝ => a * T z) (show _ = _ from hz)
  refine ⟨σ, ?_⟩
  simpa only [hint] using hweak α T
end DifferentialGeometry
