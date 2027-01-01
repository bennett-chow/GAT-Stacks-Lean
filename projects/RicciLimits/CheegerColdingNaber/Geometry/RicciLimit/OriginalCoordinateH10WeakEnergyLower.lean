/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateH10DualEnergyLower
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionEnergyLimit
import CheegerColdingNaber.Geometry.RicciLimit.OriginalUnitGramErrors
import CheegerColdingNaber.Geometry.Metric.WeakGradientEnergyLower
import CheegerColdingNaber.Analysis.Sobolev.CoordinateGreenIdentity
import CheegerColdingNaber.Analysis.Sobolev.ScalarH10WeakSupport
import CheegerColdingNaber.Geometry.Measure.BallProbabilityLp

/-! Sharp weak energy lower bounds for arbitrary canonical source H1 zero elements. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every bounded scalar-weak canonical H1 zero source sequence
converging to an interior smooth coordinate function has the sharp asymptotic
coordinate-energy lower bound. Source regularity and an energy upper bound
are not assumed; actual supported weak gradients are constructed internally. -/
theorem eventually_original_coordinate_h10_weak_energy_ge
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (k : ℕ)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)))
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (a : ∀ i, TensorH1Compl (g i) 0 0)
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0)
    (ha : ∀ i, a i ∈ scalarH10 (g i) (riemannianBallOf (g i) (o i) 1))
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
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) 1
      zero_lt_one : Measure _),
    (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) 1 => tensorH1ScalarLpNoncompact (g i) (a i) x) →
    (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
    (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ z, ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)) - ε ≤
      ‖tensorCovGradL2Compl (g i) 0 0 (a i)‖ ^ 2 /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ b hb hbNorm hbTests
  let A := ∫ z, ∑ α : Fin k,
    (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)
  have hgreen : A = -(∫ y, f y * ∑ α : Fin k,
      fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
        (F (j y)) (EuclideanSpace.single α 1) ∂μ) := by
    have hself := integral_coordinate_gradient_pairing_eq_neg_laplacian
      (μ := μ) (⟨F ∘ j, hF.comp hj⟩ : C(Y, EuclideanSpace ℝ (Fin k))) p r
      hfirst hψ hψ hzero
    have hcont : Continuous (fun z => ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2) :=
      continuous_finsetSum _ fun α _ =>
        (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hF).pow 2
    have htransport := integral_map_of_stronglyMeasurable (μ := μ)
      hmap.measurable hcont.stronglyMeasurable
    rw [hmap.map_eq] at htransport
    calc
      A = ∫ y, ∑ α : Fin k, (fderiv ℝ ψ (F (j y))
          (EuclideanSpace.single α 1)) ^ 2 ∂μ := htransport
      _ = -(∫ y, ψ (F (j y)) * ∑ α : Fin k,
          fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
            (F (j y)) (EuclideanSpace.single α 1) ∂μ) := by
        simpa only [pow_two] using! hself
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hf] with y hy
        rw [hy]
  have hlower := eventually_original_coordinate_h10_dual_energy_ge M g hg o k
    δ hδzero hRic q a hq hharm ha e hF hclose μ j f hψ hGi hG hμ b hb hbNorm hbTests
  rw [← hgreen] at hlower
  intro ε hε
  filter_upwards [hlower ε hε] with i hi
  change 2 * A - A - ε ≤ _ at hi
  change A - ε ≤ _
  linarith
end DifferentialGeometry
