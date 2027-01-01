/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionWeakGradientLimit
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionEnergyLimit
import CheegerColdingNaber.Geometry.RicciLimit.OriginalUnitGramErrors
import CheegerColdingNaber.Geometry.Metric.WeakGradientDualLower
import CheegerColdingNaber.Analysis.Sobolev.ScalarH10WeakSupport
import CheegerColdingNaber.Geometry.Measure.BallProbabilityLp

/-! Coordinate dual energy tests for arbitrary canonical H1 zero weak limits. -/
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

/-- Every bounded scalar-weak canonical H1 zero source sequence has every
smooth-coordinate dual lower energy test. The scalar limit is arbitrary;
no representation of it as a coordinate function or limit first-variation
identity is assumed. Identifying the supremum of these restricted tests with
full relaxed energy requires additional geometric information. -/
theorem eventually_original_coordinate_h10_dual_energy_ge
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
    {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ)
    {ν : ProbabilityMeasure Z}
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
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
      2 * (-(∫ y, f y * ∑ α : Fin k,
        fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
          (F (j y)) (EuclideanSpace.single α 1) ∂μ)) -
      (∫ z, ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)) - ε ≤
      ‖tensorCovGradL2Compl (g i) 0 0 (a i)‖ ^ 2 /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ b hb hbNorm hbTests
  let v (i : ℕ) : M i → ℝ := tensorH1ScalarLpNoncompact (g i) (a i)
  have hB (i : ℕ) : MeasurableSet (riemannianBallOf (g i) (o i) 1) :=
    (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const).measurableSet
  choose G hweak hGmem hsourceZero hsource using fun i =>
    scalarH10_exists_weak_gradient_zero_off (g i) (hB i) (a i) (ha i)
  let A := ∫ z, ∑ α : Fin k,
    (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)
  have hGram := tendsto_original_unit_gram_errors M g hg o δ hδzero hRic q hGi hG
  have href : Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
      (g i).inner x (gradFun (g i) (ψ ∘ q i) x) (gradFun (g i) (ψ ∘ q i) x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 A) := by
    simpa only [A, one_mul, pow_two, ContinuousMap.const_apply] using!
      tendsto_coordinate_composition_weighted_pairing M g hg o zero_lt_one q
        (fun i => by simpa only [mul_one] using hq i) (fun i => e i) (fun i => (e i).continuous)
        hF hclose hGram hμ
        ψ ψ hψ hψ (ContinuousMap.const Z 1)
  have hdir := tendsto_coordinate_composition_weak_gradient_pairing M g hg o zero_lt_one
    q (fun i => by simpa only [mul_one] using hq i)
    (fun i α x hx => hharm i α x (by simpa only [mul_one] using hx))
    (fun i => e i) (fun i => (e i).continuous) hF hclose v G μ j f
    hweak hGmem hsourceZero hGram b hb hbNorm hbTests ψ hψ
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) 1
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) 1)
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 2) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) 2 := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (zero_le_one : (0 : ℝ) ≤ 1) |>.mpr (by norm_num))
  have hint (i : ℕ) (a₀ b₀ : M i → ℝ)
      (ha : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a₀ (riemannianBallOf (g i) (o i) 2))
      (hb₀ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b₀ (riemannianBallOf (g i) (o i) 2)) :
      Integrable (fun x : K i => (g i).inner x (gradFun (g i) a₀ x) (gradFun (g i) b₀ x))
        (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _) :=
    (((contMDiffOn_inner_gradFun (g i) (hU i) ha hb₀).continuousOn.mono
      (hKU i)).domRestrict).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψq (i : ℕ) := hψ.contMDiff.comp_contMDiffOn (hq i)
  have hvint (i : ℕ) : Integrable (fun x : K i => (g i).inner x (G i x) (G i x))
      (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _) := by
    have hm := memLp_ballProbability_of_memLp (g i) (hg i) (o i) zero_lt_one (hGmem i)
    have hs := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
    simpa only [Real.sq_sqrt (metric_inner_self_nonneg (g i) _ _)] using hs
  have hcrossint (i : ℕ) := (integral_ballProbability_weak_gradient_eq_neg_laplacian
    (g i) (hg i) (o i) zero_lt_one
    (by simpa only [mul_one] using hψq i) (hweak i) (hGmem i) (hsourceZero i)).1
  have henergy (i : ℕ) : (∫ x : K i, (g i).inner x (G i x) (G i x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)) =
      ‖tensorCovGradL2Compl (g i) 0 0 (a i)‖ ^ 2 /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) := by
    rw [integral_riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one
      (fun x => (g i).inner x (G i x) (G i x)), hsource i]
    simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, measureReal_def, div_eq_mul_inv, mul_comm]
  have hlower := eventually_integral_metric_energy_ge_of_dual_pairing M g (X := fun i => K i)
    (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
    (fun _ => Subtype.val) G (fun i => gradFun (g i) (ψ ∘ q i)) (A := A)
    hvint (fun i => hint i _ _ (hψq i) (hψq i)) hcrossint href hdir
  simpa only [henergy] using hlower
end DifferentialGeometry
