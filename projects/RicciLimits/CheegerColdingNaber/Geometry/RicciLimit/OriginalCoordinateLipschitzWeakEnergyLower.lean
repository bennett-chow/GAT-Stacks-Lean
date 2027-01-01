/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionLipschitzDirichletLimit
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionEnergyLimit
import CheegerColdingNaber.Geometry.RicciLimit.OriginalUnitGramErrors
import CheegerColdingNaber.Geometry.Metric.GradientEnergyLower
import CheegerColdingNaber.Geometry.Measure.BallProbabilityIntegrable
import CheegerColdingNaber.Analysis.Sobolev.GradientEnergyMeasurability
import CheegerColdingNaber.Analysis.Sobolev.CoordinateGreenIdentity

/-! Weak energy lower bounds for compact intrinsic Lipschitz source competitors. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every bounded scalar-weak compactly supported Lipschitz source sequence
converging to an interior smooth coordinate function has the sharp asymptotic
coordinate-energy lower bound. Neither a source energy upper bound nor a uniform
Lipschitz constant is assumed. -/
theorem eventually_original_coordinate_lipschitz_weak_energy_ge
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
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k)) (v : ∀ i, M i → ℝ)
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0)
    (L₀ : ℕ → ℝ≥0)
    (hv : ∀ i x y, edist (v i x) (v i y) ≤
      (L₀ i : ℝ≥0∞) * riemannianEDistOf (g i) x y)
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
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) 1
      zero_lt_one : Measure _),
    (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)]
      fun x : riemannianClosedBallOf (g i) (o i) 1 => v i x) →
    (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
    (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ z, ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)) - ε ≤
      ∫ x : riemannianClosedBallOf (g i) (o i) 1,
        (g i).inner x (gradFun (g i) (v i) x) (gradFun (g i) (v i) x)
        ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ b hb hbNorm hbTests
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
  have hdir := tendsto_coordinate_composition_lipschitz_dirichlet_pairing M g hg o zero_lt_one
    q (fun i => by simpa only [mul_one] using hq i)
    (fun i α x hx => hharm i α x (by simpa only [mul_one] using hx))
    (fun i => e i) (fun i => (e i).continuous) hF hclose v L₀ hv hvc hvs μ j f
    hGram b hb hbNorm hbTests ψ hψ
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
  have hpair : Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
      (g i).inner x (gradFun (g i) (v i) x) (gradFun (g i) (ψ ∘ q i) x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 A) := by
    rw [hgreen]
    apply hdir.congr'
    apply Eventually.of_forall
    intro i
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (g i).symm x _ _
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
  have hvint (i : ℕ) : Integrable (fun x : K i =>
      (g i).inner x (gradFun (g i) (v i) x) (gradFun (g i) (v i) x))
      (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _) := by
    exact integrable_ballProbability_of_integrable (g i) (hg i) (o i) zero_lt_one
      (integrable_normGradSq_compact_lipschitz (g i) (hv i) (hvc i))
  have hcrossint (i : ℕ) : Integrable (fun x : K i =>
      (g i).inner x (gradFun (g i) (v i) x) (gradFun (g i) (ψ ∘ q i) x))
      (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _) := by
    have hs : tsupport (v i) ⊆ riemannianBallOf (g i) (o i) 2 := by
      intro x hx
      exact (hvs i hx).trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 2))
    have hi := (integrable_inner_gradFun_and_local_lipschitz_green (g i) (hU i)
      (hψq i) (hv i) (hvc i) hs).1
    exact (integrable_ballProbability_of_integrable (g i) (hg i) (o i) zero_lt_one hi).congr
      (Eventually.of_forall fun x => (g i).symm x _ _)
  exact eventually_integral_gradient_energy_ge_of_dirichlet_pairing M g (X := fun i => K i)
    (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
    (fun _ => Subtype.val) v (fun i => ψ ∘ q i) (A := A)
    hvint
    (fun i => hint i _ _ (hψq i) (hψq i))
    hcrossint href hpair
end DifferentialGeometry
