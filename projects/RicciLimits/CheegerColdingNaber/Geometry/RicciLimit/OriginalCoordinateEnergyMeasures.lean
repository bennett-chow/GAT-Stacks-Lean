/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionDirichletLimit
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionEnergyLimit
import CheegerColdingNaber.Geometry.RicciLimit.OriginalUnitGramErrors
import CheegerColdingNaber.Geometry.Metric.GradientEnergyL1
import CheegerColdingNaber.MeasureTheory.VaryingL1WeightedTests
import CheegerColdingNaber.Geometry.RicciLimit.OriginalCoordinateGradientRecovery
import CheegerColdingNaber.Analysis.Sobolev.CoordinateGreenIdentity

/-! Actual strong gradient recovery for smooth interior coordinate functions. -/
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

/-- Original geometric strong recovery also preserves the actual energy densities
in L1 and every continuous ambient weighted energy, along all source indices. -/
theorem tendsto_original_coordinate_recovery_energy_measures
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
    Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
      |(g i).inner x (gradFun (g i) (v i) x) (gradFun (g i) (v i) x) -
        (g i).inner x (gradFun (g i) (ψ ∘ q i) x) (gradFun (g i) (ψ ∘ q i) x)|
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 0) ∧
    ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
      T (e i x) * (g i).inner x (gradFun (g i) (v i) x) (gradFun (g i) (v i) x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ z, T z * ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ henergy b hb hbNorm hbTests
  have hstrong := tendsto_original_coordinate_recovery_gradient_energy M g hg o k δ
    hδzero hRic q v hq hharm hv hvc hvs e hF hclose μ j hj f hmap p r hfirst hψ hzero hf
    hGi hG hμ henergy b hb hbNorm hbTests
  have hGram := tendsto_original_unit_gram_errors M g hg o δ hδzero hRic q hGi hG
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) 1
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) 1)
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) 2) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) 2 := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (zero_le_one : (0 : ℝ) ≤ 1) |>.mpr (by norm_num))
  have hcont (i : ℕ) (a₀ b₀ : M i → ℝ)
      (ha : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a₀ (riemannianBallOf (g i) (o i) 2))
      (hb₀ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b₀ (riemannianBallOf (g i) (o i) 2)) :
      Continuous (fun x : K i =>
        (g i).inner x (gradFun (g i) a₀ x) (gradFun (g i) b₀ x)) :=
    ((contMDiffOn_inner_gradFun (g i) (hU i) ha hb₀).continuousOn.mono
      (hKU i)).domRestrict
  have hψq (i : ℕ) := hψ.contMDiff.comp_contMDiffOn (hq i)
  let U (i : ℕ) : C(K i, ℝ) := ⟨fun x =>
    (g i).inner x (gradFun (g i) (v i) x) (gradFun (g i) (v i) x),
      hcont i _ _ (hv i).contMDiffOn (hv i).contMDiffOn⟩
  let V (i : ℕ) : C(K i, ℝ) := ⟨fun x =>
    (g i).inner x (gradFun (g i) (ψ ∘ q i) x) (gradFun (g i) (ψ ∘ q i) x),
      hcont i _ _ (hψq i) (hψq i)⟩
  have href (T : C(Z, ℝ)) : Tendsto (fun i => ∫ x : K i,
      T (e i x) * V i x
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ z, T z * ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z))) := by
    simpa only [V, pow_two] using!
      tendsto_coordinate_composition_weighted_pairing M g hg o zero_lt_one q
        (fun i => by simpa only [mul_one] using hq i) (fun i => e i)
        (fun i => (e i).continuous) hF hclose hGram hμ ψ ψ hψ hψ T
  have href1 : Tendsto (fun i => ∫ x : K i, V i x
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ z, ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z))) := by
    simpa only [ContinuousMap.const_apply, one_mul] using href (ContinuousMap.const Z 1)
  have hL1 : Tendsto (fun i => ∫ x : K i, |U i x - V i x|
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 0) := by
    apply tendsto_integral_abs_gradient_energy_sub M g (X := fun i => K i)
      (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      (fun _ => Subtype.val) v (fun i => ψ ∘ q i)
      (fun i => (U i).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun i => (V i).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun i => (hcont i _ _ (hv i).contMDiffOn (hψq i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ?_ hstrong.2
    refine ⟨(∫ z, ∑ α : Fin k,
      (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)) + 1, ?_⟩
    exact (href1.eventually (gt_mem_nhds (by linarith))).mono fun _ hi => hi.le
  refine ⟨hL1, ?_⟩
  intro T
  have hzero := tendsto_weighted_integral_sub_of_continuous_L1_difference
    (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
    U V (fun i => T.comp (e i)) (fun i x => T.norm_coe_le_norm (e i x)) hL1
  simpa only [ContinuousMap.comp_apply, sub_add_cancel, zero_add, U] using!
    hzero.add (href T)
end DifferentialGeometry
