/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CompactCoordinateTests
import CheegerColdingNaber.Analysis.Sobolev.CompactTestDualEnergy

/-! Interior coordinate dual tests for arbitrary canonical global H1 sources. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal Topology
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator Geometry.Connection
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Analysis.Parabolic.TensorSpectral
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every supported smooth coordinate profile gives a dual lower energy bound
for arbitrary canonical global H1 source elements. The comparison sequence is
constructed from the original harmonic coordinates; no source support, source
energy upper bound, or representation of the scalar limit is assumed. This is
a restricted family of dual tests, not determination of full relaxed energy. -/
theorem eventually_interior_coordinate_h1_dual_energy_ge
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i)
      (riemannianBallOf (g i) (o i) 2) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (asrc : ∀ i, TensorH1Compl (g i) 0 0)
    {k : ℕ} (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 2))
    (hLap : ∀ i α, ∀ x ∈ riemannianBallOf (g i) (o i) 2,
      laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ)
    (e : ∀ i, C(riemannianClosedBallOf (g i) (o i) 1, Z))
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - F (e i x)‖ < ε)
    {ν : ProbabilityMeasure Z} {S : Set Z} (hS : IsCompact S)
    (hfull : ∀ᵐ z ∂(ν : Measure Z), z ∈ S) (hFOn : LipschitzOnWith 1 F S) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) 1,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1))
      atTop (𝓝 0)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map
      (e i)) atTop (𝓝 ν) →
    letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
    (∀ ℓ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ,
      IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z))
        (ContinuousMap.toLp 2 ((ν : Measure Z).comap (Subtype.val : S → Z)) ℝ
          ⟨fun x : S => ℓ (F x), ℓ.continuous.comp hFOn.to_restrict.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : S => ‖ℓ‖))) →
    ∀ p : Z, Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∀ r a b : ℝ, 0 ≤ r → r < a → a < b → b < 1 →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      (∀ᵐ z ∂(ν : Measure Z), r < dist p z → ψ (F z) = 0) →
      ∀ bsrc : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) 1
        zero_lt_one : Measure _),
      (∀ i, bsrc i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)]
        fun x : riemannianClosedBallOf (g i) (o i) 1 =>
          tensorH1ScalarLpNoncompact (g i) (asrc i) x) →
      (∃ B : ℝ, ∀ᶠ i in atTop, ‖bsrc i‖ ≤ B) →
      (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, bsrc i x * T (e i x)
        ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
        atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        2 * (-(∫ y, f y * ∑ α : Fin k,
          fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
            (F (j y)) (EuclideanSpace.single α 1) ∂μ)) -
        (∫ z, ∑ α : Fin k,
          (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z)) - ε ≤
        ‖tensorCovGradL2Compl (g i) 0 0 (asrc i)‖ ^ 2 /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGram hμ
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  intro hlinear p hp r a b hr hra hab hb ψ hψ hzero bsrc hbRep hbNorm hbTests
  obtain ⟨u, hu, huc, hus, _, _, _, _, hLapU, henergyU⟩ :=
    exists_compact_coordinate_comparison_tests_with_limits M g hg o hn hRic q hq hLap
      e he hF hclose hS hfull hFOn hGram hμ hlinear p hp r a b hr hra hab hb ψ hψ hzero
  have huB (i : ℕ) : tsupport (u i) ⊆ riemannianBallOf (g i) (o i) 1 := by
    intro x hx
    exact (hus i hx).trans_le (ENNReal.ofReal_le_ofReal hb.le)
  let L : C(Z, ℝ) := ⟨fun z => ∑ α : Fin k,
    fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
      (F z) (EuclideanSpace.single α 1),
    continuous_finsetSum _ fun α _ =>
      ((((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
        (by simp)).clm_apply continuous_const).comp hF⟩
  have henergy : Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
      (g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)
      ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
      atTop (𝓝 (∫ z, ∑ α : Fin k,
        (fderiv ℝ ψ (F z) (EuclideanSpace.single α 1)) ^ 2 ∂(ν : Measure Z))) := by
    simpa only [ContinuousMap.const_apply, one_mul] using henergyU (ContinuousMap.const Z 1)
  exact eventually_compact_test_h1_dual_energy_ge M g hg o zero_lt_one asrc
    u hu huc huB e L μ j f _ hLapU henergy bsrc hbRep hbNorm hbTests
end DifferentialGeometry
