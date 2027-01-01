import Continuation.DiracResidualContinuity.All
import Continuation.DiracChiralForcing.All

/-! The same native Gaussian and continuous residual satisfy both original chiral H2
forcing equations and the actual H3 backward-heat derivative identities. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology NNReal

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M}

private abbrev consumerSpinorNorm (x : M) :
    NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) :
    NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] consumerSpinorRealSpace
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance residualH3Borel : MeasurableSpace M := borel M
private local instance residualH3BorelSpace : BorelSpace M := ⟨rfl⟩
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete
variable {J : Type*} [Fintype J]
  (ζ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ζ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ζ j) ⊆ s.smoothFrameLiftCover.cover (b j))
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "j₊" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ζ a b ha hb
local notation "j₋" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ζ a b ha hb
private local instance consumerSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle


private local instance nativePositiveH3NormedAddCommGroup : NormedAddCommGroup W₊ :=
  inferInstance
private local instance nativePositiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (nativePositiveH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativePositiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (nativePositiveH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ζ a b ha hb)

private local instance nativeNegativeH3NormedAddCommGroup : NormedAddCommGroup W₋ :=
  inferInstance
private local instance nativeNegativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (nativeNegativeH3NormedAddCommGroup ζ a b ha hb).toSeminormedAddCommGroup
private local instance nativeNegativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (nativeNegativeH3SeminormedAddCommGroup ζ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ζ a b ha hb)

local notation "Param" => Ioi (0 : ℝ) × TotalSpace S s.spinorCore.Fiber

private local instance positiveH3ComplexNormedSpace : NormedSpace ℂ W₊ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ζ a b ha hb
private local instance positiveH3RealNormedSpace : NormedSpace ℝ W₊ :=
  NormedSpace.restrictScalars ℝ ℂ W₊

private local instance negativeH3ComplexNormedSpace : NormedSpace ℂ W₋ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ζ a b ha hb
private local instance negativeH3RealNormedSpace : NormedSpace ℝ W₋ :=
  NormedSpace.restrictScalars ℝ ℂ W₋

private local instance positiveH3RealModule : Module ℝ W₊ :=
  (positiveH3RealNormedSpace ζ a b ha hb).toModule
private local instance positiveH3ComplexModule : Module ℂ W₊ :=
  (positiveH3ComplexNormedSpace ζ a b ha hb).toModule
private local instance positiveH3RealSMul : SMul ℝ W₊ :=
  (positiveH3RealModule ζ a b ha hb).toSMul
private local instance positiveH3ComplexSMul : SMul ℂ W₊ :=
  (positiveH3ComplexModule ζ a b ha hb).toSMul

private local instance negativeH3RealModule : Module ℝ W₋ :=
  (negativeH3RealNormedSpace ζ a b ha hb).toModule
private local instance negativeH3ComplexModule : Module ℂ W₋ :=
  (negativeH3ComplexNormedSpace ζ a b ha hb).toModule
private local instance negativeH3RealSMul : SMul ℝ W₋ :=
  (negativeH3RealModule ζ a b ha hb).toSMul
private local instance negativeH3ComplexSMul : SMul ℂ W₋ :=
  (negativeH3ComplexModule ζ a b ha hb).toSMul

private local instance positiveH3ComplexContinuousSMul : ContinuousSMul ℂ W₊ :=
  IsBoundedSMul.continuousSMul
private local instance positiveH3RealContinuousSMul : ContinuousSMul ℝ W₊ := by
  constructor
  change Continuous (fun z : ℝ × W₊ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

private local instance negativeH3ComplexContinuousSMul : ContinuousSMul ℂ W₋ :=
  IsBoundedSMul.continuousSMul
private local instance negativeH3RealContinuousSMul : ContinuousSMul ℝ W₋ := by
  constructor
  change Continuous (fun z : ℝ × W₋ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

private def positive_chiral_derivative (f : ℝ → s.SmoothSpinorL2)
    (r : s.SmoothSpinorL2) (t T : ℝ) (hT : t < T) : Prop :=
  HasDerivAt (positiveDiracBackwardHeatH3 s ζ a b ha hb T
    (fun u => positiveNativeSmoothL2ToChiralL2 s (f u)))
    (positiveDiracHeatH3 s ζ a b ha hb (T - t) (sub_pos.mpr hT)
      (positiveNativeSmoothL2ToChiralL2 s r)) t

omit [Nonempty M] in
private theorem positive_chiral_derivative_of_residual
    (f : ℝ → s.SmoothSpinorL2) (f' r : s.SmoothSpinorL2)
    {t T : ℝ} (ht : 0 < t) (hT : t < T) (hf : HasDerivAt f f' t)
    (hr : ∀ y, s.toSpinorSection r y = s.toSpinorSection f' y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (f t)) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection (f t) y))) :
    positive_chiral_derivative ζ a b ha hb f r t T hT := by
  exact positiveDiracBackwardHeatH3_hasDerivAt_of_fullSpinor s ζ a b ha hb f f' r
    ⟨ht, hT⟩ hf hr

private def negative_chiral_derivative (f : ℝ → s.SmoothSpinorL2)
    (r : s.SmoothSpinorL2) (t T : ℝ) (hT : t < T) : Prop :=
  HasDerivAt (negativeDiracBackwardHeatH3 s ζ a b ha hb T
    (fun u => negativeNativeSmoothL2ToChiralL2 s (f u)))
    (negativeDiracHeatH3 s ζ a b ha hb (T - t) (sub_pos.mpr hT)
      (negativeNativeSmoothL2ToChiralL2 s r)) t

omit [Nonempty M] in
private theorem negative_chiral_derivative_of_residual
    (f : ℝ → s.SmoothSpinorL2) (f' r : s.SmoothSpinorL2)
    {t T : ℝ} (ht : 0 < t) (hT : t < T) (hf : HasDerivAt f f' t)
    (hr : ∀ y, s.toSpinorSection r y = s.toSpinorSection f' y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (f t)) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection (f t) y))) :
    negative_chiral_derivative ζ a b ha hb f r t T hT := by
  exact negativeDiracBackwardHeatH3_hasDerivAt_of_fullSpinor s ζ a b ha hb f f' r
    ⟨ht, hT⟩ hf hr

private def original_chiral_derivatives (f : ℝ → s.SmoothSpinorL2)
    (r : s.SmoothSpinorL2) (t T : ℝ) (hT : t < T) : Prop :=
  positive_chiral_derivative ζ a b ha hb f r t T hT ∧
    negative_chiral_derivative ζ a b ha hb f r t T hT

omit [Nonempty M] in
private theorem original_chiral_derivatives_of_residual
    (f : ℝ → s.SmoothSpinorL2) (f' r : s.SmoothSpinorL2)
    {t T : ℝ} (ht : 0 < t) (hT : t < T) (hf : HasDerivAt f f' t)
    (hr : ∀ y, s.toSpinorSection r y = s.toSpinorSection f' y -
      (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (f t)) y -
        s.spinCurvatureEndomorphism y (s.toSpinorSection (f t) y))) :
    original_chiral_derivatives ζ a b ha hb f r t T hT :=
  ⟨positive_chiral_derivative_of_residual ζ a b ha hb f f' r ht hT hf hr,
    negative_chiral_derivative_of_residual ζ a b ha hb f f' r ht hT hf hr⟩

example (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) ∧
      ∃ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
        (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
        ∀ N, ∃ r Φ : Param → s.SmoothSpinorL2,
          Continuous r ∧ Continuous Φ ∧
          (∀ q y,
            let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
              s.spinCurvatureEndomorphism z (σ z)
            s.toSpinorSection (Φ q) y = s.toSpinorSection (r q) y -
              (2 : ℝ) • L (s.toSpinorSection (r q)) y + L (L (s.toSpinorSection (r q))) y) ∧
          ∀ p : TotalSpace S s.spinorCore.Fiber,
            let Q := fun u y => η (p.proj, y) • bundleGaussianPolynomial 4
              (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
              (fun k w => B k (p.proj, w) p.2) N u y
            ∃ f f' : ℝ → s.SmoothSpinorL2, ∀ t (ht : 0 < t),
              (∀ y, s.toSpinorSection (f t) y = Q t y) ∧
              (∀ y, s.toSpinorSection (f' t) y = deriv (fun u => Q u y) t) ∧
              HasDerivAt f (f' t) t ∧
              (∀ y, s.toSpinorSection (r (⟨t, ht⟩, p)) y =
                deriv (fun u => Q u y) t -
                  (rawBundleConnLap s.metric s.spinConnection (Q t) y -
                    s.spinCurvatureEndomorphism y (Q t y))) ∧
              ∀ T (hT : t < T),
                original_chiral_derivatives ζ a b ha hb f (r (⟨t, ht⟩, p)) t T hT := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  refine (exists_spinor_gaussian_parametrix_with_continuous_H3_residual_family
    ζ a b ha hb c).elim ?_
  intro ρ hρ
  refine hρ.2.elim ?_
  intro W hW
  refine hW.2.2.2.2.2.elim ?_
  intro η hη
  refine hη.2.2.2.elim ?_
  intro B hB
  refine hB.elim ?_
  intro F hF
  have hcurves := exists_nativeGaussian_smoothL2_time_family (s := s) ρ hW.1 η hη.2.1
    B hF.2.2.2.1 hW.2.2.2.2.1
  have hfamily := hF.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨ρ, hρ.1, η, hη.1, B, hF.1, ?_⟩
  intro N
  refine (hfamily N).elim ?_
  intro r hr
  refine hr.elim ?_
  intro Φ hΦ
  refine ⟨r, Φ, hΦ.1, hΦ.2.1, hΦ.2.2.2.1, ?_⟩
  intro p
  let Q := fun u y => η (p.proj, y) • bundleGaussianPolynomial 4
    (normalPhase (I := I) p.proj (Metric.ball 0 (8 * ρ)))
    (fun k w => B k (p.proj, w) p.2) N u y
  refine (hcurves N p).elim ?_
  intro f hf
  refine hf.elim ?_
  intro f' hf'
  refine ⟨f, f', ?_⟩
  intro t ht
  have hv := hf' t ht
  have hrval (y : M) : s.toSpinorSection (r (⟨t, ht⟩, p)) y =
      deriv (fun u => Q u y) t -
        (rawBundleConnLap s.metric s.spinConnection (Q t) y -
          s.spinCurvatureEndomorphism y (Q t y)) := by
    have hy := hΦ.2.2.1 (⟨t, ht⟩, p) y
    dsimp +instances only [Q, bundleGaussianPolynomial, consumerSpinorNorm,
      consumerSpinorRealSpace] at hy ⊢
    convert (sameFun := false) hy
  have hfval : (s.toSpinorSection (f t) : ∀ y, s.spinorCore.Fiber y) = Q t := by
    funext y
    exact hv.1 y
  have hforcing (y : M) : s.toSpinorSection (r (⟨t, ht⟩, p)) y =
      s.toSpinorSection (f' t) y -
        (rawBundleConnLap s.metric s.spinConnection (s.toSpinorSection (f t)) y -
          s.spinCurvatureEndomorphism y (s.toSpinorSection (f t) y)) := by
    rw [hfval, hv.2.1 y]
    exact hrval y
  refine ⟨hv.1, hv.2.1, hv.2.2.1, hrval, ?_⟩
  intro T hT
  exact original_chiral_derivatives_of_residual ζ a b ha hb f (f' t)
    (r (⟨t, ht⟩, p)) ht hT hv.2.2.1 hforcing

end Smoothability.SpinSpinCCompatibility
