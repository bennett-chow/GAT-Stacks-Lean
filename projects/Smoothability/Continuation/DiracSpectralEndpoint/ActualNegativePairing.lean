import Continuation.DiracSpectralEndpoint.FiberPairing
import Continuation.DiracNativeApproximation.All
import Continuation.DiracHeatKernelAction.HermitianPairing
import Continuation.DiracHeatKernel.ActualNegativeModes
import Continuation.DiracH3Continuity.ActualNegativeContinuity
import Continuation.DiracResidualContinuity.ChiralContinuity

/-! The original full-spinor Gaussian pairing gives actual chiral H3 Fourier coefficients. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
  energyResolventCompatibility_positive_norm energyResolventCompatibility_positive_inner
  energyResolventCompatibility_positive_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH3EvaluationBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

private local instance negativeFiberComplete (x : M) : CompleteSpace (V₋ x) := by
  let : FiniteDimensional ℂ (V₋ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
  exact FiniteDimensional.complete ℂ (V₋ x)

private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "S" => Fin 4 → ℂ
private abbrev consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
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


/-- Pairing an actual H3 section with the original smooth full-spinor projection is the
literal integral of the original fiber Hermitian pairing. -/
theorem negativeNativeH3_integral_fullSpinor_pairing (w : W₋) (ψ : s.SmoothSpinorL2) :
    (∫ y, s.spinorHermitianFiber y
      (negativeNativeSpinorInclusion s y (negativeNativeH3Evaluation s ρ a b ha hb y w))
      (s.toSpinorSection ψ y) ∂s.metricVolume) =
      inner ℂ (j₃ w) (negativeNativeSmoothL2ToChiralL2 s ψ) := by
  have h := HermitianH3Evaluation.evaluationH3_integral_inner
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb (by simp) w
    (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (negativeNativeSmoothL2Projection s ψ))
  have hpoint (y : M) :
      s.spinorHermitianFiber y
        (negativeNativeSpinorInclusion s y (negativeNativeH3Evaluation s ρ a b ha hb y w))
        (s.toSpinorSection ψ y) =
      inner ℂ (negativeNativeH3Evaluation s ρ a b ha hb y w)
        (negativeNativeH3Evaluation s ρ a b ha hb y
          (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
            I s.metric ρ a b ha hb (negativeNativeSmoothL2Projection s ψ))) := by
    exact (negativeNativeSpinorInclusion_pairing s y _ _).trans
      (congrArg (inner ℂ (negativeNativeH3Evaluation s ρ a b ha hb y w))
        (negativeNativeH3Evaluation_smooth s ρ a b ha hb
          (negativeNativeSmoothL2Projection s ψ) y).symm)
  refine (integral_congr_ae (Filter.Eventually.of_forall hpoint)).trans ?_
  have hh := h.2.trans (congrArg (inner ℂ (j₃ w))
    (HermitianSectionH3.inclusion_smoothEmbedding (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (negativeNativeSmoothL2Projection s ψ)))
  have hμ : s.metricVolume = riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  simpa only [hμ, negativeNativeH3Evaluation, negativeNativeSmoothL2ToChiralL2_apply] using! hh

/-- Actual eigenbasis coefficients of an original smooth projection are its literal
integrals against the original continuous mode section. -/
theorem negativeNativeSmoothL2_mode_pairing (ψ : s.SmoothSpinorL2)
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr
      (negativeNativeSmoothL2ToChiralL2 s ψ) j =
      ∫ y, s.spinorHermitianFiber y
        (negativeNativeSpinorInclusion s y (negativeDiracEnergyModeSection s ρ a b ha hb j y))
        (s.toSpinorSection ψ y) ∂s.metricVolume := by
  have h := negativeNativeH3_integral_fullSpinor_pairing s ρ a b ha hb
    (negativeDiracEnergyModeH3 s ρ a b ha hb j) ψ
  have he := congrArg (fun v => inner ℂ v (negativeNativeSmoothL2ToChiralL2 s ψ))
    (negativeDiracEnergyModeH3_inclusion s ρ a b ha hb j)
  exact ((negativeDiracEnergyEigenbasis s ρ a b ha hb).repr_apply_apply
    (negativeNativeSmoothL2ToChiralL2 s ψ) j).trans (he.symm.trans h.symm)

/-- The original fixed-test spinor approximation determines every actual negative mode
coefficient; the test is the original continuous H3 mode itself. -/
theorem tendsto_negativeNativeSmoothL2_mode
    (ψ : ℝ → s.SmoothSpinorL2) (x : M) (v : s.spinorCore.Fiber x)
    (hψ : ∀ ζ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (ζ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (ζ y)
        (s.toSpinorSection (ψ t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber x (ζ x) v)))
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    Tendsto (fun t => (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr
      (negativeNativeSmoothL2ToChiralL2 s (ψ t)) j) (𝓝[>] 0)
      (𝓝 (inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x)
        (negativeNativeSpinorProjection s x v))) := by
  let ζ := fun y => negativeNativeSpinorInclusion s y
    (negativeDiracEnergyModeSection s ρ a b ha hb j y)
  have hζ : Continuous (fun y => TotalSpace.mk' S y (ζ y)) :=
    (contMDiff_negativeNativeSpinorInclusion s).continuous.comp
      (negativeNativeH3Evaluation_continuous s ρ a b ha hb
        (negativeDiracEnergyModeH3 s ρ a b ha hb j))
  have h := hψ ζ hζ
  have he := negativeNativeSpinorInclusion_pairing s x
    (negativeDiracEnergyModeSection s ρ a b ha hb j x) v
  change s.spinorHermitianFiber x (ζ x) v = _ at he
  rw [he] at h
  exact h.congr' (Filter.Eventually.of_forall (fun t =>
    (negativeNativeSmoothL2_mode_pairing s ρ a b ha hb (ψ t) j).symm))

end Smoothability.SpinSpinCCompatibility
