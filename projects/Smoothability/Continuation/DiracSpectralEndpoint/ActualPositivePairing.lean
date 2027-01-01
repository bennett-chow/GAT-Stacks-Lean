import Continuation.DiracSpectralEndpoint.FiberPairing
import Continuation.DiracNativeApproximation.All
import Continuation.DiracHeatKernelAction.HermitianPairing
import Continuation.DiracHeatKernel.ActualPositiveModes
import Continuation.DiracH3Continuity.ActualPositiveContinuity
import Continuation.DiracResidualContinuity.ChiralContinuity

/-! The original full-spinor Gaussian pairing gives actual chiral H3 Fourier coefficients. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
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
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance positiveFiberComplete (x : M) : CompleteSpace (V₊ x) := by
  let : FiniteDimensional ℂ (V₊ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
  exact FiniteDimensional.complete ℂ (V₊ x)

private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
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
theorem positiveNativeH3_integral_fullSpinor_pairing (w : W₊) (ψ : s.SmoothSpinorL2) :
    (∫ y, s.spinorHermitianFiber y
      (positiveNativeSpinorInclusion s y (positiveNativeH3Evaluation s ρ a b ha hb y w))
      (s.toSpinorSection ψ y) ∂s.metricVolume) =
      inner ℂ (j₃ w) (positiveNativeSmoothL2ToChiralL2 s ψ) := by
  have h := HermitianH3Evaluation.evaluationH3_integral_inner
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb (by simp) w
    (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (positiveNativeSmoothL2Projection s ψ))
  have hpoint (y : M) :
      s.spinorHermitianFiber y
        (positiveNativeSpinorInclusion s y (positiveNativeH3Evaluation s ρ a b ha hb y w))
        (s.toSpinorSection ψ y) =
      inner ℂ (positiveNativeH3Evaluation s ρ a b ha hb y w)
        (positiveNativeH3Evaluation s ρ a b ha hb y
          (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
            I s.metric ρ a b ha hb (positiveNativeSmoothL2Projection s ψ))) := by
    exact (positiveNativeSpinorInclusion_pairing s y _ _).trans
      (congrArg (inner ℂ (positiveNativeH3Evaluation s ρ a b ha hb y w))
        (positiveNativeH3Evaluation_smooth s ρ a b ha hb
          (positiveNativeSmoothL2Projection s ψ) y).symm)
  refine (integral_congr_ae (Filter.Eventually.of_forall hpoint)).trans ?_
  have hh := h.2.trans (congrArg (inner ℂ (j₃ w))
    (HermitianSectionH3.inclusion_smoothEmbedding (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (positiveNativeSmoothL2Projection s ψ)))
  have hμ : s.metricVolume = riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  simpa only [hμ, positiveNativeH3Evaluation, positiveNativeSmoothL2ToChiralL2_apply] using! hh

/-- Actual eigenbasis coefficients of an original smooth projection are its literal
integrals against the original continuous mode section. -/
theorem positiveNativeSmoothL2_mode_pairing (ψ : s.SmoothSpinorL2)
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr
      (positiveNativeSmoothL2ToChiralL2 s ψ) j =
      ∫ y, s.spinorHermitianFiber y
        (positiveNativeSpinorInclusion s y (positiveDiracEnergyModeSection s ρ a b ha hb j y))
        (s.toSpinorSection ψ y) ∂s.metricVolume := by
  have h := positiveNativeH3_integral_fullSpinor_pairing s ρ a b ha hb
    (positiveDiracEnergyModeH3 s ρ a b ha hb j) ψ
  have he := congrArg (fun v => inner ℂ v (positiveNativeSmoothL2ToChiralL2 s ψ))
    (positiveDiracEnergyModeH3_inclusion s ρ a b ha hb j)
  exact ((positiveDiracEnergyEigenbasis s ρ a b ha hb).repr_apply_apply
    (positiveNativeSmoothL2ToChiralL2 s ψ) j).trans (he.symm.trans h.symm)

/-- The original fixed-test spinor approximation determines every actual positive mode
coefficient; the test is the original continuous H3 mode itself. -/
theorem tendsto_positiveNativeSmoothL2_mode
    (ψ : ℝ → s.SmoothSpinorL2) (x : M) (v : s.spinorCore.Fiber x)
    (hψ : ∀ ζ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (ζ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (ζ y)
        (s.toSpinorSection (ψ t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber x (ζ x) v)))
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    Tendsto (fun t => (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr
      (positiveNativeSmoothL2ToChiralL2 s (ψ t)) j) (𝓝[>] 0)
      (𝓝 (inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x)
        (positiveNativeSpinorProjection s x v))) := by
  let ζ := fun y => positiveNativeSpinorInclusion s y
    (positiveDiracEnergyModeSection s ρ a b ha hb j y)
  have hζ : Continuous (fun y => TotalSpace.mk' S y (ζ y)) :=
    (contMDiff_positiveNativeSpinorInclusion s).continuous.comp
      (positiveNativeH3Evaluation_continuous s ρ a b ha hb
        (positiveDiracEnergyModeH3 s ρ a b ha hb j))
  have h := hψ ζ hζ
  have he := positiveNativeSpinorInclusion_pairing s x
    (positiveDiracEnergyModeSection s ρ a b ha hb j x) v
  change s.spinorHermitianFiber x (ζ x) v = _ at he
  rw [he] at h
  exact h.congr' (Filter.Eventually.of_forall (fun t =>
    (positiveNativeSmoothL2_mode_pairing s ρ a b ha hb (ψ t) j).symm))

end Smoothability.SpinSpinCCompatibility
