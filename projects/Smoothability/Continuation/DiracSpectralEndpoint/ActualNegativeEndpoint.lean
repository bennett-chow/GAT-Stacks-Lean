import Continuation.DiracSpectralEndpoint.ActualNegativePairing
import Continuation.DiracSpectralEndpoint.EndpointCoefficients
import Continuation.DiracChiralForcing.ActualNegativeForcing
import Continuation.DiracResidualHeat.ActualNegativeForcing

/-! Identify the original Fourier coefficients of a genuine backward-heat lower endpoint. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology NNReal IndexTheory.Index.ComplexSmoothSections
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

private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric

local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance negativeH3ComplexNormedSpace : NormedSpace ℂ W₋ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb

private local instance negativeH3RealNormedSpace : NormedSpace ℝ W₋ :=
  NormedSpace.restrictScalars ℝ ℂ W₋

private local instance negativeH3RealModule : Module ℝ W₋ :=
  (negativeH3RealNormedSpace s ρ a b ha hb).toModule

private local instance negativeH3ComplexModule : Module ℂ W₋ :=
  (negativeH3ComplexNormedSpace s ρ a b ha hb).toModule

private local instance negativeH3RealSMul : SMul ℝ W₋ :=
  (negativeH3RealModule s ρ a b ha hb).toSMul

private local instance negativeH3ComplexSMul : SMul ℂ W₋ :=
  (negativeH3ComplexModule s ρ a b ha hb).toSMul

private local instance negativeH3CompatibleSMul : LinearMap.CompatibleSMul L₋ W₋ ℝ ℂ := by
  constructor
  intro f c x
  change f ((c : ℂ) • x) = (c : ℂ) • f x
  exact f.map_smul (c : ℂ) x

private local instance negativeH3ComplexContinuousSMul : ContinuousSMul ℂ W₋ :=
  IsBoundedSMul.continuousSMul

private local instance negativeH3RealContinuousSMul : ContinuousSMul ℝ W₋ := by
  constructor
  change Continuous (fun z : ℝ × W₋ => (z.1 : ℂ) • z.2)
  exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric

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


/-- Every genuine lower H3 endpoint of the prescribed backward heat has the exact
original source-mode coefficients. The input hypothesis is the independently proved
full-spinor fixed-test approximation, not a spectral endpoint identity. -/
theorem negativeDiracBackwardHeatH3_lower_repr
    (ψ : ℝ → s.SmoothSpinorL2) (x : M) (v : s.spinorCore.Fiber x)
    (hψ : ∀ ζ : ∀ y, s.spinorCore.Fiber y,
      Continuous (fun y => TotalSpace.mk' S y (ζ y)) →
      Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (ζ y)
        (s.toSpinorSection (ψ t) y) ∂s.metricVolume)
        (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber x (ζ x) v)))
    {T : ℝ} (hT : 0 < T) (w : W₋)
    (hw : Tendsto (negativeDiracBackwardHeatH3 s ρ a b ha hb T
      (fun t => negativeNativeSmoothL2ToChiralL2 s (ψ t))) (𝓝[>] 0) (𝓝 w))
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr (j₃ w) j =
      (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * T) : ℂ) *
        inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb j x)
          (negativeNativeSpinorProjection s x v) := by
  have hi := (j₃).continuous.continuousAt.tendsto.comp hw
  have he (t : ℝ) (ht : t ∈ Ioo 0 T) :
      j₃ (negativeDiracBackwardHeatH3 s ρ a b ha hb T
        (fun u => negativeNativeSmoothL2ToChiralL2 s (ψ u)) t) =
      negativeDiracHeat s ρ a b ha hb (T - t).toNNReal
        (negativeNativeSmoothL2ToChiralL2 s (ψ t)) := by
    have h := congrArg (fun u : W₋ => j₃ u)
      (negativeDiracBackwardHeatH3_eq s ρ a b ha hb T
        (fun u => negativeNativeSmoothL2ToChiralL2 s (ψ u)) t ht)
    exact h.trans (DFunLike.congr_fun (negativeDiracHeatH3_inclusion s ρ a b ha hb
      (T - t) (sub_pos.mpr ht.2)) _)
  exact HilbertBasis.backwardHeat_endpoint_repr
    (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb) (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
    (fun t => negativeNativeSmoothL2ToChiralL2 s (ψ t))
    (fun t => j₃ (negativeDiracBackwardHeatH3 s ρ a b ha hb T
      (fun u => negativeNativeSmoothL2ToChiralL2 s (ψ u)) t)) (j₃ w)
    (fun k => inner ℂ (negativeDiracEnergyModeSection s ρ a b ha hb k x)
      (negativeNativeSpinorProjection s x v)) hT hi he
    (tendsto_negativeNativeSmoothL2_mode s ρ a b ha hb ψ x v hψ) j

end Smoothability.SpinSpinCCompatibility
