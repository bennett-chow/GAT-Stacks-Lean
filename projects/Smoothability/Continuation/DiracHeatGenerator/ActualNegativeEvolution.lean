import Continuation.DiracH2Generator.ActualNegativeSmooth
import Continuation.DiracHeatGenerator.SpectralHeatGenerator
import Continuation.DiracHeat.Semigroup

/-! Heat evolution under the original H2 and smooth Dirac squares. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open scoped Manifold ContDiff NNReal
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
private local instance energyLiftBorel : MeasurableSpace M := borel M
private local instance energyLiftBorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

private local instance negativeH2NormedSpace : NormedSpace ℂ Z₋ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

private local instance positiveH2NormedSpace : NormedSpace ℂ Z₊ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "p₂" => HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric
local notation "d₋" => Spin4.WeakDirac4.negativeTestOperator
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover)
local notation "d₊" => Spin4.WeakDirac4.positiveTestOperator
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover)

/-- Joint strong continuity in actual nonnegative time and the original L2 input. -/
theorem negativeDiracHeat_continuous_uncurry :
    Continuous (fun z : ℝ≥0 × L₋ => negativeDiracHeat s ρ a b ha hb z.1 z.2) :=
  HilbertBasis.spectralHeat_continuous_uncurry (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb) (negativeDiracEnergyRate_nonneg s ρ a b ha hb)

/-- Integral evolution uses the original completed H2 square, including at time zero. -/
theorem negativeDiracHeat_integral_H2 (u : Z₋) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, negativeDiracHeat s ρ a b ha hb τ.toNNReal
      (negativeNativeH2DiracSquare s ρ a b ha hb u)) =
    j₂ u - negativeDiracHeat s ρ a b ha hb t.toNNReal (j₂ u) :=
  HilbertBasis.integral_spectralHeat_graph (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb) (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
    (j₂ u) (negativeNativeH2DiracSquare s ρ a b ha hb u)
    (negativeNativeH2DiracSquare_repr s ρ a b ha hb u) ht

/-- The strong heat derivative is minus heat applied to the original completed Dirac square. -/
theorem negativeDiracHeat_hasDerivAt_H2 (u : Z₋) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => negativeDiracHeat s ρ a b ha hb τ.toNNReal (j₂ u))
      (-negativeDiracHeat s ρ a b ha hb t.toNNReal
        (negativeNativeH2DiracSquare s ρ a b ha hb u)) t :=
  HilbertBasis.hasDerivAt_spectralHeat_of_graph (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb) (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
    (j₂ u) (negativeNativeH2DiracSquare s ρ a b ha hb u)
    (negativeNativeH2DiracSquare_repr s ρ a b ha hb u) ht

/-- Integral evolution of the literal original smooth differential composite. -/
theorem negativeDiracHeat_integral_smooth (ψ : S₋) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, negativeDiracHeat s ρ a b ha hb τ.toNNReal
      (e₋ (negativeSmoothDiracSquare s ψ))) =
    e₋ ψ - negativeDiracHeat s ρ a b ha hb t.toNNReal (e₋ ψ) :=
  HilbertBasis.integral_spectralHeat_graph (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb) (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
    (e₋ ψ) (e₋ (negativeSmoothDiracSquare s ψ))
    (negativeSmoothDiracSquare_repr s ρ a b ha hb ψ) ht

/-- The original smooth Dirac square is the actual positive-time heat generator. -/
theorem negativeDiracHeat_hasDerivAt_smooth (ψ : S₋) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => negativeDiracHeat s ρ a b ha hb τ.toNNReal (e₋ ψ))
      (-negativeDiracHeat s ρ a b ha hb t.toNNReal
        (e₋ (negativeSmoothDiracSquare s ψ))) t :=
  HilbertBasis.hasDerivAt_spectralHeat_of_graph (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb) (negativeDiracEnergyRate_nonneg s ρ a b ha hb)
    (e₋ ψ) (e₋ (negativeSmoothDiracSquare s ψ))
    (negativeSmoothDiracSquare_repr s ρ a b ha hb ψ) ht

end Smoothability.SpinSpinCCompatibility
