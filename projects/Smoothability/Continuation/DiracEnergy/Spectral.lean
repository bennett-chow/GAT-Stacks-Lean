import Continuation.DiracEnergy.Resolvent

/-! Complete Hilbert eigenbases for the original chiral energy resolvents. -/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance energySpectralBorel : MeasurableSpace M := borel M
private local instance energySpectralBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

section Positive
local notation "V₊" => H1 (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₊" => Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₊" => HermitianSectionH1.inclusion (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete

/-- The original actual eigenvalue/multiplicity index for this chiral resolvent. -/
abbrev positiveDiracEnergyMode :=
  Σ μ : Module.End.Eigenvalues (positiveDiracEnergyResolvent s ρ a b ha hb).toLinearMap,
    Fin (Module.finrank ℂ
      (Module.End.eigenspace (positiveDiracEnergyResolvent s ρ a b ha hb).toLinearMap μ))

/-- The original complete Hilbert basis on the unchanged positive L2 space. -/
def positiveDiracEnergyEigenbasis :
    HilbertBasis (positiveDiracEnergyMode s ρ a b ha hb) ℂ H₊ :=
  IndexTheory.Analysis.injectiveCompactSelfAdjointEigenbasis
    (positiveDiracEnergyResolvent s ρ a b ha hb)
    (positiveDiracEnergyResolvent_isCompactOperator s ρ a b ha hb)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (positiveDiracEnergyResolvent_isPositive s ρ a b ha hb).isSymmetric)
    (positiveDiracEnergyResolvent_injective s ρ a b ha hb)

/-- The basis retains the original compact-self-adjoint construction. -/
theorem positiveDiracEnergyEigenbasis_eq :
    positiveDiracEnergyEigenbasis s ρ a b ha hb =
      ContinuousLinearMap.energyEigenbasis (𝕜 := ℂ) (V := V₊) (H := H₊)
        (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
        i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
        (isCompact_positiveDonorH1Inclusion s ρ a b ha hb)
        (denseRange_inclusion I s.metric ρ a b ha hb) := rfl

/-- The spectral label is the actual eigenvalue of the original constructed resolvent. -/
theorem positiveDiracEnergyEigenbasis_apply (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracEnergyResolvent s ρ a b ha hb (positiveDiracEnergyEigenbasis s ρ a b ha hb j) =
      (j.1 : ℂ) • positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  IndexTheory.Analysis.injectiveCompactSelfAdjointEigenbasis_apply
    (positiveDiracEnergyResolvent s ρ a b ha hb)
    (positiveDiracEnergyResolvent_isCompactOperator s ρ a b ha hb)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (positiveDiracEnergyResolvent_isPositive s ρ a b ha hb).isSymmetric)
    (positiveDiracEnergyResolvent_injective s ρ a b ha hb) j

/-- This actual basis reconstructs every vector of the original L2 space. -/
theorem positiveDiracEnergyEigenbasis_hasSum (f : H₊) :
    HasSum (fun j => (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr f j •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j) f :=
  (positiveDiracEnergyEigenbasis s ρ a b ha hb).hasSum_repr f

end Positive

section Negative
local notation "V₋" => H1 (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₋" => Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₋" => HermitianSectionH1.inclusion (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete

/-- The original actual eigenvalue/multiplicity index for this chiral resolvent. -/
abbrev negativeDiracEnergyMode :=
  Σ μ : Module.End.Eigenvalues (negativeDiracEnergyResolvent s ρ a b ha hb).toLinearMap,
    Fin (Module.finrank ℂ
      (Module.End.eigenspace (negativeDiracEnergyResolvent s ρ a b ha hb).toLinearMap μ))

/-- The original complete Hilbert basis on the unchanged negative L2 space. -/
def negativeDiracEnergyEigenbasis :
    HilbertBasis (negativeDiracEnergyMode s ρ a b ha hb) ℂ H₋ :=
  IndexTheory.Analysis.injectiveCompactSelfAdjointEigenbasis
    (negativeDiracEnergyResolvent s ρ a b ha hb)
    (negativeDiracEnergyResolvent_isCompactOperator s ρ a b ha hb)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (negativeDiracEnergyResolvent_isPositive s ρ a b ha hb).isSymmetric)
    (negativeDiracEnergyResolvent_injective s ρ a b ha hb)

/-- The basis retains the original compact-self-adjoint construction. -/
theorem negativeDiracEnergyEigenbasis_eq :
    negativeDiracEnergyEigenbasis s ρ a b ha hb =
      ContinuousLinearMap.energyEigenbasis (𝕜 := ℂ) (V := V₋) (H := H₋)
        (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
        i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
        (isCompact_negativeDonorH1Inclusion s ρ a b ha hb)
        (denseRange_inclusion I s.metric ρ a b ha hb) := rfl

/-- The spectral label is the actual eigenvalue of the original constructed resolvent. -/
theorem negativeDiracEnergyEigenbasis_apply (j : negativeDiracEnergyMode s ρ a b ha hb) :
    negativeDiracEnergyResolvent s ρ a b ha hb (negativeDiracEnergyEigenbasis s ρ a b ha hb j) =
      (j.1 : ℂ) • negativeDiracEnergyEigenbasis s ρ a b ha hb j :=
  IndexTheory.Analysis.injectiveCompactSelfAdjointEigenbasis_apply
    (negativeDiracEnergyResolvent s ρ a b ha hb)
    (negativeDiracEnergyResolvent_isCompactOperator s ρ a b ha hb)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (negativeDiracEnergyResolvent_isPositive s ρ a b ha hb).isSymmetric)
    (negativeDiracEnergyResolvent_injective s ρ a b ha hb) j

/-- This actual basis reconstructs every vector of the original L2 space. -/
theorem negativeDiracEnergyEigenbasis_hasSum (f : H₋) :
    HasSum (fun j => (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr f j •
      negativeDiracEnergyEigenbasis s ρ a b ha hb j) f :=
  (negativeDiracEnergyEigenbasis s ρ a b ha hb).hasSum_repr f

end Negative

end Smoothability.SpinSpinCCompatibility
