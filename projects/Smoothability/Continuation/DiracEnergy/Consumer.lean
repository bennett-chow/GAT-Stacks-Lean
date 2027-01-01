import Continuation.DiracEnergy.All

/-! Standalone consumer of both actual chiral resolvents and eigenbases. -/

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
private local instance energyConsumerBorel : MeasurableSpace M := borel M
private local instance energyConsumerBorelSpace : BorelSpace M := ⟨rfl⟩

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

example (f : H₊) (v : V₊) :
    inner ℂ (i₊ (positiveDiracEnergySolution s ρ a b ha hb f)) (i₊ v) +
      inner ℂ (D₊ (positiveDiracEnergySolution s ρ a b ha hb f)) (D₊ v) =
        inner ℂ f (i₊ v) := positiveDiracEnergySolution_spec s ρ a b ha hb f v

example : IsCompactOperator (positiveDiracEnergyResolvent s ρ a b ha hb) ∧
    (positiveDiracEnergyResolvent s ρ a b ha hb).IsPositive ∧
    Function.Injective (positiveDiracEnergyResolvent s ρ a b ha hb) ∧
    DenseRange (positiveDiracEnergyResolvent s ρ a b ha hb) :=
  ⟨positiveDiracEnergyResolvent_isCompactOperator s ρ a b ha hb,
    positiveDiracEnergyResolvent_isPositive s ρ a b ha hb,
    positiveDiracEnergyResolvent_injective s ρ a b ha hb,
    positiveDiracEnergyResolvent_denseRange s ρ a b ha hb⟩

example (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracEnergyResolvent s ρ a b ha hb (positiveDiracEnergyEigenbasis s ρ a b ha hb j) =
      (j.1 : ℂ) • positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  positiveDiracEnergyEigenbasis_apply s ρ a b ha hb j

example (f : H₊) :
    HasSum (fun j => (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr f j •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j) f :=
  positiveDiracEnergyEigenbasis_hasSum s ρ a b ha hb f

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

example (f : H₋) (v : V₋) :
    inner ℂ (i₋ (negativeDiracEnergySolution s ρ a b ha hb f)) (i₋ v) +
      inner ℂ (D₋ (negativeDiracEnergySolution s ρ a b ha hb f)) (D₋ v) =
        inner ℂ f (i₋ v) := negativeDiracEnergySolution_spec s ρ a b ha hb f v

example : IsCompactOperator (negativeDiracEnergyResolvent s ρ a b ha hb) ∧
    (negativeDiracEnergyResolvent s ρ a b ha hb).IsPositive ∧
    Function.Injective (negativeDiracEnergyResolvent s ρ a b ha hb) ∧
    DenseRange (negativeDiracEnergyResolvent s ρ a b ha hb) :=
  ⟨negativeDiracEnergyResolvent_isCompactOperator s ρ a b ha hb,
    negativeDiracEnergyResolvent_isPositive s ρ a b ha hb,
    negativeDiracEnergyResolvent_injective s ρ a b ha hb,
    negativeDiracEnergyResolvent_denseRange s ρ a b ha hb⟩

example (j : negativeDiracEnergyMode s ρ a b ha hb) :
    negativeDiracEnergyResolvent s ρ a b ha hb (negativeDiracEnergyEigenbasis s ρ a b ha hb j) =
      (j.1 : ℂ) • negativeDiracEnergyEigenbasis s ρ a b ha hb j :=
  negativeDiracEnergyEigenbasis_apply s ρ a b ha hb j

example (f : H₋) :
    HasSum (fun j => (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr f j •
      negativeDiracEnergyEigenbasis s ρ a b ha hb j) f :=
  negativeDiracEnergyEigenbasis_hasSum s ρ a b ha hb f

end Negative

end Smoothability.SpinSpinCCompatibility
