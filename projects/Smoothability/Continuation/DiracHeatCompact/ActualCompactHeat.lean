import Continuation.DiracHeat.Semigroup
import Continuation.DiracHeatCompact.Analysis.CompactEnergyHeat

/-! Receiving theorems: compactness of the existing actual chiral heat operators. -/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff NNReal
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance compactEnergyHeatBorel : MeasurableSpace M := borel M
private local instance compactEnergyHeatBorelSpace : BorelSpace M := ⟨rfl⟩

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

/-- The existing named heat operator is compact for every strictly positive time. -/
theorem positiveDiracHeat_isCompactOperator (t : ℝ≥0) (ht : 0 < t) :
    IsCompactOperator (positiveDiracHeat s ρ a b ha hb t) := by
  rw [positiveDiracHeat_eq]
  exact ContinuousLinearMap.energyHeat_isCompactOperator (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_positiveDonorH1Inclusion s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb) t ht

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

/-- The existing named heat operator is compact for every strictly positive time. -/
theorem negativeDiracHeat_isCompactOperator (t : ℝ≥0) (ht : 0 < t) :
    IsCompactOperator (negativeDiracHeat s ρ a b ha hb t) := by
  rw [negativeDiracHeat_eq]
  exact ContinuousLinearMap.energyHeat_isCompactOperator (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_negativeDonorH1Inclusion s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb) t ht

end Negative

end Smoothability.SpinSpinCCompatibility
