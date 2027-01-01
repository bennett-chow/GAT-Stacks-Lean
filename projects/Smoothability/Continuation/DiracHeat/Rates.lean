import Continuation.DiracEnergy.Spectral
import Continuation.DiracHeat.Analysis.EnergyEigenbasisTail

/-! The actual nonnegative rates of the original chiral energy resolvents. -/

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
private local instance energyRateBorel : MeasurableSpace M := borel M
private local instance energyRateBorelSpace : BorelSpace M := ⟨rfl⟩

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

/-- The original rate is the real resolvent eigenvalue inverse minus the unit shift. -/
def positiveDiracEnergyRate (j : positiveDiracEnergyMode s ρ a b ha hb) : ℝ :=
  (j.1 : ℂ).re⁻¹ - 1

/-- The named rate is literally the original donor energyEigenrate. -/
theorem positiveDiracEnergyRate_eq (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracEnergyRate s ρ a b ha hb j =
      ContinuousLinearMap.energyEigenrate (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) j := rfl

/-- Positivity and contraction of the actual resolvent give a nonnegative rate. -/
theorem positiveDiracEnergyRate_nonneg (j : positiveDiracEnergyMode s ρ a b ha hb) :
    0 ≤ positiveDiracEnergyRate s ρ a b ha hb j :=
  ContinuousLinearMap.energyEigenrate_nonneg (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb) j

/-- Restoring the shift returns the original actual eigenvalue. -/
theorem positiveDiracEnergyRate_inv_add_one (j : positiveDiracEnergyMode s ρ a b ha hb) :
    ((positiveDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ = (j.1 : ℂ) :=
  ContinuousLinearMap.energyEigenrate_inv_add_one (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) j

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

/-- The original rate is the real resolvent eigenvalue inverse minus the unit shift. -/
def negativeDiracEnergyRate (j : negativeDiracEnergyMode s ρ a b ha hb) : ℝ :=
  (j.1 : ℂ).re⁻¹ - 1

/-- The named rate is literally the original donor energyEigenrate. -/
theorem negativeDiracEnergyRate_eq (j : negativeDiracEnergyMode s ρ a b ha hb) :
    negativeDiracEnergyRate s ρ a b ha hb j =
      ContinuousLinearMap.energyEigenrate (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb) j := rfl

/-- Positivity and contraction of the actual resolvent give a nonnegative rate. -/
theorem negativeDiracEnergyRate_nonneg (j : negativeDiracEnergyMode s ρ a b ha hb) :
    0 ≤ negativeDiracEnergyRate s ρ a b ha hb j :=
  ContinuousLinearMap.energyEigenrate_nonneg (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb) j

/-- Restoring the shift returns the original actual eigenvalue. -/
theorem negativeDiracEnergyRate_inv_add_one (j : negativeDiracEnergyMode s ρ a b ha hb) :
    ((negativeDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ = (j.1 : ℂ) :=
  ContinuousLinearMap.energyEigenrate_inv_add_one (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb) j

end Negative

end Smoothability.SpinSpinCCompatibility
