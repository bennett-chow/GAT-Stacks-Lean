import Continuation.DiracSpectralPairing.Cokernel
import Continuation.DiracSpectralPairing.Analysis.FiniteCancellation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite weighted spectral cancellation equals the unchanged analytic chiral index. -/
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
private local instance spectralCancellationBorel : MeasurableSpace M := borel M
private local instance spectralCancellationBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

local notation "V₊" => H1 (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "V₋" => H1 (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₊" => Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "H₋" => Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₊" => HermitianSectionH1.inclusion (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "i₋" => HermitianSectionH1.inclusion (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  negativeEnergyH1Inner negativeEnergyL2Inner

open ContinuousLinearMap
open IndexTheory.SpinCIndex.ProWeakPairingFromDomainsConsumer

attribute [local instance] positiveEnergyH1Complete negativeEnergyH1Complete

/-- Every finite actual weak-spectral balance containing zero equals the original
analytic index when the same weight is used on both chiralities and its zero value is one. -/
theorem finite_chiralWeakEnergy_weighted_index
    (S : Finset ℝ) (h0 : 0 ∈ S) (weight : ℝ → ℂ) (hw : weight 0 = 1) :
    (∑ r ∈ S, weight r *
      ((Module.finrank ℂ (weakEnergyEigenspace i₊ D₊ r) : ℂ) -
        (Module.finrank ℂ (weakEnergyEigenspace i₋ D₋ r) : ℂ))) =
      (D₊.toLinearMap.index : ℂ) :=
  Smoothability.DiracSpectralPairing.finite_weakEnergy_weighted_index i₊ i₋ D₊ D₋
    (chiralWeakEnergy_finrank_eq s ρ a b ha hb)
    (index_upstream_positiveH1Dirac_eq_kernel_sub s ρ a b ha hb) S h0 weight hw

/-- Actual exponential weights give the same finite spectral index balance at
all nonnegative times. No infinite heat trace or trace-class assertion is made. -/
theorem finite_chiralWeakHeat_index (S : Finset ℝ) (h0 : 0 ∈ S) (t : ℝ≥0) :
    (∑ r ∈ S, (Real.exp (-r * t) : ℂ) *
      ((Module.finrank ℂ (weakEnergyEigenspace i₊ D₊ r) : ℂ) -
        (Module.finrank ℂ (weakEnergyEigenspace i₋ D₋ r) : ℂ))) =
      (D₊.toLinearMap.index : ℂ) :=
  finite_chiralWeakEnergy_weighted_index s ρ a b ha hb S h0
    (fun r => (Real.exp (-r * t) : ℂ)) (by simp)
end Smoothability.SpinSpinCCompatibility
