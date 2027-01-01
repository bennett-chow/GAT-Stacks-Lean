import Continuation.DiracHeatSupertrace.All

/-! The actual Spin quaternionic index parity is visible in the analytic heat supertrace. -/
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
private local instance spectralIndexBorel : MeasurableSpace M := borel M
private local instance spectralIndexBorelSpace : BorelSpace M := ⟨rfl⟩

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

/-- For actual tangent-Spin geometry the complex analytic heat supertrace is
twice an integer, using the original named index and its proved parity. -/
example {κp κm : Type*} (ep : HilbertBasis κp ℂ H₊) (em : HilbertBasis κm ℂ H₋)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ k : ℤ,
      (∑' j, inner ℂ (ep j) (positiveDiracHeat s ρ a b ha hb t (ep j))) -
        (∑' j, inner ℂ (em j) (negativeDiracHeat s ρ a b ha hb t (em j))) = (2 * k : ℤ) := by
  have he := even_index_upstream_positiveH1Dirac s ρ a b ha hb
  rw [index_upstream_positiveH1Dirac s ρ a b ha hb] at he
  obtain ⟨k, hk⟩ := he
  have hk' : s.positiveSpinorH1Dirac.toLinearMap.index = 2 * k := by linarith
  exact ⟨k, (diracHeat_supertrace_eq_index s ρ a b ha hb ep em t ht).trans
    (congrArg (fun n : ℤ => (n : ℂ)) hk')⟩

end Smoothability.SpinSpinCCompatibility
