import Continuation.DiracHeatSupertrace.WeakHeatSupertrace
import Continuation.DiracHeatSummability.All
import Continuation.DiracHeatTrace.All
import Continuation.DiracSpectralPairing.Cokernel

/-! Original weak spectral pairing cancels the actual chiral heat supertrace away from zero. -/
noncomputable section
namespace Smoothability.DiracHeatSupertrace

private theorem summable_eigenvalue_modes_of_eq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R S : X →L[ℂ] X) (h : R = S) (w : ℂ → ℝ)
    (hs : Summable (fun j : Σ μ : Module.End.Eigenvalues R.toLinearMap,
      Fin (Module.finrank ℂ (Module.End.eigenspace R.toLinearMap μ)) => w j.1)) :
    Summable (fun j : Σ μ : Module.End.Eigenvalues S.toLinearMap,
      Fin (Module.finrank ℂ (Module.End.eigenspace S.toLinearMap μ)) => w j.1) := by
  subst S
  exact hs

end Smoothability.DiracHeatSupertrace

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

private theorem positiveEnergy_heat_summable (t : ℝ≥0) (ht : 0 < t) :
    Summable (fun j : EnergyEigenmode i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) =>
      Real.exp (-energyEigenrate i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) j * t)) := by
  have hs := positiveDiracHeat_summable s ρ a b ha hb (t := (t : ℝ)) (by exact_mod_cast ht)
  have hs' : Summable (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t)) :=
    hs.congr (fun j => by congr 1; ring)
  exact DiracHeatSupertrace.summable_eigenvalue_modes_of_eq
    (positiveDiracEnergyResolvent s ρ a b ha hb)
    (energyResolvent i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb))
    (positiveDiracEnergyResolvent_eq s ρ a b ha hb)
    (fun μ => Real.exp (-(μ.re⁻¹ - 1) * t)) hs'

/-- The actual complex heat supertrace, in arbitrary chiral Hilbert bases,
is exactly the difference of the original complex H1 Dirac kernel dimensions. -/
theorem diracHeat_supertrace_eq_kernel_difference {κp κm : Type*}
    (ep : HilbertBasis κp ℂ H₊) (em : HilbertBasis κm ℂ H₋)
    (t : ℝ≥0) (ht : 0 < t) :
    (∑' j, inner ℂ (ep j) (positiveDiracHeat s ρ a b ha hb t (ep j))) -
      (∑' j, inner ℂ (em j) (negativeDiracHeat s ρ a b ha hb t (em j))) =
      (Module.finrank ℂ D₊.ker : ℂ) - (Module.finrank ℂ D₋.ker : ℂ) := by
  have h :=
    IndexTheory.SpinCIndex.WeakHeatSupertrace.energyHeat_supertrace_eq_weak_kernel_difference
      i₊ D₊ i₋ D₋ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
      (negativeH1Dirac_energy_coercive s ρ a b ha hb)
      (fun r hr => chiralWeakEnergy_finrank_eq s ρ a b ha hb r (ne_of_gt hr))
      (isCompact_positiveDonorH1Inclusion s ρ a b ha hb)
      (isCompact_negativeDonorH1Inclusion s ρ a b ha hb)
      (denseRange_inclusion (F := Spin4.positiveSpinors) I s.metric ρ a b ha hb)
      (denseRange_inclusion (F := Spin4.negativeSpinors) I s.metric ρ a b ha hb)
      ep em t (positiveEnergy_heat_summable s ρ a b ha hb t ht)
  simpa only [positiveDiracHeat_eq, negativeDiracHeat_eq] using h

end Smoothability.SpinSpinCCompatibility
