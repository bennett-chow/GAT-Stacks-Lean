import Continuation.DiracSpectralPairing.Analysis.Cokernel
import Continuation.DiracSpectralPairing.ActualPairing
import Continuation.SpinCCompatibility.NativeNamedChoiceCompatibility

/-! Actual chiral cokernels and the existing analytic index as a zero-mode difference. -/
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

/-- The actual positive cokernel is identified with the original opposite kernel. -/
def positiveDiracCokernelEquivNegativeKernel : (H₋ ⧸ D₊.range) ≃ₗ[ℂ] D₋.ker :=
  Smoothability.DiracSpectralPairing.cokernelEquivOppositeKernel i₊ i₋ D₊ D₋
    (upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb)
    (negativeDonorH1Inclusion_injective s ρ a b ha hb)
    (isFredholm_upstream_positiveH1Dirac s ρ a b ha hb).isClosed_range

/-- The inverse retains precisely the original opposite-kernel inclusion class. -/
theorem positiveDiracCokernelEquivNegativeKernel_symm_apply (u : D₋.ker) :
    (positiveDiracCokernelEquivNegativeKernel s ρ a b ha hb).symm u =
      Submodule.Quotient.mk (i₋ u.val) :=
  Smoothability.DiracSpectralPairing.cokernelEquivOppositeKernel_symm_apply i₊ i₋ D₊ D₋
    (upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb)
    (negativeDonorH1Inclusion_injective s ρ a b ha hb)
    (isFredholm_upstream_positiveH1Dirac s ρ a b ha hb).isClosed_range u

/-- The unchanged positive analytic index is the difference of the actual zero modes. -/
theorem index_upstream_positiveH1Dirac_eq_kernel_sub :
    D₊.toLinearMap.index = (Module.finrank ℂ D₊.ker : ℤ) - Module.finrank ℂ D₋.ker :=
  Smoothability.DiracSpectralPairing.index_eq_kernel_sub_opposite_kernel i₊ i₋ D₊ D₋
    (upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb)
    (negativeDonorH1Inclusion_injective s ρ a b ha hb)
    (isFredholm_upstream_positiveH1Dirac s ρ a b ha hb).isClosed_range

/-- The actual negative cokernel is identified with the original opposite kernel. -/
def negativeDiracCokernelEquivPositiveKernel : (H₊ ⧸ D₋.range) ≃ₗ[ℂ] D₊.ker :=
  Smoothability.DiracSpectralPairing.cokernelEquivOppositeKernel i₋ i₊ D₋ D₊
    (upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb)
    (positiveDonorH1Inclusion_injective s ρ a b ha hb)
    (isFredholm_upstream_negativeH1Dirac s ρ a b ha hb).isClosed_range

/-- The inverse retains precisely the original opposite-kernel inclusion class. -/
theorem negativeDiracCokernelEquivPositiveKernel_symm_apply (u : D₊.ker) :
    (negativeDiracCokernelEquivPositiveKernel s ρ a b ha hb).symm u =
      Submodule.Quotient.mk (i₊ u.val) :=
  Smoothability.DiracSpectralPairing.cokernelEquivOppositeKernel_symm_apply i₋ i₊ D₋ D₊
    (upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb)
    (positiveDonorH1Inclusion_injective s ρ a b ha hb)
    (isFredholm_upstream_negativeH1Dirac s ρ a b ha hb).isClosed_range u

/-- The unchanged negative analytic index is the difference of the actual zero modes. -/
theorem index_upstream_negativeH1Dirac_eq_kernel_sub :
    D₋.toLinearMap.index = (Module.finrank ℂ D₋.ker : ℤ) - Module.finrank ℂ D₊.ker :=
  Smoothability.DiracSpectralPairing.index_eq_kernel_sub_opposite_kernel i₋ i₊ D₋ D₊
    (upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb)
    (positiveDonorH1Inclusion_injective s ρ a b ha hb)
    (isFredholm_upstream_negativeH1Dirac s ρ a b ha hb).isClosed_range

end Smoothability.SpinSpinCCompatibility
