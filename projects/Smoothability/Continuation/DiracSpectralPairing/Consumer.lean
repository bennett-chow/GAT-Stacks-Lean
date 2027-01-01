import Continuation.DiracSpectralPairing.All

/-! Standalone consumer of the actual weak H1 spectral pairing. -/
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
private local instance spectralPairConsumerBorel : MeasurableSpace M := borel M
private local instance spectralPairConsumerBorelSpace : BorelSpace M := ⟨rfl⟩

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

example (r : ℝ) (hr : r ≠ 0)
    (u : weakEnergyEigenspace i₊ D₊ r) :
    i₋ (chiralWeakEnergyEquiv s ρ a b ha hb r hr u).val = D₊ u.val :=
  chiralWeakEnergyEquiv_inclusion s ρ a b ha hb r hr u

example (r : ℝ) (hr : r ≠ 0)
    (v : weakEnergyEigenspace i₋ D₋ r) :
    i₊ ((chiralWeakEnergyEquiv s ρ a b ha hb r hr).symm v).val =
      (r : ℂ)⁻¹ • D₋ v.val :=
  chiralWeakEnergyEquiv_symm_inclusion s ρ a b ha hb r hr v

example (r : ℝ) (hr : r ≠ 0)
    (e : weakEnergyEigenspace i₊ D₊ r ≃ₗ[ℂ] weakEnergyEigenspace i₋ D₋ r)
    (he : ∀ u, i₋ (e u).val = D₊ u.val) :
    e = chiralWeakEnergyEquiv s ρ a b ha hb r hr :=
  chiralWeakEnergyEquiv_unique s ρ a b ha hb r hr e he

example (r : ℝ) (hr : r ≠ 0) :
    Module.finrank ℂ (weakEnergyEigenspace i₊ D₊ r) =
      Module.finrank ℂ (weakEnergyEigenspace i₋ D₋ r) :=
  chiralWeakEnergy_finrank_eq s ρ a b ha hb r hr

example : weakEnergyEigenspace i₊ D₊ 0 = D₊.ker :=
  positiveWeakEnergy_zero s ρ a b ha hb 

example : weakEnergyEigenspace i₋ D₋ 0 = D₋.ker :=
  negativeWeakEnergy_zero s ρ a b ha hb 

attribute [local instance] positiveEnergyH1Complete negativeEnergyH1Complete

example (r : ℝ) :
    FiniteDimensional ℂ (weakEnergyEigenspace i₊ D₊ r) :=
  positiveWeakEnergy_finiteDimensional s ρ a b ha hb r

example (r : ℝ) :
    FiniteDimensional ℂ (weakEnergyEigenspace i₋ D₋ r) :=
  negativeWeakEnergy_finiteDimensional s ρ a b ha hb r

example (u : D₋.ker) :
    (positiveDiracCokernelEquivNegativeKernel s ρ a b ha hb).symm u =
      Submodule.Quotient.mk (i₋ u.val) :=
  positiveDiracCokernelEquivNegativeKernel_symm_apply s ρ a b ha hb u

example (u : D₊.ker) :
    (negativeDiracCokernelEquivPositiveKernel s ρ a b ha hb).symm u =
      Submodule.Quotient.mk (i₊ u.val) :=
  negativeDiracCokernelEquivPositiveKernel_symm_apply s ρ a b ha hb u

example :
    D₊.toLinearMap.index = (Module.finrank ℂ D₊.ker : ℤ) - Module.finrank ℂ D₋.ker :=
  index_upstream_positiveH1Dirac_eq_kernel_sub s ρ a b ha hb

example :
    D₋.toLinearMap.index = (Module.finrank ℂ D₋.ker : ℤ) - Module.finrank ℂ D₊.ker :=
  index_upstream_negativeH1Dirac_eq_kernel_sub s ρ a b ha hb

example
    (S : Finset ℝ) (h0 : 0 ∈ S) (weight : ℝ → ℂ) (hw : weight 0 = 1) :
    (∑ r ∈ S, weight r *
      ((Module.finrank ℂ (weakEnergyEigenspace i₊ D₊ r) : ℂ) -
        (Module.finrank ℂ (weakEnergyEigenspace i₋ D₋ r) : ℂ))) =
      (D₊.toLinearMap.index : ℂ) :=
  finite_chiralWeakEnergy_weighted_index s ρ a b ha hb S h0 weight hw

example (S : Finset ℝ) (h0 : 0 ∈ S) (t : ℝ≥0) :
    (∑ r ∈ S, (Real.exp (-r * t) : ℂ) *
      ((Module.finrank ℂ (weakEnergyEigenspace i₊ D₊ r) : ℂ) -
        (Module.finrank ℂ (weakEnergyEigenspace i₋ D₋ r) : ℂ))) =
      (D₊.toLinearMap.index : ℂ) :=
  finite_chiralWeakHeat_index s ρ a b ha hb S h0 t

end Smoothability.SpinSpinCCompatibility
