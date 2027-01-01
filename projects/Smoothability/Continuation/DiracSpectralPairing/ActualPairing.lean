import Continuation.DiracSpectralPairing.Analysis.InverseIntertwining
import Continuation.DiracEnergy.Resolvent
import Continuation.DiracSpectralPairing.Analysis.WeakEnergyPairing
import Continuation.DiracHeat.Analysis.WeakTranspose
import Continuation.DiracWeakDomain.Named

/-! Canonical pairing of genuine weak H1 eigenspaces of the unchanged named
chiral Dirac operators induced by the actual TangentSpinLift. -/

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
private local instance spectralPairBorel : MeasurableSpace M := borel M
private local instance spectralPairBorelSpace : BorelSpace M := ⟨rfl⟩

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

/-- The actual first derivative of every positive weak eigenvector has an
opposite original H1 representative with the prescribed second derivative. -/
theorem positiveWeakEnergy_dirac_pair (r : ℝ) (u : weakEnergyEigenspace i₊ D₊ r) :
    ∃ v : V₋, i₋ v = D₊ u.val ∧ D₋ v = (r : ℂ) • i₊ u.val := by
  apply (upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb
    (D₊ u.val) ((r : ℂ) • i₊ u.val)).mp
  exact weakEnergyEigenspace_transpose i₊ D₊ r u

/-- The opposite actual first derivative has the original positive H1 domain. -/
theorem negativeWeakEnergy_dirac_pair (r : ℝ) (u : weakEnergyEigenspace i₋ D₋ r) :
    ∃ v : V₊, i₊ v = D₋ u.val ∧ D₊ v = (r : ℂ) • i₋ u.val := by
  apply (upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb
    (D₋ u.val) ((r : ℂ) • i₋ u.val)).mp
  exact weakEnergyEigenspace_transpose i₋ D₋ r u

/-- The genuine chiral weak eigenspaces are identified by the original first
Dirac action at every nonzero real rate. -/
theorem exists_chiralWeakEnergyEquiv (r : ℝ) (hr : r ≠ 0) :
    ∃ e : weakEnergyEigenspace i₊ D₊ r ≃ₗ[ℂ] weakEnergyEigenspace i₋ D₋ r,
      ∀ u, i₋ (e u).val = D₊ u.val ∧ D₋ (e u).val = (r : ℂ) • i₊ u.val := by
  apply exists_weakEnergyDirac_linearEquiv_of_domain_pairs
    i₊ i₋ D₊ D₋ r hr
    (positiveWeakEnergy_dirac_pair s ρ a b ha hb r)
    (negativeWeakEnergy_dirac_pair s ρ a b ha hb r)
  · intro u v
    exact ((upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb
      (i₋ v) (D₋ v)).mpr ⟨v, rfl, rfl⟩) u
  · exact positiveDonorH1Inclusion_injective s ρ a b ha hb
  · exact negativeDonorH1Inclusion_injective s ρ a b ha hb

/-- The unique equivalence represented in L2 by the original positive Dirac. -/
def chiralWeakEnergyEquiv (r : ℝ) (hr : r ≠ 0) :
    weakEnergyEigenspace i₊ D₊ r ≃ₗ[ℂ] weakEnergyEigenspace i₋ D₋ r :=
  Classical.choose (exists_chiralWeakEnergyEquiv s ρ a b ha hb r hr)

/-- The chosen equivalence includes to the actual positive Dirac value. -/
theorem chiralWeakEnergyEquiv_inclusion (r : ℝ) (hr : r ≠ 0)
    (u : weakEnergyEigenspace i₊ D₊ r) :
    i₋ (chiralWeakEnergyEquiv s ρ a b ha hb r hr u).val = D₊ u.val :=
  (Classical.choose_spec (exists_chiralWeakEnergyEquiv s ρ a b ha hb r hr) u).1

/-- Its opposite original derivative is the same rate times the inclusion. -/
theorem chiralWeakEnergyEquiv_dirac (r : ℝ) (hr : r ≠ 0)
    (u : weakEnergyEigenspace i₊ D₊ r) :
    D₋ (chiralWeakEnergyEquiv s ρ a b ha hb r hr u).val = (r : ℂ) • i₊ u.val :=
  (Classical.choose_spec (exists_chiralWeakEnergyEquiv s ρ a b ha hb r hr) u).2

/-- The inverse includes to the original negative Dirac divided by the rate. -/
theorem chiralWeakEnergyEquiv_symm_inclusion (r : ℝ) (hr : r ≠ 0)
    (v : weakEnergyEigenspace i₋ D₋ r) :
    i₊ ((chiralWeakEnergyEquiv s ρ a b ha hb r hr).symm v).val =
      (r : ℂ)⁻¹ • D₋ v.val :=
  Smoothability.DiracSpectralPairing.inverse_scaled
    (chiralWeakEnergyEquiv s ρ a b ha hb r hr).toEquiv
    (fun u => i₊ u.val) (fun v => D₋ v.val) (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)
    (chiralWeakEnergyEquiv_dirac s ρ a b ha hb r hr) v

/-- The first positive derivative of the inverse is the original inclusion. -/
theorem chiralWeakEnergyEquiv_symm_dirac (r : ℝ) (hr : r ≠ 0)
    (v : weakEnergyEigenspace i₋ D₋ r) :
    D₊ ((chiralWeakEnergyEquiv s ρ a b ha hb r hr).symm v).val = i₋ v.val :=
  Smoothability.DiracSpectralPairing.inverse_value
    (chiralWeakEnergyEquiv s ρ a b ha hb r hr).toEquiv
    (fun u => D₊ u.val) (fun v => i₋ v.val)
    (chiralWeakEnergyEquiv_inclusion s ρ a b ha hb r hr) v

/-- Faithfulness shows that the displayed choice is canonical: any equivalence
represented by the same actual differential is equal to it. -/
theorem chiralWeakEnergyEquiv_unique (r : ℝ) (hr : r ≠ 0)
    (e : weakEnergyEigenspace i₊ D₊ r ≃ₗ[ℂ] weakEnergyEigenspace i₋ D₋ r)
    (he : ∀ u, i₋ (e u).val = D₊ u.val) :
    e = chiralWeakEnergyEquiv s ρ a b ha hb r hr := by
  apply LinearEquiv.ext
  intro u
  apply Subtype.ext
  apply negativeDonorH1Inclusion_injective s ρ a b ha hb
  exact (he u).trans (chiralWeakEnergyEquiv_inclusion s ρ a b ha hb r hr u).symm

/-- Opposite genuine weak eigenspaces have equal complex dimensions away from zero. -/
theorem chiralWeakEnergy_finrank_eq (r : ℝ) (hr : r ≠ 0) :
    Module.finrank ℂ (weakEnergyEigenspace i₊ D₊ r) =
      Module.finrank ℂ (weakEnergyEigenspace i₋ D₋ r) :=
  (chiralWeakEnergyEquiv s ρ a b ha hb r hr).finrank_eq

/-- Rate zero is the kernel of the unchanged original positive H1 Dirac. -/
theorem positiveWeakEnergy_zero : weakEnergyEigenspace i₊ D₊ 0 = D₊.ker :=
  weakEnergyEigenspace_zero i₊ D₊

/-- Rate zero is the kernel of the unchanged original negative H1 Dirac. -/
theorem negativeWeakEnergy_zero : weakEnergyEigenspace i₋ D₋ 0 = D₋.ker :=
  weakEnergyEigenspace_zero i₋ D₋

attribute [local instance] positiveEnergyH1Complete negativeEnergyH1Complete

/-- Accepted compact inclusion and coercivity make every positive weak rate
space genuinely finite dimensional, including its zero-mode kernel. -/
theorem positiveWeakEnergy_finiteDimensional (r : ℝ) :
    FiniteDimensional ℂ (weakEnergyEigenspace i₊ D₊ r) :=
  weakEnergyEigenspace_finiteDimensional i₊ D₊
    (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_positiveDonorH1Inclusion s ρ a b ha hb) r

/-- The opposite actual weak eigenspaces are finite dimensional as well. -/
theorem negativeWeakEnergy_finiteDimensional (r : ℝ) :
    FiniteDimensional ℂ (weakEnergyEigenspace i₋ D₋ r) :=
  weakEnergyEigenspace_finiteDimensional i₋ D₋
    (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_negativeDonorH1Inclusion s ρ a b ha hb) r

end Smoothability.SpinSpinCCompatibility
