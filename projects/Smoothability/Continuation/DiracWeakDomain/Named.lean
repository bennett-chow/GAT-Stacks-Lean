import Continuation.DiracWeakDomain.Analysis.Transport
import Continuation.DiracWeakDomain.Chiral
import Continuation.DiracEnergy.Resolvent
import Continuation.SpinCCompatibility.NativeNamedChoiceCompatibility
import Continuation.SpinCCompatibility.H1InclusionCompatibility

/-! # Weak domains of the unchanged named donor H1 operators

Specialized to the SpinC cocycle and connection constructed
from the actual Spin lift. The local notations abbreviate the unchanged donor
carriers, inclusions and original choice-defined operators.
-/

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
private local instance namedWeakDomainBorel : MeasurableSpace M := borel M
private local instance namedWeakDomainBorelSpace : BorelSpace M := ⟨rfl⟩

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

/-- The literal negative named H1 domain is the adjoint weak domain of the
literal positive named H1 operator for the constructed Spin geometry. -/
theorem upstream_negativeH1Dirac_weak_domain_iff (x : H₋) (y : H₊) :
    (∀ v : V₊, inner ℂ (D₊ v) x = inner ℂ (i₊ v) y) ↔
      ∃ u : V₋, i₋ u = x ∧ D₋ u = y := by
  exact Smoothability.DiracWeakDomain.weak_domain_iff_transport
    s.positiveSpinorH1ToL2 s.positiveSpinorH1Dirac
    s.negativeSpinorH1ToL2 s.negativeSpinorH1Dirac
    i₊ D₊ i₋ D₋
    (positiveH1Equiv s ρ a b ha hb) (negativeH1Equiv s ρ a b ha hb)
    (positiveL2Equiv s) (negativeL2Equiv s)
    (positiveH1Equiv_inclusion s ρ a b ha hb)
    (upstream_positiveH1Dirac_intertwines s ρ a b ha hb)
    (negativeH1Equiv_inclusion s ρ a b ha hb)
    (upstream_negativeH1Dirac_intertwines s ρ a b ha hb)
    (fun x y => s.negativeSpinorH1Dirac_weak_domain_iff x y) x y

/-- The literal positive named H1 domain is the adjoint weak domain of the
literal negative named H1 operator for the constructed Spin geometry. -/
theorem upstream_positiveH1Dirac_weak_domain_iff (x : H₊) (y : H₋) :
    (∀ v : V₋, inner ℂ (D₋ v) x = inner ℂ (i₋ v) y) ↔
      ∃ u : V₊, i₊ u = x ∧ D₊ u = y := by
  exact Smoothability.DiracWeakDomain.weak_domain_iff_transport
    s.negativeSpinorH1ToL2 s.negativeSpinorH1Dirac
    s.positiveSpinorH1ToL2 s.positiveSpinorH1Dirac
    i₋ D₋ i₊ D₊
    (negativeH1Equiv s ρ a b ha hb) (positiveH1Equiv s ρ a b ha hb)
    (negativeL2Equiv s) (positiveL2Equiv s)
    (negativeH1Equiv_inclusion s ρ a b ha hb)
    (upstream_negativeH1Dirac_intertwines s ρ a b ha hb)
    (positiveH1Equiv_inclusion s ρ a b ha hb)
    (upstream_positiveH1Dirac_intertwines s ρ a b ha hb)
    (fun x y => s.positiveSpinorH1Dirac_weak_domain_iff x y) x y

end Smoothability.SpinSpinCCompatibility
