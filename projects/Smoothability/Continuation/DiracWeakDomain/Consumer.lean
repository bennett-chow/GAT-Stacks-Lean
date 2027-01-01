import Continuation.DiracWeakDomain.All
import Continuation.DiracWeakDomain.OriginalConsumer
import Continuation.DiracWeakDomain.SelfAdjointConsumer

/-! Public consumers of the unchanged named chiral operators and actual energy solutions. -/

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

example (x : H₊) (y : H₋) :
    (∀ v : V₋, inner ℂ (D₋ v) x = inner ℂ (i₋ v) y) ↔
      ∃ u : V₊, i₊ u = x ∧ D₊ u = y :=
  upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb x y

example (f : H₊) :
    let u := positiveDiracEnergySolution s ρ a b ha hb f
    ∃ v : V₋, i₋ v = D₊ u ∧ D₋ v = f - i₊ u :=
  positiveDiracEnergySolution_dirac_pair s ρ a b ha hb f

example (x : H₋) (y : H₊) :
    (∀ v : V₊, inner ℂ (D₊ v) x = inner ℂ (i₊ v) y) ↔
      ∃ u : V₋, i₋ u = x ∧ D₋ u = y :=
  upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb x y

example (f : H₋) :
    let u := negativeDiracEnergySolution s ρ a b ha hb f
    ∃ v : V₊, i₊ v = D₋ u ∧ D₊ v = f - i₋ u :=
  negativeDiracEnergySolution_dirac_pair s ρ a b ha hb f

end Smoothability.SpinSpinCCompatibility
