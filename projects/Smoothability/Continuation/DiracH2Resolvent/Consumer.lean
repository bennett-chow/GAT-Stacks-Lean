import Continuation.DiracH2Resolvent.All
import Continuation.DiracH2Resolvent.GenericConsumer

/-! Receiving consumers retain the original energy solution, resolvent and chiral square. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance energyLiftBorel : MeasurableSpace M := borel M
private local instance energyLiftBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

example : ∃! Q : L₊ →L[ℂ] Z₊,
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb).comp Q =
      positiveDiracEnergyResolvent s ρ a b ha hb :=
  existsUnique_positiveDiracEnergyResolvent_H2 s ρ a b ha hb

example (f : L₊) :
    D₋ (positiveNativeH2Dirac s ρ a b ha hb
      (positiveDiracEnergyResolventH2 s ρ a b ha hb f)) =
        f - positiveDiracEnergyResolvent s ρ a b ha hb f :=
  positiveDiracEnergyResolventH2_dirac_equation s ρ a b ha hb f

example :
    (HermitianSectionH2.toH1 I s.metric ρ a b ha hb).comp
      (positiveDiracEnergyResolventH2 s ρ a b ha hb) =
        positiveDiracEnergySolution s ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro f
  exact positiveDiracEnergyResolventH2_toH1 s ρ a b ha hb f

example : ∃! Q : L₋ →L[ℂ] Z₋,
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb).comp Q =
      negativeDiracEnergyResolvent s ρ a b ha hb :=
  existsUnique_negativeDiracEnergyResolvent_H2 s ρ a b ha hb

example (f : L₋) :
    D₊ (negativeNativeH2Dirac s ρ a b ha hb
      (negativeDiracEnergyResolventH2 s ρ a b ha hb f)) =
        f - negativeDiracEnergyResolvent s ρ a b ha hb f :=
  negativeDiracEnergyResolventH2_dirac_equation s ρ a b ha hb f

example :
    (HermitianSectionH2.toH1 I s.metric ρ a b ha hb).comp
      (negativeDiracEnergyResolventH2 s ρ a b ha hb) =
        negativeDiracEnergySolution s ρ a b ha hb := by
  apply ContinuousLinearMap.ext
  intro f
  exact negativeDiracEnergyResolventH2_toH1 s ρ a b ha hb f

end Smoothability.SpinSpinCCompatibility
