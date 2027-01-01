import Continuation.DiracH2Resolvent.EnergyPairLift
import Continuation.DiracLocalGraph.ActualH2Regularity
import Continuation.DiracWeakDomain.ResolventPair

/-! Pointwise original H2 lifts of the actual induced-Spin energy resolvents.

Receiving proof, not a copied donor declaration. The first Dirac partner is produced by
`DiracWeakDomain.ResolventPair`; actual H2 regularity then realizes that original H1 pair.
The energy solution, resolvent, named H1 operators, native H2 operators and inclusions
are unchanged. No boundedness or higher-domain premise is assumed here.

-/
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

/-- The actual positive energy solution has an original H2 lift whose actual first
Dirac image solves the shifted equation under the original named negative H1 Dirac. -/
theorem exists_positiveDiracEnergyResolvent_H2_pair (f : L₊) :
    ∃ z : Z₊,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z =
        positiveDiracEnergySolution s ρ a b ha hb f ∧
      D₋ (positiveNativeH2Dirac s ρ a b ha hb z) =
        f - positiveDiracEnergyResolvent s ρ a b ha hb f := by
  apply DiracH2Resolvent.exists_lifted_pair
    (HermitianSectionH2.toH1 I s.metric ρ a b ha hb)
    (positiveNativeH2Dirac s ρ a b ha hb) i₋ D₊ D₋
    (fun u v hD => (existsUnique_positiveNativeH2_of_H1_Dirac s ρ a b ha hb u v
      ((DFunLike.congr_fun (positiveNativeH1Dirac_eq_upstream s ρ a b ha hb) u).trans hD)).exists)
  exact positiveDiracEnergySolution_dirac_pair s ρ a b ha hb f

/-- The actual negative energy solution has an original H2 lift whose actual first
Dirac image solves the shifted equation under the original named positive H1 Dirac. -/
theorem exists_negativeDiracEnergyResolvent_H2_pair (f : L₋) :
    ∃ z : Z₋,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z =
        negativeDiracEnergySolution s ρ a b ha hb f ∧
      D₊ (negativeNativeH2Dirac s ρ a b ha hb z) =
        f - negativeDiracEnergyResolvent s ρ a b ha hb f := by
  apply DiracH2Resolvent.exists_lifted_pair
    (HermitianSectionH2.toH1 I s.metric ρ a b ha hb)
    (negativeNativeH2Dirac s ρ a b ha hb) i₊ D₋ D₊
    (fun u v hD => (existsUnique_negativeNativeH2_of_H1_Dirac s ρ a b ha hb u v
      ((DFunLike.congr_fun (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb) u).trans hD)).exists)
  exact negativeDiracEnergySolution_dirac_pair s ρ a b ha hb f

/-- Every actual positive energy-resolvent value is in the image of the unchanged H2 inclusion. -/
theorem exists_positiveDiracEnergyResolvent_H2_lift (f : L₊) :
    ∃ z : Z₊, HermitianSectionH2.inclusion I s.metric ρ a b ha hb z =
      positiveDiracEnergyResolvent s ρ a b ha hb f :=
  DiracH2Resolvent.exists_inclusion_of_first_entry
    (HermitianSectionH2.toH1 I s.metric ρ a b ha hb)
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb) i₊
    (positiveDiracEnergySolution s ρ a b ha hb f)
    (positiveDiracEnergyResolvent s ρ a b ha hb f) (fun _ => rfl)
    (positiveDiracEnergyResolvent_apply s ρ a b ha hb f).symm
    (exists_positiveDiracEnergyResolvent_H2_pair s ρ a b ha hb f)

/-- Every actual negative energy-resolvent value is in the image of the unchanged H2 inclusion. -/
theorem exists_negativeDiracEnergyResolvent_H2_lift (f : L₋) :
    ∃ z : Z₋, HermitianSectionH2.inclusion I s.metric ρ a b ha hb z =
      negativeDiracEnergyResolvent s ρ a b ha hb f :=
  DiracH2Resolvent.exists_inclusion_of_first_entry
    (HermitianSectionH2.toH1 I s.metric ρ a b ha hb)
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb) i₋
    (negativeDiracEnergySolution s ρ a b ha hb f)
    (negativeDiracEnergyResolvent s ρ a b ha hb f) (fun _ => rfl)
    (negativeDiracEnergyResolvent_apply s ρ a b ha hb f).symm
    (exists_negativeDiracEnergyResolvent_H2_pair s ρ a b ha hb f)

end Smoothability.SpinSpinCCompatibility
