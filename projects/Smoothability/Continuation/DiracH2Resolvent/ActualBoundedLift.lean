import Continuation.DiracH2Resolvent.ClosedGraphLift
import Continuation.DiracH2Resolvent.ActualEnergyLift
import Continuation.DiracH2Faithfulness.ActualFaithfulness

/-! Unique bounded lifts of the unchanged actual energy resolvents to original H2. -/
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

private local instance positiveH2NormedSpace : NormedSpace ℂ Z₊ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

private local instance negativeH2NormedSpace : NormedSpace ℂ Z₋ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

/-- The same actual L2 energy resolvent has a unique bounded lift to original H2. -/
theorem existsUnique_positiveDiracEnergyResolvent_H2 :
    ∃! Q : L₊ →L[ℂ] Z₊,
      (HermitianSectionH2.inclusion I s.metric ρ a b ha hb).comp Q =
        positiveDiracEnergyResolvent s ρ a b ha hb :=
  DiracH2Resolvent.existsUnique_continuous_lift_of_range
    (𝕜 := ℂ) (X := L₊) (Z := Z₊) (H := L₊)
    (nsZ := positiveH2NormedSpace s ρ a b ha hb)
    (cZ := HermitianSectionH2.h2Complete (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (positiveDonorH2Inclusion_injective s ρ a b ha hb)
    (positiveDiracEnergyResolvent s ρ a b ha hb)
    (exists_positiveDiracEnergyResolvent_H2_lift s ρ a b ha hb)

/-- The uniquely determined original-H2 lift of the actual energy resolvent. -/
def positiveDiracEnergyResolventH2 : L₊ →L[ℂ] Z₊ :=
  (existsUnique_positiveDiracEnergyResolvent_H2 s ρ a b ha hb).choose

/-- Projection returns exactly the pre-existing original L2 resolvent. -/
theorem positiveDiracEnergyResolventH2_inclusion :
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb).comp
      (positiveDiracEnergyResolventH2 s ρ a b ha hb) =
        positiveDiracEnergyResolvent s ρ a b ha hb :=
  (existsUnique_positiveDiracEnergyResolvent_H2 s ρ a b ha hb).choose_spec.1

/-- The H1 entry of the bounded lift is the original variational energy solution. -/
theorem positiveDiracEnergyResolventH2_toH1 (f : L₊) :
    HermitianSectionH2.toH1 I s.metric ρ a b ha hb
      (positiveDiracEnergyResolventH2 s ρ a b ha hb f) =
        positiveDiracEnergySolution s ρ a b ha hb f := by
  apply positiveDonorH1Inclusion_injective s ρ a b ha hb
  exact (DFunLike.congr_fun (positiveDiracEnergyResolventH2_inclusion s ρ a b ha hb) f).trans
    (positiveDiracEnergyResolvent_apply s ρ a b ha hb f)

/-- The bounded H2 lift solves the original shifted chiral square. -/
theorem positiveDiracEnergyResolventH2_dirac_equation (f : L₊) :
    D₋ (positiveNativeH2Dirac s ρ a b ha hb
      (positiveDiracEnergyResolventH2 s ρ a b ha hb f)) =
        f - positiveDiracEnergyResolvent s ρ a b ha hb f :=
  DiracH2Resolvent.property_of_first_entry
    (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.toH1_injective I s.metric ρ a b ha hb)
    (fun z : Z₊ => D₋ (positiveNativeH2Dirac s ρ a b ha hb z) =
      f - positiveDiracEnergyResolvent s ρ a b ha hb f)
    (positiveDiracEnergyResolventH2 s ρ a b ha hb f)
    (positiveDiracEnergySolution s ρ a b ha hb f)
    (positiveDiracEnergyResolventH2_toH1 s ρ a b ha hb f)
    (exists_positiveDiracEnergyResolvent_H2_pair s ρ a b ha hb f)

/-- The same actual L2 energy resolvent has a unique bounded lift to original H2. -/
theorem existsUnique_negativeDiracEnergyResolvent_H2 :
    ∃! Q : L₋ →L[ℂ] Z₋,
      (HermitianSectionH2.inclusion I s.metric ρ a b ha hb).comp Q =
        negativeDiracEnergyResolvent s ρ a b ha hb :=
  DiracH2Resolvent.existsUnique_continuous_lift_of_range
    (𝕜 := ℂ) (X := L₋) (Z := Z₋) (H := L₋)
    (nsZ := negativeH2NormedSpace s ρ a b ha hb)
    (cZ := HermitianSectionH2.h2Complete (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (negativeDonorH2Inclusion_injective s ρ a b ha hb)
    (negativeDiracEnergyResolvent s ρ a b ha hb)
    (exists_negativeDiracEnergyResolvent_H2_lift s ρ a b ha hb)

/-- The uniquely determined original-H2 lift of the actual energy resolvent. -/
def negativeDiracEnergyResolventH2 : L₋ →L[ℂ] Z₋ :=
  (existsUnique_negativeDiracEnergyResolvent_H2 s ρ a b ha hb).choose

/-- Projection returns exactly the pre-existing original L2 resolvent. -/
theorem negativeDiracEnergyResolventH2_inclusion :
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb).comp
      (negativeDiracEnergyResolventH2 s ρ a b ha hb) =
        negativeDiracEnergyResolvent s ρ a b ha hb :=
  (existsUnique_negativeDiracEnergyResolvent_H2 s ρ a b ha hb).choose_spec.1

/-- The H1 entry of the bounded lift is the original variational energy solution. -/
theorem negativeDiracEnergyResolventH2_toH1 (f : L₋) :
    HermitianSectionH2.toH1 I s.metric ρ a b ha hb
      (negativeDiracEnergyResolventH2 s ρ a b ha hb f) =
        negativeDiracEnergySolution s ρ a b ha hb f := by
  apply negativeDonorH1Inclusion_injective s ρ a b ha hb
  exact (DFunLike.congr_fun (negativeDiracEnergyResolventH2_inclusion s ρ a b ha hb) f).trans
    (negativeDiracEnergyResolvent_apply s ρ a b ha hb f)

/-- The bounded H2 lift solves the original shifted chiral square. -/
theorem negativeDiracEnergyResolventH2_dirac_equation (f : L₋) :
    D₊ (negativeNativeH2Dirac s ρ a b ha hb
      (negativeDiracEnergyResolventH2 s ρ a b ha hb f)) =
        f - negativeDiracEnergyResolvent s ρ a b ha hb f :=
  DiracH2Resolvent.property_of_first_entry
    (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (HermitianSectionH2.toH1_injective I s.metric ρ a b ha hb)
    (fun z : Z₋ => D₊ (negativeNativeH2Dirac s ρ a b ha hb z) =
      f - negativeDiracEnergyResolvent s ρ a b ha hb f)
    (negativeDiracEnergyResolventH2 s ρ a b ha hb f)
    (negativeDiracEnergySolution s ρ a b ha hb f)
    (negativeDiracEnergyResolventH2_toH1 s ρ a b ha hb f)
    (exists_negativeDiracEnergyResolvent_H2_pair s ρ a b ha hb f)

end Smoothability.SpinSpinCCompatibility
