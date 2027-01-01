import Continuation.DiracH2Resolvent.ActualBoundedLift
import Continuation.DiracHeat.Rates

/-! The actual shifted Dirac square is inverted on every original H2 input. -/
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

local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "p₂" => HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

/-- The original completed positive Dirac square, in the original L2 codomain. -/
def positiveNativeH2DiracSquare : Z₊ →L[ℂ] L₊ :=
  (D₋).comp (positiveNativeH2Dirac s ρ a b ha hb)

/-- The shifted original H2 square has precisely its original H1 variational solution. -/
theorem positiveDiracEnergySolution_shifted_H2 (u : Z₊) :
    positiveDiracEnergySolution s ρ a b ha hb
      (j₂ u + positiveNativeH2DiracSquare s ρ a b ha hb u) = p₂ u := by
  apply positiveDiracEnergySolution_unique
  intro v
  have hg := (upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb
    (i₋ (positiveNativeH2Dirac s ρ a b ha hb u))
    (D₋ (positiveNativeH2Dirac s ρ a b ha hb u))).mpr
      ⟨positiveNativeH2Dirac s ρ a b ha hb u, rfl, rfl⟩
  have hs := congrArg (starRingEnd ℂ) (hg v)
  simp only [inner_conj_symm] at hs
  have hx := congrArg (fun z : L₋ => inner ℂ z (D₊ v))
    (positiveNativeH2Dirac_inclusion s ρ a b ha hb u)
  exact (congrArg (fun z : ℂ => inner ℂ (j₂ u) (i₊ v) + z)
    (hx.symm.trans hs)).trans
      (inner_add_left (j₂ u) (positiveNativeH2DiracSquare s ρ a b ha hb u) (i₊ v)).symm

/-- Applying the original L2 resolvent to the shifted original square returns its input. -/
theorem positiveDiracEnergyResolvent_shifted_H2 (u : Z₊) :
    positiveDiracEnergyResolvent s ρ a b ha hb
      (j₂ u + positiveNativeH2DiracSquare s ρ a b ha hb u) = j₂ u :=
  (positiveDiracEnergyResolvent_apply s ρ a b ha hb _).trans
    (congrArg i₊ (positiveDiracEnergySolution_shifted_H2 s ρ a b ha hb u))

/-- The already constructed bounded H2 lift is also the left inverse on the full H2 domain. -/
theorem positiveDiracEnergyResolventH2_shifted_H2 (u : Z₊) :
    positiveDiracEnergyResolventH2 s ρ a b ha hb
      (j₂ u + positiveNativeH2DiracSquare s ρ a b ha hb u) = u := by
  apply positiveDonorH2Inclusion_injective s ρ a b ha hb
  exact (DFunLike.congr_fun (positiveDiracEnergyResolventH2_inclusion s ρ a b ha hb)
    (j₂ u + positiveNativeH2DiracSquare s ρ a b ha hb u)).trans
      (positiveDiracEnergyResolvent_shifted_H2 s ρ a b ha hb u)

end Smoothability.SpinSpinCCompatibility
