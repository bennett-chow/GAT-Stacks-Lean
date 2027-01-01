import Continuation.DiracH2Resolvent.ActualBoundedLift
import Continuation.DiracHeat.Rates

/-! The actual shifted Dirac square is inverted on every original H2 input. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
  energyResolventCompatibility_positive_norm energyResolventCompatibility_positive_inner
  energyResolventCompatibility_positive_real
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
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "H₋" => H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
local notation "H₊" => H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric
local notation "Z₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "Z₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "i₋" => inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "i₊" => inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac Cₛ
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

private local instance negativeH2NormedSpace : NormedSpace ℂ Z₋ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

private local instance positiveH2NormedSpace : NormedSpace ℂ Z₊ :=
  Submodule.normedSpace (𝕜 := ℂ)
    (HermitianSectionH2.h2Submodule (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "j₂" => HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "p₂" => HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

/-- The original completed negative Dirac square, in the original L2 codomain. -/
def negativeNativeH2DiracSquare : Z₋ →L[ℂ] L₋ :=
  (D₊).comp (negativeNativeH2Dirac s ρ a b ha hb)

/-- The shifted original H2 square has precisely its original H1 variational solution. -/
theorem negativeDiracEnergySolution_shifted_H2 (u : Z₋) :
    negativeDiracEnergySolution s ρ a b ha hb
      (j₂ u + negativeNativeH2DiracSquare s ρ a b ha hb u) = p₂ u := by
  apply negativeDiracEnergySolution_unique
  intro v
  have hg := (upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb
    (i₊ (negativeNativeH2Dirac s ρ a b ha hb u))
    (D₊ (negativeNativeH2Dirac s ρ a b ha hb u))).mpr
      ⟨negativeNativeH2Dirac s ρ a b ha hb u, rfl, rfl⟩
  have hs := congrArg (starRingEnd ℂ) (hg v)
  simp only [inner_conj_symm] at hs
  have hx := congrArg (fun z : L₊ => inner ℂ z (D₋ v))
    (negativeNativeH2Dirac_inclusion s ρ a b ha hb u)
  exact (congrArg (fun z : ℂ => inner ℂ (j₂ u) (i₋ v) + z)
    (hx.symm.trans hs)).trans
      (inner_add_left (j₂ u) (negativeNativeH2DiracSquare s ρ a b ha hb u) (i₋ v)).symm

/-- Applying the original L2 resolvent to the shifted original square returns its input. -/
theorem negativeDiracEnergyResolvent_shifted_H2 (u : Z₋) :
    negativeDiracEnergyResolvent s ρ a b ha hb
      (j₂ u + negativeNativeH2DiracSquare s ρ a b ha hb u) = j₂ u :=
  (negativeDiracEnergyResolvent_apply s ρ a b ha hb _).trans
    (congrArg i₋ (negativeDiracEnergySolution_shifted_H2 s ρ a b ha hb u))

/-- The already constructed bounded H2 lift is also the left inverse on the full H2 domain. -/
theorem negativeDiracEnergyResolventH2_shifted_H2 (u : Z₋) :
    negativeDiracEnergyResolventH2 s ρ a b ha hb
      (j₂ u + negativeNativeH2DiracSquare s ρ a b ha hb u) = u := by
  apply negativeDonorH2Inclusion_injective s ρ a b ha hb
  exact (DFunLike.congr_fun (negativeDiracEnergyResolventH2_inclusion s ρ a b ha hb)
    (j₂ u + negativeNativeH2DiracSquare s ρ a b ha hb u)).trans
      (negativeDiracEnergyResolvent_shifted_H2 s ρ a b ha hb u)

end Smoothability.SpinSpinCCompatibility
