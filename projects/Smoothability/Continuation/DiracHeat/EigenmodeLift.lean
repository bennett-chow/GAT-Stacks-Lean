import Continuation.DiracHeat.Rates
import Continuation.DiracHeat.Analysis.WeakTranspose
import Continuation.DiracHeat.Analysis.EigenvectorLift
import Continuation.DiracWeakDomain.Named

/-! Actual H1 lifts and original chiral Dirac pairs of the energy eigenbasis. -/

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
private local instance energyLiftBorel : MeasurableSpace M := borel M
private local instance energyLiftBorelSpace : BorelSpace M := ⟨rfl⟩

open HermitianSectionH1
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

section Positive
local notation "V₊" => H1 (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₊" => Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₊" => HermitianSectionH1.inclusion (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

local notation "V₋" => H1 (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₋" => Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₋" => HermitianSectionH1.inclusion (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete

/-- The original weak-eigenspace inverse on the actual original L2 basis vector. -/
def positiveDiracEnergyEigenvectorLift (j : positiveDiracEnergyMode s ρ a b ha hb) :
    ContinuousLinearMap.weakEnergyEigenspace i₊ D₊ (positiveDiracEnergyRate s ρ a b ha hb j) :=
  ContinuousLinearMap.weakEnergyLift (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb j)
    (ne_of_gt (add_pos_of_nonneg_of_pos
      (positiveDiracEnergyRate_nonneg s ρ a b ha hb j) zero_lt_one))
    (positiveDiracEnergyEigenbasis s ρ a b ha hb j) (by
      change positiveDiracEnergyResolvent s ρ a b ha hb
        (positiveDiracEnergyEigenbasis s ρ a b ha hb j) = _
      exact (positiveDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
        (congrArg (fun c : ℂ => c • positiveDiracEnergyEigenbasis s ρ a b ha hb j)
          (positiveDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm))

/-- The actual H1 lift includes to the same original L2 basis vector. -/
theorem positiveDiracEnergyEigenvectorLift_inclusion
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    i₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j) =
      positiveDiracEnergyEigenbasis s ρ a b ha hb j := by
  unfold positiveDiracEnergyEigenvectorLift
  exact ContinuousLinearMap.weakEnergyLift_inclusion _ _ _ _ _ _ _

/-- This is the differential weak equation on the original H1 domain. -/
theorem positiveDiracEnergyEigenvectorLift_weak
    (j : positiveDiracEnergyMode s ρ a b ha hb) (v : V₊) :
    inner ℂ (D₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j)) (D₊ v) =
      (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) *
        inner ℂ (i₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j)) (i₊ v) :=
  (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j).property v

/-- The first derivative belongs to the original opposite H1 domain, and the
second original Dirac action is the actual rate times the original basis vector. -/
theorem positiveDiracEnergyEigenvectorLift_dirac_pair
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    ∃ v : V₋, i₋ v = D₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j) ∧
      D₋ v = (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) •
        positiveDiracEnergyEigenbasis s ρ a b ha hb j := by
  apply (upstream_negativeH1Dirac_weak_domain_iff s ρ a b ha hb
    (D₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j))
    ((positiveDiracEnergyRate s ρ a b ha hb j : ℂ) •
        positiveDiracEnergyEigenbasis s ρ a b ha hb j)).mp
  intro v
  have h := ContinuousLinearMap.weakEnergyEigenspace_transpose
    i₊ D₊ (positiveDiracEnergyRate s ρ a b ha hb j)
    (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j) v
  exact h.trans (congrArg (fun x : H₊ =>
    inner ℂ (i₊ v) ((positiveDiracEnergyRate s ρ a b ha hb j : ℂ) • x))
    (positiveDiracEnergyEigenvectorLift_inclusion s ρ a b ha hb j))

end Positive

section Negative
local notation "V₋" => H1 (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₋" => Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₋" => HermitianSectionH1.inclusion (F := Spin4.negativeSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₋" => Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

local notation "V₊" => H1 (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "H₊" => Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric
local notation "i₊" => HermitianSectionH1.inclusion (F := Spin4.positiveSpinors)
  («V» := VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore
    (spinCCocycle s.smoothFrameLiftCover))) I s.metric ρ a b ha hb
local notation "D₊" => Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
  (spinCConnectionForms s.smoothFrameLiftCover) s.metric (metricCoframe s.smoothFrameLiftCover)
  (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
  (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb

attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete

/-- The original weak-eigenspace inverse on the actual original L2 basis vector. -/
def negativeDiracEnergyEigenvectorLift (j : negativeDiracEnergyMode s ρ a b ha hb) :
    ContinuousLinearMap.weakEnergyEigenspace i₋ D₋ (negativeDiracEnergyRate s ρ a b ha hb j) :=
  ContinuousLinearMap.weakEnergyLift (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb j)
    (ne_of_gt (add_pos_of_nonneg_of_pos
      (negativeDiracEnergyRate_nonneg s ρ a b ha hb j) zero_lt_one))
    (negativeDiracEnergyEigenbasis s ρ a b ha hb j) (by
      change negativeDiracEnergyResolvent s ρ a b ha hb
        (negativeDiracEnergyEigenbasis s ρ a b ha hb j) = _
      exact (negativeDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
        (congrArg (fun c : ℂ => c • negativeDiracEnergyEigenbasis s ρ a b ha hb j)
          (negativeDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm))

/-- The actual H1 lift includes to the same original L2 basis vector. -/
theorem negativeDiracEnergyEigenvectorLift_inclusion
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    i₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j) =
      negativeDiracEnergyEigenbasis s ρ a b ha hb j := by
  unfold negativeDiracEnergyEigenvectorLift
  exact ContinuousLinearMap.weakEnergyLift_inclusion _ _ _ _ _ _ _

/-- This is the differential weak equation on the original H1 domain. -/
theorem negativeDiracEnergyEigenvectorLift_weak
    (j : negativeDiracEnergyMode s ρ a b ha hb) (v : V₋) :
    inner ℂ (D₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j)) (D₋ v) =
      (negativeDiracEnergyRate s ρ a b ha hb j : ℂ) *
        inner ℂ (i₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j)) (i₋ v) :=
  (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j).property v

/-- The first derivative belongs to the original opposite H1 domain, and the
second original Dirac action is the actual rate times the original basis vector. -/
theorem negativeDiracEnergyEigenvectorLift_dirac_pair
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    ∃ v : V₊, i₊ v = D₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j) ∧
      D₊ v = (negativeDiracEnergyRate s ρ a b ha hb j : ℂ) •
        negativeDiracEnergyEigenbasis s ρ a b ha hb j := by
  apply (upstream_positiveH1Dirac_weak_domain_iff s ρ a b ha hb
    (D₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j))
    ((negativeDiracEnergyRate s ρ a b ha hb j : ℂ) •
        negativeDiracEnergyEigenbasis s ρ a b ha hb j)).mp
  intro v
  have h := ContinuousLinearMap.weakEnergyEigenspace_transpose
    i₋ D₋ (negativeDiracEnergyRate s ρ a b ha hb j)
    (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j) v
  exact h.trans (congrArg (fun x : H₋ =>
    inner ℂ (i₋ v) ((negativeDiracEnergyRate s ρ a b ha hb j : ℂ) • x))
    (negativeDiracEnergyEigenvectorLift_inclusion s ρ a b ha hb j))

end Negative

end Smoothability.SpinSpinCCompatibility
