import Continuation.DiracHeat.All

/-! Standalone receiving consumer of the actual heat and H1 eigenmode APIs. -/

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
private local instance heatConsumerBorel : MeasurableSpace M := borel M
private local instance heatConsumerBorelSpace : BorelSpace M := ⟨rfl⟩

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

/-- The actual H1 lift includes to the same original L2 basis vector. -/
example
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    i₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j) =
      positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  positiveDiracEnergyEigenvectorLift_inclusion s ρ a b ha hb j

/-- This is the differential weak equation on the original H1 domain. -/
example
    (j : positiveDiracEnergyMode s ρ a b ha hb) (v : V₊) :
    inner ℂ (D₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j)) (D₊ v) =
      (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) *
        inner ℂ (i₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j)) (i₊ v) :=
  positiveDiracEnergyEigenvectorLift_weak s ρ a b ha hb j v

/-- The first derivative belongs to the original opposite H1 domain, and the
second original Dirac action is the actual rate times the original basis vector. -/
example
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    ∃ v : V₋, i₋ v = D₊ (positiveDiracEnergyEigenvectorLift s ρ a b ha hb j) ∧
      D₋ v = (positiveDiracEnergyRate s ρ a b ha hb j : ℂ) •
        positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  positiveDiracEnergyEigenvectorLift_dirac_pair s ρ a b ha hb j


example (t : ℝ≥0) :
    positiveDiracHeat s ρ a b ha hb t =
      ContinuousLinearMap.energyHeat (𝕜 := ℂ) (V := V₊) (H := H₊)
        (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
        i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
        (isCompact_positiveDonorH1Inclusion s ρ a b ha hb)
        (denseRange_inclusion I s.metric ρ a b ha hb) t :=
  positiveDiracHeat_eq s ρ a b ha hb t

example (f : H₊) : Continuous (fun t : ℝ≥0 => positiveDiracHeat s ρ a b ha hb t f) :=
  positiveDiracHeat_continuous s ρ a b ha hb f

example (t u : ℝ≥0) :
    positiveDiracHeat s ρ a b ha hb (t + u) =
      (positiveDiracHeat s ρ a b ha hb t).comp (positiveDiracHeat s ρ a b ha hb u) :=
  positiveDiracHeat_add s ρ a b ha hb t u

example : positiveDiracHeat s ρ a b ha hb 0 = ContinuousLinearMap.id ℂ H₊ :=
  positiveDiracHeat_zero s ρ a b ha hb

example (t : ℝ≥0) (f : H₊) (j : positiveDiracEnergyMode s ρ a b ha hb) :
    (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr (positiveDiracHeat s ρ a b ha hb t f) j =
      (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr f j :=
  positiveDiracHeat_repr s ρ a b ha hb t f j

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

/-- The actual H1 lift includes to the same original L2 basis vector. -/
example
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    i₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j) =
      negativeDiracEnergyEigenbasis s ρ a b ha hb j :=
  negativeDiracEnergyEigenvectorLift_inclusion s ρ a b ha hb j

/-- This is the differential weak equation on the original H1 domain. -/
example
    (j : negativeDiracEnergyMode s ρ a b ha hb) (v : V₋) :
    inner ℂ (D₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j)) (D₋ v) =
      (negativeDiracEnergyRate s ρ a b ha hb j : ℂ) *
        inner ℂ (i₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j)) (i₋ v) :=
  negativeDiracEnergyEigenvectorLift_weak s ρ a b ha hb j v

/-- The first derivative belongs to the original opposite H1 domain, and the
second original Dirac action is the actual rate times the original basis vector. -/
example
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    ∃ v : V₊, i₊ v = D₋ (negativeDiracEnergyEigenvectorLift s ρ a b ha hb j) ∧
      D₊ v = (negativeDiracEnergyRate s ρ a b ha hb j : ℂ) •
        negativeDiracEnergyEigenbasis s ρ a b ha hb j :=
  negativeDiracEnergyEigenvectorLift_dirac_pair s ρ a b ha hb j


example (t : ℝ≥0) :
    negativeDiracHeat s ρ a b ha hb t =
      ContinuousLinearMap.energyHeat (𝕜 := ℂ) (V := V₋) (H := H₋)
        (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
        i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
        (isCompact_negativeDonorH1Inclusion s ρ a b ha hb)
        (denseRange_inclusion I s.metric ρ a b ha hb) t :=
  negativeDiracHeat_eq s ρ a b ha hb t

example (f : H₋) : Continuous (fun t : ℝ≥0 => negativeDiracHeat s ρ a b ha hb t f) :=
  negativeDiracHeat_continuous s ρ a b ha hb f

example (t u : ℝ≥0) :
    negativeDiracHeat s ρ a b ha hb (t + u) =
      (negativeDiracHeat s ρ a b ha hb t).comp (negativeDiracHeat s ρ a b ha hb u) :=
  negativeDiracHeat_add s ρ a b ha hb t u

example : negativeDiracHeat s ρ a b ha hb 0 = ContinuousLinearMap.id ℂ H₋ :=
  negativeDiracHeat_zero s ρ a b ha hb

example (t : ℝ≥0) (f : H₋) (j : negativeDiracEnergyMode s ρ a b ha hb) :
    (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr (negativeDiracHeat s ρ a b ha hb t f) j =
      (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr f j :=
  negativeDiracHeat_repr s ρ a b ha hb t f j

end Negative

end Smoothability.SpinSpinCCompatibility
