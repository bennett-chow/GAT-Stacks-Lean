import Continuation.DiracEnergy.Coercivity
import Continuation.DiracEnergy.Analysis.EnergyEigenbasis

/-! Original energy solution and compact resolvent for the actual named chiral H1 Dirac maps. -/

noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
local instance energyResolventCompatibility_positive_norm :
    NormedAddCommGroup Spin4.positiveSpinors :=
  inferInstance
local instance energyResolventCompatibility_positive_inner :
    InnerProductSpace ℂ Spin4.positiveSpinors :=
  inferInstance
local instance energyResolventCompatibility_positive_real
    : NormedSpace ℝ Spin4.positiveSpinors :=
  inferInstance
local instance energyResolventCompatibility_negative_norm :
    NormedAddCommGroup Spin4.negativeSpinors :=
  inferInstance
local instance energyResolventCompatibility_negative_inner :
    InnerProductSpace ℂ Spin4.negativeSpinors :=
  inferInstance
local instance energyResolventCompatibility_negative_real
    : NormedSpace ℝ Spin4.negativeSpinors :=
  inferInstance
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance energyResolventBorel : MeasurableSpace M := borel M
private local instance energyResolventBorelSpace : BorelSpace M := ⟨rfl⟩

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

local instance positiveEnergyH1Inner : InnerProductSpace ℂ V₊ :=
  inferInstance

local instance positiveEnergyL2Inner : InnerProductSpace ℂ H₊ :=
  inferInstance

local instance positiveEnergyTargetInner : InnerProductSpace ℂ
    (Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric) :=
  inferInstance

local instance positiveEnergyH1Complete : CompleteSpace V₊ :=
  h1Complete (F := Spin4.positiveSpinors)
    («V» := (spinCCocycle s.smoothFrameLiftCover).positiveCore.Fiber)
    I s.metric ρ a b ha hb

attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete

/-- The original energy solution into the actual positive H1 graph completion. -/
abbrev positiveDiracEnergySolution : H₊ →L[ℂ] V₊ :=
  ContinuousLinearMap.energySolution (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)

/-- The original energy resolvent on the same positive L2 Hilbert space. -/
def positiveDiracEnergyResolvent : H₊ →L[ℂ] H₊ :=
  ContinuousLinearMap.energyResolvent (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)

/-- This is literally the original energy solution constructor on the named operator. -/
theorem positiveDiracEnergySolution_eq :
    positiveDiracEnergySolution s ρ a b ha hb =
      ContinuousLinearMap.energySolution (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) := rfl

/-- This is literally the original energy resolvent constructor on the named operator. -/
theorem positiveDiracEnergyResolvent_eq :
    positiveDiracEnergyResolvent s ρ a b ha hb =
      ContinuousLinearMap.energyResolvent (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) := rfl

/-- The constructed solution solves the original variational equation on the whole H1 domain. -/
theorem positiveDiracEnergySolution_spec (f : H₊) (v : V₊) :
    inner ℂ (i₊ (positiveDiracEnergySolution s ρ a b ha hb f)) (i₊ v) +
      inner ℂ (D₊ (positiveDiracEnergySolution s ρ a b ha hb f)) (D₊ v) =
        inner ℂ f (i₊ v) := by
  have h := ContinuousLinearMap.energySolution_spec (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) f v
  exact (congrArg (fun T : H₊ →L[ℂ] V₊ =>
    inner ℂ (i₊ (T f)) (i₊ v) + inner ℂ (D₊ (T f)) (D₊ v) = inner ℂ f (i₊ v))
    (positiveDiracEnergySolution_eq s ρ a b ha hb)).mpr h

/-- The actual variational solution is unique in the original H1 space. -/
theorem positiveDiracEnergySolution_unique (f : H₊) (u : V₊)
    (hu : ∀ v : V₊, inner ℂ (i₊ u) (i₊ v) + inner ℂ (D₊ u) (D₊ v) =
      inner ℂ f (i₊ v)) :
    positiveDiracEnergySolution s ρ a b ha hb f = u := by
  have h := ContinuousLinearMap.energySolution_unique (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) f u hu
  exact (congrArg (fun T : H₊ →L[ℂ] V₊ => T f = u)
    (positiveDiracEnergySolution_eq s ρ a b ha hb)).mpr h

/-- The actual original inclusion factors the constructed resolvent. -/
theorem positiveDiracEnergyResolvent_apply (f : H₊) :
    positiveDiracEnergyResolvent s ρ a b ha hb f =
      i₊ (positiveDiracEnergySolution s ρ a b ha hb f) := rfl

/-- Accepted geometric Rellich compactness gives compactness of this actual resolvent. -/
theorem positiveDiracEnergyResolvent_isCompactOperator :
    IsCompactOperator (positiveDiracEnergyResolvent s ρ a b ha hb) := by
  have h := ContinuousLinearMap.energyResolvent_isCompactOperator (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_positiveDonorH1Inclusion s ρ a b ha hb)
  exact (congrArg (fun T : H₊ →L[ℂ] H₊ => IsCompactOperator T)
    (positiveDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- The original variational equation supplies positivity and symmetry. -/
theorem positiveDiracEnergyResolvent_isPositive :
    (positiveDiracEnergyResolvent s ρ a b ha hb).IsPositive := by
  have h := ContinuousLinearMap.energyResolvent_isPositive (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
  exact (congrArg (fun T : H₊ →L[ℂ] H₊ => T.IsPositive)
    (positiveDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- Density of the actual smooth core supplies injectivity of this resolvent. -/
theorem positiveDiracEnergyResolvent_injective :
    Function.Injective (positiveDiracEnergyResolvent s ρ a b ha hb) := by
  have h := ContinuousLinearMap.energyResolvent_injective (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb)
  exact (congrArg (fun T : H₊ →L[ℂ] H₊ => Function.Injective T)
    (positiveDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- The same resolvent has dense range in the original L2 space. -/
theorem positiveDiracEnergyResolvent_denseRange :
    DenseRange (positiveDiracEnergyResolvent s ρ a b ha hb) := by
  have h := ContinuousLinearMap.energyResolvent_denseRange (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb)
  exact (congrArg (fun T : H₊ →L[ℂ] H₊ => DenseRange T)
    (positiveDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- The unit-shift resolvent is a contraction in the unchanged L2 norm. -/
theorem positiveDiracEnergyResolvent_norm_le (f : H₊) :
    ‖positiveDiracEnergyResolvent s ρ a b ha hb f‖ ≤ ‖f‖ := by
  have h := ContinuousLinearMap.energyResolvent_norm_le (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb) f
  exact (congrArg (fun T : H₊ →L[ℂ] H₊ => ‖T f‖ ≤ ‖f‖)
    (positiveDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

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

local instance negativeEnergyH1Inner : InnerProductSpace ℂ V₋ :=
  inferInstance

local instance negativeEnergyL2Inner : InnerProductSpace ℂ H₋ :=
  inferInstance

local instance negativeEnergyTargetInner : InnerProductSpace ℂ
    (Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric) :=
  inferInstance

local instance negativeEnergyH1Complete : CompleteSpace V₋ :=
  h1Complete (F := Spin4.negativeSpinors)
    («V» := (spinCCocycle s.smoothFrameLiftCover).negativeCore.Fiber)
    I s.metric ρ a b ha hb

attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete

/-- The original energy solution into the actual negative H1 graph completion. -/
abbrev negativeDiracEnergySolution : H₋ →L[ℂ] V₋ :=
  ContinuousLinearMap.energySolution (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)

/-- The original energy resolvent on the same negative L2 Hilbert space. -/
def negativeDiracEnergyResolvent : H₋ →L[ℂ] H₋ :=
  ContinuousLinearMap.energyResolvent (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)

/-- This is literally the original energy solution constructor on the named operator. -/
theorem negativeDiracEnergySolution_eq :
    negativeDiracEnergySolution s ρ a b ha hb =
      ContinuousLinearMap.energySolution (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb) := rfl

/-- This is literally the original energy resolvent constructor on the named operator. -/
theorem negativeDiracEnergyResolvent_eq :
    negativeDiracEnergyResolvent s ρ a b ha hb =
      ContinuousLinearMap.energyResolvent (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb) := rfl

/-- The constructed solution solves the original variational equation on the whole H1 domain. -/
theorem negativeDiracEnergySolution_spec (f : H₋) (v : V₋) :
    inner ℂ (i₋ (negativeDiracEnergySolution s ρ a b ha hb f)) (i₋ v) +
      inner ℂ (D₋ (negativeDiracEnergySolution s ρ a b ha hb f)) (D₋ v) =
        inner ℂ f (i₋ v) := by
  have h := ContinuousLinearMap.energySolution_spec (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb) f v
  exact (congrArg (fun T : H₋ →L[ℂ] V₋ =>
    inner ℂ (i₋ (T f)) (i₋ v) + inner ℂ (D₋ (T f)) (D₋ v) = inner ℂ f (i₋ v))
    (negativeDiracEnergySolution_eq s ρ a b ha hb)).mpr h

/-- The actual variational solution is unique in the original H1 space. -/
theorem negativeDiracEnergySolution_unique (f : H₋) (u : V₋)
    (hu : ∀ v : V₋, inner ℂ (i₋ u) (i₋ v) + inner ℂ (D₋ u) (D₋ v) =
      inner ℂ f (i₋ v)) :
    negativeDiracEnergySolution s ρ a b ha hb f = u := by
  have h := ContinuousLinearMap.energySolution_unique (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb) f u hu
  exact (congrArg (fun T : H₋ →L[ℂ] V₋ => T f = u)
    (negativeDiracEnergySolution_eq s ρ a b ha hb)).mpr h

/-- The actual original inclusion factors the constructed resolvent. -/
theorem negativeDiracEnergyResolvent_apply (f : H₋) :
    negativeDiracEnergyResolvent s ρ a b ha hb f =
      i₋ (negativeDiracEnergySolution s ρ a b ha hb f) := rfl

/-- Accepted geometric Rellich compactness gives compactness of this actual resolvent. -/
theorem negativeDiracEnergyResolvent_isCompactOperator :
    IsCompactOperator (negativeDiracEnergyResolvent s ρ a b ha hb) := by
  have h := ContinuousLinearMap.energyResolvent_isCompactOperator (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_negativeDonorH1Inclusion s ρ a b ha hb)
  exact (congrArg (fun T : H₋ →L[ℂ] H₋ => IsCompactOperator T)
    (negativeDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- The original variational equation supplies positivity and symmetry. -/
theorem negativeDiracEnergyResolvent_isPositive :
    (negativeDiracEnergyResolvent s ρ a b ha hb).IsPositive := by
  have h := ContinuousLinearMap.energyResolvent_isPositive (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
  exact (congrArg (fun T : H₋ →L[ℂ] H₋ => T.IsPositive)
    (negativeDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- Density of the actual smooth core supplies injectivity of this resolvent. -/
theorem negativeDiracEnergyResolvent_injective :
    Function.Injective (negativeDiracEnergyResolvent s ρ a b ha hb) := by
  have h := ContinuousLinearMap.energyResolvent_injective (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb)
  exact (congrArg (fun T : H₋ →L[ℂ] H₋ => Function.Injective T)
    (negativeDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- The same resolvent has dense range in the original L2 space. -/
theorem negativeDiracEnergyResolvent_denseRange :
    DenseRange (negativeDiracEnergyResolvent s ρ a b ha hb) := by
  have h := ContinuousLinearMap.energyResolvent_denseRange (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb)
  exact (congrArg (fun T : H₋ →L[ℂ] H₋ => DenseRange T)
    (negativeDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

/-- The unit-shift resolvent is a contraction in the unchanged L2 norm. -/
theorem negativeDiracEnergyResolvent_norm_le (f : H₋) :
    ‖negativeDiracEnergyResolvent s ρ a b ha hb f‖ ≤ ‖f‖ := by
  have h := ContinuousLinearMap.energyResolvent_norm_le (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb) f
  exact (congrArg (fun T : H₋ →L[ℂ] H₋ => ‖T f‖ ≤ ‖f‖)
    (negativeDiracEnergyResolvent_eq s ρ a b ha hb)).mpr h

end Negative

end Smoothability.SpinSpinCCompatibility
