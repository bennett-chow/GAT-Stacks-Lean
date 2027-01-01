import Continuation.DiracHeat.Rates
import Continuation.DiracHeat.Analysis.EnergyHeat

/-! The original energy heat semigroups on the actual named chiral Dirac spaces. -/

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
private local instance energyHeatBorel : MeasurableSpace M := borel M
private local instance energyHeatBorelSpace : BorelSpace M := ⟨rfl⟩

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

attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete

/-- Heat evolution from the original actual eigenbasis and its proved nonnegative rates. -/
def positiveDiracHeat (t : ℝ≥0) : H₊ →L[ℂ] H₊ :=
  (positiveDiracEnergyEigenbasis s ρ a b ha hb).spectralHeat (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- This is literally the fixed donor energyHeat on the unchanged inclusion and Dirac map. -/
theorem positiveDiracHeat_eq (t : ℝ≥0) :
    positiveDiracHeat s ρ a b ha hb t = ContinuousLinearMap.energyHeat (𝕜 := ℂ) (V := V₊) (H := H₊)
    (F := Spin4.NegativeL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₊ D₊ (positiveH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_positiveDonorH1Inclusion s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb) t := by
  unfold positiveDiracHeat
  rw [positiveDiracEnergyEigenbasis_eq]
  rfl

/-- Actual original coefficients evolve by the original exponential rates. -/
theorem positiveDiracHeat_repr (t : ℝ≥0) (f : H₊)
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr (positiveDiracHeat s ρ a b ha hb t f) j =
      (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr f j :=
  HilbertBasis.spectralHeat_repr (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t f j

/-- Every original basis vector evolves by its actual exponential multiplier. -/
theorem positiveDiracHeat_apply_basis (t : ℝ≥0)
    (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracHeat s ρ a b ha hb t ((positiveDiracEnergyEigenbasis s ρ a b ha hb) j) =
      (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) •
        (positiveDiracEnergyEigenbasis s ρ a b ha hb) j :=
  HilbertBasis.spectralHeat_apply_basis (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t j

/-- The initial operator is the identity of the unchanged L2 space. -/
theorem positiveDiracHeat_zero : positiveDiracHeat s ρ a b ha hb 0 = ContinuousLinearMap.id ℂ H₊ :=
  HilbertBasis.spectralHeat_zero (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb)

/-- The same original operators satisfy the heat semigroup law. -/
theorem positiveDiracHeat_add (t u : ℝ≥0) :
    positiveDiracHeat s ρ a b ha hb (t + u) =
      (positiveDiracHeat s ρ a b ha hb t).comp (positiveDiracHeat s ρ a b ha hb u) :=
  HilbertBasis.spectralHeat_add (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t u

/-- Each original heat operator is a contraction in the original L2 norm. -/
theorem positiveDiracHeat_norm_le (t : ℝ≥0) : ‖positiveDiracHeat s ρ a b ha hb t‖ ≤ 1 :=
  HilbertBasis.spectralHeat_norm_le (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- Strong continuity includes the initial time on every original L2 vector. -/
theorem positiveDiracHeat_continuous (f : H₊) :
    Continuous (fun t : ℝ≥0 => positiveDiracHeat s ρ a b ha hb t f) :=
  HilbertBasis.spectralHeat_continuous (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) f

/-- Positivity is derived for this same complex-linear original heat operator. -/
theorem positiveDiracHeat_isPositive (t : ℝ≥0) : (positiveDiracHeat s ρ a b ha hb t).IsPositive :=
  HilbertBasis.spectralHeat_isPositive (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- No original L2 vector is lost by the constructed heat evolution. -/
theorem positiveDiracHeat_injective (t : ℝ≥0) :
    Function.Injective (positiveDiracHeat s ρ a b ha hb t) :=
  HilbertBasis.spectralHeat_injective (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- The actual spectral series converges in the original L2 norm. -/
theorem positiveDiracHeat_hasSum (t : ℝ≥0) (f : H₊) :
    HasSum (fun j => ((Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr f j) •
      (positiveDiracEnergyEigenbasis s ρ a b ha hb) j)
        (positiveDiracHeat s ρ a b ha hb t f) :=
  HilbertBasis.spectralHeat_hasSum (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) t f

/-- Heat commutes with the same original energy resolvent used in its construction. -/
theorem positiveDiracHeat_commute_resolvent (t : ℝ≥0) :
    Commute (positiveDiracEnergyResolvent s ρ a b ha hb) (positiveDiracHeat s ρ a b ha hb t) := by
  change (positiveDiracEnergyResolvent s ρ a b ha hb).comp
    (positiveDiracHeat s ρ a b ha hb t) =
      (positiveDiracHeat s ρ a b ha hb t).comp (positiveDiracEnergyResolvent s ρ a b ha hb)
  apply (positiveDiracEnergyEigenbasis s ρ a b ha hb).continuousLinearMap_ext
  intro j
  simp only [ContinuousLinearMap.comp_apply, positiveDiracHeat_apply_basis,
    positiveDiracEnergyEigenbasis_apply, map_smul, smul_smul]
  rw [mul_comm]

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

attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete

/-- Heat evolution from the original actual eigenbasis and its proved nonnegative rates. -/
def negativeDiracHeat (t : ℝ≥0) : H₋ →L[ℂ] H₋ :=
  (negativeDiracEnergyEigenbasis s ρ a b ha hb).spectralHeat (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- This is literally the fixed donor energyHeat on the unchanged inclusion and Dirac map. -/
theorem negativeDiracHeat_eq (t : ℝ≥0) :
    negativeDiracHeat s ρ a b ha hb t = ContinuousLinearMap.energyHeat (𝕜 := ℂ) (V := V₋) (H := H₋)
    (F := Spin4.PositiveL2Space (spinCCocycle s.smoothFrameLiftCover) s.metric)
    i₋ D₋ (negativeH1Dirac_energy_coercive s ρ a b ha hb)
    (isCompact_negativeDonorH1Inclusion s ρ a b ha hb)
    (denseRange_inclusion I s.metric ρ a b ha hb) t := by
  unfold negativeDiracHeat
  rw [negativeDiracEnergyEigenbasis_eq]
  rfl

/-- Actual original coefficients evolve by the original exponential rates. -/
theorem negativeDiracHeat_repr (t : ℝ≥0) (f : H₋)
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr (negativeDiracHeat s ρ a b ha hb t f) j =
      (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
        (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr f j :=
  HilbertBasis.spectralHeat_repr (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t f j

/-- Every original basis vector evolves by its actual exponential multiplier. -/
theorem negativeDiracHeat_apply_basis (t : ℝ≥0)
    (j : negativeDiracEnergyMode s ρ a b ha hb) :
    negativeDiracHeat s ρ a b ha hb t ((negativeDiracEnergyEigenbasis s ρ a b ha hb) j) =
      (Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) •
        (negativeDiracEnergyEigenbasis s ρ a b ha hb) j :=
  HilbertBasis.spectralHeat_apply_basis (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t j

/-- The initial operator is the identity of the unchanged L2 space. -/
theorem negativeDiracHeat_zero : negativeDiracHeat s ρ a b ha hb 0 = ContinuousLinearMap.id ℂ H₋ :=
  HilbertBasis.spectralHeat_zero (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb)

/-- The same original operators satisfy the heat semigroup law. -/
theorem negativeDiracHeat_add (t u : ℝ≥0) :
    negativeDiracHeat s ρ a b ha hb (t + u) =
      (negativeDiracHeat s ρ a b ha hb t).comp (negativeDiracHeat s ρ a b ha hb u) :=
  HilbertBasis.spectralHeat_add (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t u

/-- Each original heat operator is a contraction in the original L2 norm. -/
theorem negativeDiracHeat_norm_le (t : ℝ≥0) : ‖negativeDiracHeat s ρ a b ha hb t‖ ≤ 1 :=
  HilbertBasis.spectralHeat_norm_le (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- Strong continuity includes the initial time on every original L2 vector. -/
theorem negativeDiracHeat_continuous (f : H₋) :
    Continuous (fun t : ℝ≥0 => negativeDiracHeat s ρ a b ha hb t f) :=
  HilbertBasis.spectralHeat_continuous (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) f

/-- Positivity is derived for this same complex-linear original heat operator. -/
theorem negativeDiracHeat_isPositive (t : ℝ≥0) : (negativeDiracHeat s ρ a b ha hb t).IsPositive :=
  HilbertBasis.spectralHeat_isPositive (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- No original L2 vector is lost by the constructed heat evolution. -/
theorem negativeDiracHeat_injective (t : ℝ≥0) :
    Function.Injective (negativeDiracHeat s ρ a b ha hb t) :=
  HilbertBasis.spectralHeat_injective (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t

/-- The actual spectral series converges in the original L2 norm. -/
theorem negativeDiracHeat_hasSum (t : ℝ≥0) (f : H₋) :
    HasSum (fun j => ((Real.exp (-negativeDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
      (negativeDiracEnergyEigenbasis s ρ a b ha hb).repr f j) •
      (negativeDiracEnergyEigenbasis s ρ a b ha hb) j)
        (negativeDiracHeat s ρ a b ha hb t f) :=
  HilbertBasis.spectralHeat_hasSum (negativeDiracEnergyEigenbasis s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) t f

/-- Heat commutes with the same original energy resolvent used in its construction. -/
theorem negativeDiracHeat_commute_resolvent (t : ℝ≥0) :
    Commute (negativeDiracEnergyResolvent s ρ a b ha hb) (negativeDiracHeat s ρ a b ha hb t) := by
  change (negativeDiracEnergyResolvent s ρ a b ha hb).comp
    (negativeDiracHeat s ρ a b ha hb t) =
      (negativeDiracHeat s ρ a b ha hb t).comp (negativeDiracEnergyResolvent s ρ a b ha hb)
  apply (negativeDiracEnergyEigenbasis s ρ a b ha hb).continuousLinearMap_ext
  intro j
  simp only [ContinuousLinearMap.comp_apply, negativeDiracHeat_apply_basis,
    negativeDiracEnergyEigenbasis_apply, map_smul, smul_smul]
  rw [mul_comm]

end Negative

end Smoothability.SpinSpinCCompatibility
