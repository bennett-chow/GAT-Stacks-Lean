import IndexTheory.Index.ConditionalSWBoundGoal
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from the named inputs at one canonical orientation

`ConditionalSWBoundGoal.AllNamedSWInputs` asks for the named inputs at *every* orientation
calibrated to the fundamental class. This file needs them only at the single canonical
orientation `canonicalOrientation u hu hneg`. That orientation is the one chosen by
`SuppliedNegativeHodge4.exists_negative_analytic_orientation`; it is calibrated to `u`, and for every
metric the self-dual harmonic forms vanish. The I02 adapter is applied directly at it.

`AllNamedSWInputsCanonical` is implied by `AllNamedSWInputs`
(`allNamedSWInputsCanonical_of_all`), so `donaldsonGoal_of_canonical_named_inputs` strengthens
`donaldsonGoal_of_named_inputs`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.ConditionalSWBoundGoalCanonical
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

local notation "I₄" => 𝓘(ℝ, Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance
private local instance : T2Space (TangentBundle I₄ M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The canonical orientation for the supplied class: calibrated to `u`, with vanishing self-dual
harmonic forms for every metric. -/
def canonicalOrientation (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)) : ManifoldOrientation I₄ M 4 :=
  (SuppliedNegativeHodge4.exists_negative_analytic_orientation u hu hneg).choose

/-- The specification of `canonicalOrientation`: calibration to `u`, the de Rham fundamental
class, a negative definite de Rham pairing, and vanishing self-dual harmonic forms, for every
metric. The statement is inferred from `SuppliedNegativeHodge4.exists_negative_analytic_orientation`. -/
abbrev canonicalOrientation_spec (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)) :=
  (SuppliedNegativeHodge4.exists_negative_analytic_orientation u hu hneg).choose_spec

/-- **The SW index bound from the named inputs at the canonical orientation.** -/
theorem swIndexBound_of_canonical_named_inputs
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (h : ConditionalSWBoundGoal.NamedSWInputs u (canonicalOrientation u hu hneg)) :
    Donaldson.SWIndexBound (Donaldson.intersectionForm u) := by
  have hcal := (SuppliedNegativeHodge4.exists_negative_analytic_orientation u hu hneg).choose_spec.1
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, himage, hinputs⟩ := h c hc
  have hA := DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
    (BundleDiracComposition4.geometricForms g q hm hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hm hq)
  have h8 := (OriginalDeterminantNegativeIndex4.original_determinant_negative_index g q hm hq
    (BundleDiracComposition4.geometricForms g q hm hq) hA (fun _ _ _ => rfl) ρ a b ha hb
    (canonicalOrientation u hu hneg) hvol u hu hneg hcal himage).2
  rw [hchern] at h8
  exact ⟨_, h8, LiteralSWInputs4.literal_index_nonpos_of_inputs C g q hm hq ρ a b ha hb Qc σ a₀ b₀
    ha₀ hb₀ hinputs⟩

/-- The named inputs at the canonical orientation, on every relevant manifold. -/
def AllNamedSWInputsCanonical : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    ConditionalSWBoundGoal.NamedSWInputs u (canonicalOrientation u hu hneg)

/-- The inputs at every calibrated orientation give those at the canonical one. -/
theorem allNamedSWInputsCanonical_of_all (h : ConditionalSWBoundGoal.AllNamedSWInputs) :
    AllNamedSWInputsCanonical := fun X _ _ _ _ _ _ u hu hneg =>
  h X u hu hneg _ (SuppliedNegativeHodge4.exists_negative_analytic_orientation u hu hneg).choose_spec.1

/-- **`SWBoundGoal` from the named inputs at the canonical orientation.** -/
theorem swBoundGoal_of_canonical_named_inputs (h : AllNamedSWInputsCanonical) :
    Donaldson.SWBoundGoal := by
  intro X _ _ _ _ _ _ u hu hneg
  exact swIndexBound_of_canonical_named_inputs u hu hneg (h X u hu hneg)

/-- **The original `DonaldsonGoal` from the named inputs at the canonical orientation.** -/
theorem donaldsonGoal_of_canonical_named_inputs (h : AllNamedSWInputsCanonical) :
    Donaldson.DonaldsonGoal :=
  Donaldson.donaldsonGoal_of_SW_and_Elkies (swBoundGoal_of_canonical_named_inputs h)
    (Donaldson.elkies_of_latticePoisson Donaldson.latticePoissonStatement)

end IndexTheory.Index.ConditionalSWBoundGoalCanonical
#lint- only unusedArguments simpNF checkType synTaut
