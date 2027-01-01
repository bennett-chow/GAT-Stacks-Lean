import IndexTheory.Index.ConditionalSWBoundGoalSplit
import SpinCIndex.CanonicalDeterminant.Air.ProUnconditionalPositiveIndex
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` without the Chern–Weil input, from Air's unconditional index theorem

The index project (the project notes, commit `1e3d52bee`) proves the index formula
`8 · index = Q(c⁺, c⁺) - σ` for the genuine Dirac operator, with **no** curvature-image premise
(`SpinCIndexUnconditionalPositiveIndexConsumer.spinC_dirac_index_intersection4`). Here
`c⁺ = SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass C` is the zero-section
pullback of the Thom class of the determinant line with the standard complex sign. Air's modules
are compiled from Air's exact sources in the supplement mirror `air-mirror08`. The six
`CanonicalDeterminant.Air` files have their relocated imports pointed at the identical modules
of this environment; see the project notes.

With S00 stated for `c⁺`, the inputs R1± and S00 are replaced by one input S00⁺, and the
remaining inputs are S02 and S03/S06 of `ConditionalSWBoundGoalSplit`:
`donaldsonGoal_of_air_inputs : AllS00PlusInput → AllS02Input → AllS03S06Input → DonaldsonGoal`.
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
namespace IndexTheory.Index.ConditionalSWBoundGoalAir
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical ConditionalSWBoundGoalSignFree ConditionalSWBoundGoalBounded
open ConditionalSWBoundGoalNear ConditionalSWBoundGoalSplit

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

/-- **S00⁺ (characteristic realization for Air's positive determinant class).** Every
characteristic vector is `positiveDeterminantClass C` (the zero-section pullback of the Thom class of
the determinant line with the standard complex sign) for a spin-c cocycle whose spin coframes are
positive for `o`, together with the partitions of unity and the cotangent cover. -/
def S00PlusInput (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) : Prop :=
  ∀ c : Donaldson.IntegralH2 M, Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c →
    ∃ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (_hm : MatchesMetricCoframes (C := C) g q)
      (_hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (J : Type) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
      (_ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
      (_hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (_ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
      (_hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
      And (SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass C = c)
      (∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)

/-- **The SW index bound from S00⁺, S02 and S03/S06 at the canonical orientation**, with the
index formula from Air's unconditional theorem
`SpinCIndexUnconditionalPositiveIndexConsumer.spinC_dirac_index_intersection4` (no R1 premise). -/
theorem swIndexBound_of_air_inputs
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (h00 : S00PlusInput u (canonicalOrientation u hu hneg)) (h2 : S02Input (M := M))
    (h36 : S03S06Input (M := M)) :
    Donaldson.SWIndexBound (Donaldson.intersectionForm u) := by
  have hcal := (canonicalOrientation_spec u hu hneg).1
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol⟩ := h00 c hc
  have hh4 := LiteralSWInputsSplitNear.literalS02GS03BS06Near_of_split C g q hm hq ρ a b ha hb Qc σ
    a₀ b₀ ha₀ hb₀ (h2 g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)
    (h36 g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)
  have hbounded := LiteralSWInputsGarding4Near.literalS02BS03S06_of_garding C g q hm hq ρ a b ha hb
    Qc σ a₀ b₀ ha₀ hb₀ (LiteralSWInputsH4Bound4Near.literalS02GS03S06_of_h4bound C g q hm hq ρ a b
      ha hb Qc σ a₀ b₀ ha₀ hb₀ hh4)
  have hdens := canonical_coulomb_dense u hu hneg g C q hm hq Qc
    (framePositive_of_volume g C q _ hvol) ρ a b ha hb σ a₀ b₀ ha₀ hb₀
  have hinputs := denseBoundedInputsNear% hdens hbounded
  have hA := DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
    (BundleDiracComposition4.geometricForms g q hm hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hm hq)
  have h8 := (SpinCIndexUnconditionalPositiveIndexConsumer.spinC_dirac_index_intersection4 g q hm hq
    (BundleDiracComposition4.geometricForms g q hm hq) hA (fun _ _ _ => rfl) ρ a b ha hb
    (canonicalOrientation u hu hneg) hvol u hcal).2
  rw [OriginalNegativeIntersection4.original_signature u hu hneg, sub_neg_eq_add, hchern] at h8
  exact ⟨_, h8, LiteralSWInputs4Near.literal_index_nonpos_of_inputs C g q hm hq ρ a b ha hb Qc σ
    a₀ b₀ ha₀ hb₀ hinputs⟩

/-- A characteristic vector times a sign is characteristic. -/
theorem isCharacteristic_sign_smul {V : Type*} [AddCommGroup V] [Module ℤ V]
    (B : LinearMap.BilinForm ℤ V) {c : V} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hc : Donaldson.IsCharacteristic B c) : Donaldson.IsCharacteristic B (s • c) := by
  intro x
  rcases hs with rfl | rfl
  · simpa using hc x
  · have h := hc x
    have hneg1 : ((-1 : ℤ) • c) = -c := neg_one_zsmul c
    rw [hneg1, LinearMap.map_neg₂]
    have : -(B c) x - (B x) x = -((B c) x - (B x) x) - 2 * (B x) x := by ring
    rw [this]
    exact dvd_sub (dvd_neg.mpr h) (dvd_mul_right 2 _)

omit [T2Space M] [SimplyConnectedSpace M] in
/-- **Pro's original S00 gives S00⁺**: since `positiveDeterminantClass C = calibrationSign •
firstChernClass C` with `calibrationSign = ±1`, realize `calibrationSign • c` (characteristic
again) by S00. -/
theorem s00PlusInput_of_s00Input
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) (h : S00Input u o) : S00PlusInput u o := by
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol⟩ := h _ (isCharacteristic_sign_smul _
      SpinCIndexProComplexCalibration.calibrationSign_eq_one_or_neg_one hc)
  refine ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀, ?_,
    hvol⟩
  rw [SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass_eq_signed, hchern, smul_smul,
    SpinCIndexProComplexCalibration.calibrationSign_mul_self, one_smul]

/-- S00⁺ on every relevant manifold, at the canonical orientation. -/
def AllS00PlusInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    S00PlusInput u (canonicalOrientation u hu hneg)

/-- **`SWBoundGoal` from three independent inputs.** -/
theorem swBoundGoal_of_air_inputs (h00 : AllS00PlusInput) (h2 : AllS02Input)
    (h36 : AllS03S06Input) : Donaldson.SWBoundGoal := by
  intro X _ _ _ _ _ _ u hu hneg
  exact swIndexBound_of_air_inputs u hu hneg (h00 X u hu hneg) (h2 X) (h36 X)

/-- **The original `DonaldsonGoal` from three independent inputs, with no Chern–Weil input**:
S00⁺ (every characteristic vector is Air's positive determinant class of a spin-c structure with
frames positive for the canonical orientation), S02 (Gårding and injectivity of the Coulomb d⁺)
and S03/S06 (the uniform H4 bound and orientability near compact sets). The index formula is Air's
unconditional theorem. -/
theorem donaldsonGoal_of_air_inputs (h00 : AllS00PlusInput) (h2 : AllS02Input)
    (h36 : AllS03S06Input) : Donaldson.DonaldsonGoal :=
  Donaldson.donaldsonGoal_of_SW_and_Elkies (swBoundGoal_of_air_inputs h00 h2 h36)
    (Donaldson.elkies_of_latticePoisson Donaldson.latticePoissonStatement)

/-- Pro's original S00 on every relevant manifold gives S00⁺. -/
theorem allS00PlusInput_of_allS00Input (h : AllS00Input) : AllS00PlusInput :=
  fun X _ _ _ _ _ _ u hu hneg => s00PlusInput_of_s00Input u _ (h X u hu hneg)

/-- **The original `DonaldsonGoal` from S00, S02 and S03/S06: R1 is no longer needed.** -/
theorem donaldsonGoal_of_s00_s02_s0306 (h00 : AllS00Input) (h2 : AllS02Input)
    (h36 : AllS03S06Input) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_air_inputs (allS00PlusInput_of_allS00Input h00) h2 h36

end IndexTheory.Index.ConditionalSWBoundGoalAir
#lint- only unusedArguments simpNF checkType synTaut
