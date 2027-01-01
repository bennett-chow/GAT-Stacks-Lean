import IndexTheory.Index.ActualSuppliedDeterminantIndexConsumer4
import IndexTheory.Index.LiteralSWInputs4
import IndexTheory.Donaldson.IntegralTopology
import IndexTheory.Donaldson.ElkiesAnalyticReduction
import IndexTheory.Donaldson.LatticePoissonTransform
import Mathlib.Tactic.Linter

/-!
# `SWBoundGoal` and `DonaldsonGoal` from named open inputs

This file joins:
- the numerical index formula on the original determinant class
  (`ActualSuppliedDeterminantIndexConsumer4`: for the supplied fundamental class `u` of a
  negative definite form there is a calibrated orientation `o` with
  `8 · index(positiveH1Dirac C A) = Q(c₁ C, c₁ C) + rank` for every compatible spin-c datum);
- the literal SW index bound (`LiteralSWInputs4.literal_index_nonpos_of_inputs`:
  `index(positiveH1Dirac C A_ref) ≤ 0` from the named inputs `literalS02S03S06`), applied at
  the reference connection `A_ref = geometricForms g q hm hq`.

`NamedSWInputs u o` is the remaining open content, stated for one characteristic vector at a
time. Every characteristic vector `c` is realized (S00) by literal SW data:
- a spin-c cocycle `C` with `c₁ C = c` and coframes compatible with `o` (`hvol`);
- the unsquared reference-curvature image (Air request R1);
- `literalS02S03S06`: a background form, a spinor and a Coulomb inverse (S02) with compact
  solution fibres (S03) and orientable irreducible atlases (S06).

`swBoundGoal_of_named_inputs` and `donaldsonGoal_of_named_inputs` show that these named inputs
imply `SWBoundGoal` and the original `DonaldsonGoal`. None of the inputs is proved here.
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
namespace IndexTheory.Index.ConditionalSWBoundGoal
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


/-- The named open inputs for the fundamental class `u` and orientation `o`: characteristic
realization (S00) with orientation-compatible frames, the unsquared reference-curvature image
(R1), and the literal S02/S03/S06 inputs. -/
def NamedSWInputs (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) : Prop :=
  ∀ c : Donaldson.IntegralH2 M, Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c →
    ∃ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (hm : MatchesMetricCoframes (C := C) g q)
      (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i))
      (J : Type) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
      (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
      (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
      (κ : Type) (Qc : MetricComplexCotangent.MetricCoframeCover g κ)
      (J₀ : Type) (_ : Fintype J₀) (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
      (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt Euclidean4 (a₀ j)).source)
      (hb₀ : ∀ j, tsupport (σ j) ⊆
        (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber (b₀ j)).baseSet),
      And (Spin4.DeterminantIntegralClass4.firstChernClass C = c)
      (And (∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
      (And (let Aref := BundleDiracComposition4.geometricForms g q hm hq
       let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
       Spin4.DeterminantDeRhamImage4.realImage C =
        closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)
      (LiteralSWInputs4.literalS02S03S06 C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀)))

/-- **The SW index bound from the named inputs.** -/
theorem swIndexBound_of_named_inputs
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u))
    (h : ∀ o : ManifoldOrientation I₄ M 4, IntegralTangentChartCalibration4 o u → NamedSWInputs u o) :
    Donaldson.SWIndexBound (Donaldson.intersectionForm u) := by
  obtain ⟨o, hcal, hidx⟩ := ActualSuppliedDeterminantIndexConsumer4.actual_supplied_u_determinant_index u hu hneg
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, himage, hinputs⟩ := h o hcal c hc
  have hA := DeterminantCurvatureVariation4.determinantCovariantDerivative_contMDiff
    (BundleDiracComposition4.geometricForms g q hm hq) g q
    (BundleDiracComposition4.geometricForms_regularity g q hm hq)
  have h8 := (hidx g q hm hq (BundleDiracComposition4.geometricForms g q hm hq) hA
    (fun _ _ _ => rfl) ρ a b ha hb hvol himage).2
  rw [hchern] at h8
  exact ⟨_, h8, LiteralSWInputs4.literal_index_nonpos_of_inputs C g q hm hq ρ a b ha hb Qc σ a₀ b₀
    ha₀ hb₀ hinputs⟩

/-- The named open inputs on every closed simply connected smooth 4-manifold with negative
definite intersection form, for every orientation calibrated to its fundamental class. -/
def AllNamedSWInputs : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X),
    Donaldson.IsFundamentalClass4 u → Donaldson.PositiveDefinite (-Donaldson.intersectionForm u) →
    ∀ o : ManifoldOrientation I₄ X 4, IntegralTangentChartCalibration4 o u → NamedSWInputs u o

/-- **`SWBoundGoal` from the named open inputs.** -/
theorem swBoundGoal_of_named_inputs (h : AllNamedSWInputs) : Donaldson.SWBoundGoal := by
  intro X _ _ _ _ _ _ u hu hneg
  exact swIndexBound_of_named_inputs u hu hneg (fun o hcal => h X u hu hneg o hcal)

/-- **The original `DonaldsonGoal` from the named open inputs** (integral topology and the
Elkies theorem are already proved). -/
theorem donaldsonGoal_of_named_inputs (h : AllNamedSWInputs) : Donaldson.DonaldsonGoal :=
  Donaldson.donaldsonGoal_of_SW_and_Elkies (swBoundGoal_of_named_inputs h)
    (Donaldson.elkies_of_latticePoisson Donaldson.latticePoissonStatement)

end IndexTheory.Index.ConditionalSWBoundGoal
#lint- only unusedArguments simpNF checkType synTaut
