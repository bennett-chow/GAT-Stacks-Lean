import IndexTheory.Index.ConditionalSWBoundGoalAir
import IndexTheory.Index.HermitianSectionChartCover
import Mathlib.Tactic.Linter

/-!
# S00 reduced to its core: a spin-c structure realizing each characteristic vector

`ConditionalSWBoundGoalSplit.S00Input` asks, for each characteristic vector `c`, for a metric, a
spin-c cocycle with matching smooth coframes, `c₁ = c`, positive frames, **and** the auxiliary
data used by the literal carriers. That auxiliary data is two finite smooth partitions of unity
and a metric coframe cover. It always exists, so `S00CoreInput` asks only for the essential part:
- the second partition is subordinate to the charts and to the spin-c base sets (Codex's
  `HermitianSectionChartCover.exists_finite_chart_partition_of_nhds`);
- the metric coframe cover is the one given by the spin-c coframes themselves;
- the third partition is subordinate to the charts and to the cotangent trivializations.

`donaldsonGoal_of_core_s02_s0306 : AllS00CoreInput → AllS02Input → AllS03S06Input → DonaldsonGoal`.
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
namespace IndexTheory.Index.S00CoreReduction
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical ConditionalSWBoundGoalSignFree ConditionalSWBoundGoalBounded
open ConditionalSWBoundGoalNear ConditionalSWBoundGoalSplit ConditionalSWBoundGoalAir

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

/-- **S00 (core).** Every characteristic vector is the first Chern class of a spin-c cocycle with
matching smooth metric coframes positive for `o`. -/
def S00CoreInput (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) : Prop :=
  ∀ c : Donaldson.IntegralH2 M, Donaldson.IsCharacteristic (Donaldson.intersectionForm u) c →
    ∃ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
      (q : ι → ∀ x : M, MetricTangentCoframe g x)
      (_hm : MatchesMetricCoframes (C := C) g q)
      (_hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
        (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
        (C.baseSet i)),
      And (Spin4.DeterminantIntegralClass4.firstChernClass C = c)
      (∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)

omit [T2Space M] [SimplyConnectedSpace M] in
/-- The core of S00 gives the full S00 input: the partitions of unity and the coframe cover are
constructed. -/
theorem s00Input_of_core [T2Space M]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) (h : S00CoreInput u o) : S00Input u o := by
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, hchern, hvol⟩ := h c hc
  obtain ⟨J, hJ, ρ, cc, ha, hb⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds
    I₄ (fun x => C.baseSet (C.indexAt x))
    (fun x => (C.isOpen_baseSet _).mem_nhds (C.mem_baseSet_at x))
  let Qc : MetricComplexCotangent.MetricCoframeCover g ι :=
    ⟨C.baseSet, C.isOpen_baseSet, C.indexAt, C.mem_baseSet_at, q, hq⟩
  obtain ⟨J₀, hJ₀, σ, c₀, ha₀, hb₀⟩ := HermitianSectionChartCover.exists_finite_chart_partition_of_nhds
    I₄ (fun x => (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber x).baseSet)
    (fun x => (trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt MetricComplexCotangent.C4 Qc.complexCore.Fiber x))
  exact ⟨g, ι, C, q, hm, hq, J, hJ, ρ, cc, cc, ha, hb, ι, Qc, J₀, hJ₀, σ, c₀, c₀, ha₀, hb₀,
    hchern, hvol⟩

/-- The core of S00 on every relevant manifold, at the canonical orientation. -/
def AllS00CoreInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    S00CoreInput u (canonicalOrientation u hu hneg)

/-- The core of S00 gives `AllS00Input`. -/
theorem allS00Input_of_core (h : AllS00CoreInput) : AllS00Input :=
  fun X _ _ _ _ _ _ u hu hneg => s00Input_of_core u _ (h X u hu hneg)

/-- **The original `DonaldsonGoal` from the core of S00, S02 and S03/S06.** -/
theorem donaldsonGoal_of_core_s02_s0306 (h00 : AllS00CoreInput) (h2 : AllS02Input)
    (h36 : AllS03S06Input) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_s00_s02_s0306 (allS00Input_of_core h00) h2 h36

end IndexTheory.Index.S00CoreReduction
#lint- only unusedArguments simpNF checkType synTaut
