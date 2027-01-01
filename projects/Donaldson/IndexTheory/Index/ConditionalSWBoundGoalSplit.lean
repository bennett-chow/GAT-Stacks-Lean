import IndexTheory.Index.ConditionalSWBoundGoalNear
import IndexTheory.Index.LiteralSWInputsSplitNear
import Mathlib.Tactic.Linter

/-!
# `DonaldsonGoal` from four independent inputs

`ConditionalSWBoundGoalNear.AllNamedSWInputsNear` asks, for each characteristic vector, for one
spin-c datum satisfying every input at once. Here the inputs are split into four separate
propositions:
- `AllS00Input`: existence of the spin-c data, with c₁ = c and positive frames;
- `AllR1PMInput`: Chern–Weil up to sign;
- `AllS02Input`: Gårding and injectivity of the Coulomb d⁺;
- `AllS03S06Input`: the uniform coefficient-H4 bound and orientability near compact sets.

The last three are stated for **every** spin-c datum, not only the one that S00 produces. That is
stronger than needed, but each holds in principle for any datum on a closed simply connected
4-manifold. In return, the four inputs are independent and can be proved separately.
`donaldsonGoal_of_split_inputs` shows that they suffice.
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
namespace IndexTheory.Index.ConditionalSWBoundGoalSplit
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4
open ConditionalSWBoundGoalCanonical ConditionalSWBoundGoalSignFree ConditionalSWBoundGoalBounded
open ConditionalSWBoundGoalNear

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

/-- **S00 (characteristic realization).** Every characteristic vector is the first Chern class of a
spin-c cocycle whose spin coframes are positive for `o`, together with the partitions of unity
and the cotangent cover that the literal carriers use. -/
def S00Input (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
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
      And (Spin4.DeterminantIntegralClass4.firstChernClass C = c)
      (∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)

/-- **R1± (Chern–Weil up to sign)** for every spin-c datum with compatible coframes. -/
def R1PMInput : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
    (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
      (C.baseSet i)),
    let Aref := BundleDiracComposition4.geometricForms g q hm hq
    let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
    Or (Spin4.DeterminantDeRhamImage4.realImage C =
      closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
        ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)
    (-Spin4.DeterminantDeRhamImage4.realImage C =
      closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
        ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)

/-- **S02 (the Coulomb d⁺: Gårding with compact error and injectivity on `K4`)** for every datum. -/
def S02Input : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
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
    LiteralSWInputsSplitNear.literalS02Near C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- **S03/S06 (the uniform coefficient-H4 bound and orientability near compact sets)** for every
datum, for some background form and spinor. -/
def S03S06Input : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (ι : Type) (C : SpinCCocycle4 I₄ M ι)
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
    LiteralSWInputsSplitNear.literalS03S06Near C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

omit [SimplyConnectedSpace M] in
/-- The four independent inputs give the near named inputs at any orientation. -/
theorem namedSWInputsNear_of_split
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (o : ManifoldOrientation I₄ M 4) (h00 : S00Input u o) (h1 : R1PMInput (M := M))
    (h2 : S02Input (M := M)) (h36 : S03S06Input (M := M)) : NamedSWInputsNear u o := by
  intro c hc
  obtain ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol⟩ := h00 c hc
  exact ⟨g, ι, C, q, hm, hq, J, hJ, ρ, a, b, ha, hb, κ, Qc, J₀, hJ₀, σ, a₀, b₀, ha₀, hb₀,
    hchern, hvol, h1 g ι C q hm hq,
    LiteralSWInputsSplitNear.literalS02GS03BS06Near_of_split C g q hm hq ρ a b ha hb Qc σ
      a₀ b₀ ha₀ hb₀ (h2 g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)
      (h36 g ι C q hm hq J hJ ρ a b ha hb κ Qc J₀ hJ₀ σ a₀ b₀ ha₀ hb₀)⟩

/-- S00 on every relevant manifold, at the canonical orientation. -/
def AllS00Input : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 X)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)),
    S00Input u (canonicalOrientation u hu hneg)

/-- R1± on every closed simply connected smooth 4-manifold. -/
def AllR1PMInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], R1PMInput (M := X)

/-- S02 on every closed simply connected smooth 4-manifold. -/
def AllS02Input : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S02Input (M := X)

/-- S03/S06 on every closed simply connected smooth 4-manifold. -/
def AllS03S06Input : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X], S03S06Input (M := X)

/-- The four independent inputs give `AllNamedSWInputsNear`. -/
theorem allNamedSWInputsNear_of_split (h00 : AllS00Input) (h1 : AllR1PMInput)
    (h2 : AllS02Input) (h36 : AllS03S06Input) : AllNamedSWInputsNear :=
  fun X _ _ _ _ _ _ u hu hneg =>
    namedSWInputsNear_of_split u _ (h00 X u hu hneg) (h1 X) (h2 X) (h36 X)

/-- **The original `DonaldsonGoal` from four independent inputs**: S00 (characteristic
realization at the canonical orientation), R1± (Chern–Weil up to sign), S02 (Gårding and
injectivity of the Coulomb d⁺), and S03/S06 (the uniform H4 bound and orientability near compact
sets). Each is a separate statement over all closed simply connected smooth 4-manifolds, and the
last three over all spin-c data, so they can be proved independently. -/
theorem donaldsonGoal_of_split_inputs (h00 : AllS00Input) (h1 : AllR1PMInput)
    (h2 : AllS02Input) (h36 : AllS03S06Input) : Donaldson.DonaldsonGoal :=
  donaldsonGoal_of_near_inputs (allNamedSWInputsNear_of_split h00 h1 h2 h36)

end IndexTheory.Index.ConditionalSWBoundGoalSplit
#lint- only unusedArguments simpNF checkType synTaut
