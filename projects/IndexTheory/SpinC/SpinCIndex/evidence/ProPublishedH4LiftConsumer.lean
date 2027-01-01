import SpinCIndex.evidence.ProPublishedEnergySpectrumConsumer

/-! Actual bounded H4 lifts of the resolvent square and the same heat.
Choice selects the unique lift already proved to exist, so no additional
regularity or compatibility hypothesis is imposed. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedH4LiftConsumer

section Geometry

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance cached6 : MeasurableSpace M := borel M
private local instance cached7 : BorelSpace M := ⟨rfl⟩

open IndexTheory.SpinCIndex.ProPublishedH1CoreConsumer
open IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

open IndexTheory.SpinCIndex.ProPublishedH1HeatConsumer
open WeakDirac4

open IndexTheory.SpinCIndex.ProPublishedH1ResolventConsumer

open ProHermitianSobolevAliasesConsumer
open ProPublishedEnergySpacesConsumer

open ProPublishedSobolevResolventConsumer
open DifferentialGeometry.Integral.Measure

private local instance : MeasureTheory.IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

open ProPublishedEnergySpectrumConsumer

section Positive
local notation "inc" => positiveInclusion g ρ a b ha hb
local notation "D" => positiveDirac g q hm hq β ρ a b ha hb
local notation "hc" => positiveCoercive g q hm hq β ρ a b ha hb

/-- The unique lift of the actual positive resolvent square to original H4. -/
def actualPositiveResolventSquaredLift :=
  (exists_actualPositiveResolventSquared_H4 (C := C) g q hm hq β ρ a b ha hb).exists.choose

/-- The selected lift retains exactly the proved original inclusion diagram. -/
theorem actualPositiveResolventSquaredLift_diagram :
    (actualPositiveInclusionH4 (C := C) g ρ a b ha hb).comp
      (actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb) =
    (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb).comp (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb) :=
  by
    convert (exists_actualPositiveResolventSquared_H4
      (C := C) g q hm hq β ρ a b ha hb).exists.choose_spec using 1
    rfl

/-- Power form of the same diagram for the heat factorization API. -/
theorem actualPositiveResolventSquaredLift_power :
    (actualPositiveInclusionH4 (C := C) g ρ a b ha hb).comp
      (actualPositiveResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb) =
    (actualPositiveResolvent (C := C) g q hm hq β ρ a b ha hb) ^ 2 := by
  simpa only [pow_two, ContinuousLinearMap.mul_def] using
    actualPositiveResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb

#check @actualPositiveResolventSquaredLift
#print axioms actualPositiveResolventSquaredLift
#print actualPositiveResolventSquaredLift
#check @actualPositiveResolventSquaredLift_diagram
#print axioms actualPositiveResolventSquaredLift_diagram
#check @actualPositiveResolventSquaredLift_power
#print axioms actualPositiveResolventSquaredLift_power
end Positive

section Negative
local notation "inc" => negativeInclusion g ρ a b ha hb
local notation "D" => negativeDirac g q hm hq β ρ a b ha hb
local notation "hc" => negativeCoercive g q hm hq β ρ a b ha hb

/-- The unique lift of the actual negative resolvent square to original H4. -/
def actualNegativeResolventSquaredLift :=
  (exists_actualNegativeResolventSquared_H4 (C := C) g q hm hq β ρ a b ha hb).exists.choose

/-- The selected lift retains exactly the proved original inclusion diagram. -/
theorem actualNegativeResolventSquaredLift_diagram :
    (actualNegativeInclusionH4 (C := C) g ρ a b ha hb).comp
      (actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb) =
    (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb).comp (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb) :=
  by
    convert (exists_actualNegativeResolventSquared_H4
      (C := C) g q hm hq β ρ a b ha hb).exists.choose_spec using 1
    rfl

/-- Power form of the same diagram for the heat factorization API. -/
theorem actualNegativeResolventSquaredLift_power :
    (actualNegativeInclusionH4 (C := C) g ρ a b ha hb).comp
      (actualNegativeResolventSquaredLift (C := C) g q hm hq β ρ a b ha hb) =
    (actualNegativeResolvent (C := C) g q hm hq β ρ a b ha hb) ^ 2 := by
  simpa only [pow_two, ContinuousLinearMap.mul_def] using
    actualNegativeResolventSquaredLift_diagram (C := C) g q hm hq β ρ a b ha hb

#check @actualNegativeResolventSquaredLift
#print axioms actualNegativeResolventSquaredLift
#print actualNegativeResolventSquaredLift
#check @actualNegativeResolventSquaredLift_diagram
#print axioms actualNegativeResolventSquaredLift_diagram
#check @actualNegativeResolventSquaredLift_power
#print axioms actualNegativeResolventSquaredLift_power
end Negative

end Geometry

end IndexTheory.SpinCIndex.ProPublishedH4LiftConsumer
