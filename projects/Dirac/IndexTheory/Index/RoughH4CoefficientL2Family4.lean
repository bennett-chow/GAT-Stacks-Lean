import IndexTheory.Index.SpinorVariationH3Bound4
import IndexTheory.Index.MetricCotangentH4RealRellich
import IndexTheory.Index.RoughVariationL2Adjoint4
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.RoughH4CoefficientL2Family4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open Spin4 Spin4.VariationUniform4 Spin4.VariationCompact4 Spin4.VariationWeitzenbock4
variable {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
open Filter MetricCotangentH4Real SpinorVariationH3Bound4
private local instance originalCoefficientModule :
    Module ℝ (realH3Subspace Q ρ a b ha hb) :=
  (realH3InnerProductSpace Q ρ a b ha hb).toNormedSpace.toModule
private local instance originalCoefficientNormedSpace :
    NormedSpace ℝ (realH3Subspace Q ρ a b ha hb) :=
  (realH3InnerProductSpace Q ρ a b ha hb).toNormedSpace
private local instance originalCoefficientSMul :
    SMul ℝ (realH3Subspace Q ρ a b ha hb) :=
  (originalCoefficientModule Q ρ a b ha hb).toDistribMulAction.toMulAction.toSemigroupAction.toSMul
private local instance originalCoefficientBoundedSMul :
    IsBoundedSMul ℝ (realH3Subspace Q ρ a b ha hb) :=
  @NormedSpace.toIsBoundedSMul ℝ _ _ _ (originalCoefficientNormedSpace Q ρ a b ha hb)

private local instance higherCoefficientModule :
    Module ℝ (realH4Subspace Q ρ a b ha hb) :=
  (realH4InnerProductSpace Q ρ a b ha hb).toNormedSpace.toModule
private local instance higherCoefficientNormedSpace :
    NormedSpace ℝ (realH4Subspace Q ρ a b ha hb) :=
  (realH4InnerProductSpace Q ρ a b ha hb).toNormedSpace
private local instance higherCoefficientSMul :
    SMul ℝ (realH4Subspace Q ρ a b ha hb) :=
  (higherCoefficientModule Q ρ a b ha hb).toDistribMulAction.toMulAction.toSemigroupAction.toSMul
private local instance higherCoefficientBoundedSMul :
    IsBoundedSMul ℝ (realH4Subspace Q ρ a b ha hb) :=
  @NormedSpace.toIsBoundedSMul ℝ _ _ _ (higherCoefficientNormedSpace Q ρ a b ha hb)

/-- The normalized actual L2 variation on the literal original real H4 coefficient.
This is the accepted H3 family composed with the exact original H4 projection. -/
def positiveVariationH4 :=
  (positiveVariationH3 Q ρ a b ha hb q hm hq).comp (realToH3 Q ρ a b ha hb)

theorem positiveVariationH4_smooth (β : SmoothRealOneForm (I := I) (M := M)) :
    positiveVariationH4 Q ρ a b ha hb q hm hq (realSmoothH4 Q ρ a b ha hb β) =
      positiveVariationL2 g q hm hq β :=
  (congrArg (positiveVariationH3 Q ρ a b ha hb q hm hq)
    (realToH3_smooth Q ρ a b ha hb β)).trans
      (positiveVariationH3_smooth Q ρ a b ha hb q hm hq β)

/-- Compact coefficient dependence, in the actual complex L2 operator norm. -/
theorem isCompactOperator_positiveVariationH4 :
    IsCompactOperator (positiveVariationH4 Q ρ a b ha hb q hm hq) :=
  (MetricCotangentH4RealRellich.isCompactOperator_realToH3 Q ρ a b ha hb).clm_comp
    (positiveVariationH3 Q ρ a b ha hb q hm hq)

/-- The normalized actual L2 variation on the literal original real H4 coefficient.
This is the accepted H3 family composed with the exact original H4 projection. -/
def negativeVariationH4 :=
  (negativeVariationH3 Q ρ a b ha hb q hm hq).comp (realToH3 Q ρ a b ha hb)

theorem negativeVariationH4_smooth (β : SmoothRealOneForm (I := I) (M := M)) :
    negativeVariationH4 Q ρ a b ha hb q hm hq (realSmoothH4 Q ρ a b ha hb β) =
      negativeVariationL2 g q hm hq β :=
  (congrArg (negativeVariationH3 Q ρ a b ha hb q hm hq)
    (realToH3_smooth Q ρ a b ha hb β)).trans
      (negativeVariationH3_smooth Q ρ a b ha hb q hm hq β)

/-- Compact coefficient dependence, in the actual complex L2 operator norm. -/
theorem isCompactOperator_negativeVariationH4 :
    IsCompactOperator (negativeVariationH4 Q ρ a b ha hb q hm hq) :=
  (MetricCotangentH4RealRellich.isCompactOperator_realToH3 Q ρ a b ha hb).clm_comp
    (negativeVariationH3 Q ρ a b ha hb q hm hq)

/-- One constant precedes all original H4 coefficients and controls both chiralities. -/
theorem exists_uniform_completed_variation_H4_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : realH4Subspace Q ρ a b ha hb,
      ‖positiveVariationH4 Q ρ a b ha hb q hm hq β‖ ≤ K * ‖β‖ ∧
      ‖negativeVariationH4 Q ρ a b ha hb q hm hq β‖ ≤ K * ‖β‖ := by
  have h := exists_uniform_completed_variation_H3_bound Q ρ a b ha hb q hm hq
  refine ⟨h.choose,h.choose_spec.1,fun β => ⟨?_,?_⟩⟩
  · exact ((h.choose_spec.2 (realToH3 Q ρ a b ha hb β)).1).trans
      (mul_le_mul_of_nonneg_left (realToH3_norm_le Q ρ a b ha hb β) h.choose_spec.1)
  · exact ((h.choose_spec.2 (realToH3 Q ρ a b ha hb β)).2).trans
      (mul_le_mul_of_nonneg_left (realToH3_norm_le Q ρ a b ha hb β) h.choose_spec.1)

/-- Cross-adjointness on the original L2 spaces for every original real H4 coefficient. -/
theorem variationH4_inner (β : realH4Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    inner ℂ (positiveVariationH4 Q ρ a b ha hb q hm hq β u) v =
      inner ℂ u (negativeVariationH4 Q ρ a b ha hb q hm hq β v) :=
  RoughVariationL2Adjoint4.variationH3_inner Q ρ a b ha hb q hm hq
    (realToH3 Q ρ a b ha hb β) u v

/-- A single subsequence simultaneously converges in original real H3, original
real L2, and BOTH actual complex L2 operator norms. The limit is honestly in H3. -/
theorem bounded_H4_coefficient_subsequence
    (u : ℕ → realH4Subspace Q ρ a b ha hb) (B : ℝ) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : realH3Subspace Q ρ a b ha hb), StrictMono φ ∧
      Tendsto (fun n => realToH3 Q ρ a b ha hb (u (φ n))) atTop (𝓝 v) ∧
      Tendsto (fun n => MetricCotangentH4Real.realInclusion Q ρ a b ha hb (u (φ n)))
        atTop (𝓝 (MetricCotangentH3Real.realInclusion Q ρ a b ha hb v)) ∧
      Tendsto (fun n => positiveVariationH4 Q ρ a b ha hb q hm hq (u (φ n)))
        atTop (𝓝 (positiveVariationH3 Q ρ a b ha hb q hm hq v)) ∧
      Tendsto (fun n => negativeVariationH4 Q ρ a b ha hb q hm hq (u (φ n)))
        atTop (𝓝 (negativeVariationH3 Q ρ a b ha hb q hm hq v)) := by
  have h := MetricCotangentH4RealRellich.bounded_realH4_subsequence Q ρ a b ha hb u B hu
  obtain ⟨φ,v,hφ,h3,h2⟩ := h
  exact ⟨φ,v,hφ,h3,h2,
    ((positiveVariationH3 Q ρ a b ha hb q hm hq).continuous.tendsto v).comp h3,
    ((negativeVariationH3 Q ρ a b ha hb q hm hq).continuous.tendsto v).comp h3⟩
end IndexTheory.Index.RoughH4CoefficientL2Family4
