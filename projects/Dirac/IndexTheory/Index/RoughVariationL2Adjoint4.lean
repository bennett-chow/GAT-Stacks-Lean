import IndexTheory.Index.SpinorVariationH3Bound4
import IndexTheory.Index.SpinorPerturbedH1Domain4
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.RoughVariationL2Adjoint4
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

open IndexTheory.Index.SpinorVariationH3Bound4
/-- Actual completed coefficient variations remain cross-adjoints on the same
original L2 spaces. The smooth identity is extended along original real H3 density. -/
theorem variationH3_inner (β : realH3Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    inner ℂ (positiveVariationH3 Q ρ a b ha hb q hm hq β u) v =
      inner ℂ u (negativeVariationH3 Q ρ a b ha hb q hm hq β v) := by
  apply isClosed_property (denseRange_realSmoothH3 Q ρ a b ha hb)
    (isClosed_eq
      (((positiveVariationH3 Q ρ a b ha hb q hm hq).continuous.clm_apply
        continuous_const).inner continuous_const)
      (continuous_const.inner
        ((negativeVariationH3 Q ρ a b ha hb q hm hq).continuous.clm_apply continuous_const)))
  intro γ
  exact (congrArg (fun T : PositiveL2Space C g →L[ℂ] NegativeL2Space C g => inner ℂ (T u) v)
      (positiveVariationH3_smooth Q ρ a b ha hb q hm hq γ)).trans
    ((Spin4.PerturbedH1Domain4.variationL2_inner g q hm hq γ u v).trans
      (congrArg (fun T : NegativeL2Space C g →L[ℂ] PositiveL2Space C g => inner ℂ u (T v))
        (negativeVariationH3_smooth Q ρ a b ha hb q hm hq γ)).symm)

/-- The opposite pairing orientation used by the original positive transpose tests. -/
theorem negativeVariationH3_inner (β : realH3Subspace Q ρ a b ha hb)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    inner ℂ (negativeVariationH3 Q ρ a b ha hb q hm hq β v) u =
      inner ℂ v (positiveVariationH3 Q ρ a b ha hb q hm hq β u) := by
  have h := congrArg star (variationH3_inner Q ρ a b ha hb q hm hq β u v)
  simpa only [← starRingEnd_apply, inner_conj_symm] using h.symm
end IndexTheory.Index.RoughVariationL2Adjoint4
