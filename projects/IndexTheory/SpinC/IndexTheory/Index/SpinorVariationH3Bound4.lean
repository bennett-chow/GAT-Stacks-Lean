import IndexTheory.Index.CotangentH3SupBound
import IndexTheory.Index.SpinorVariationUniform4
import IndexTheory.Index.MetricCotangentH3Real
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
private theorem sqrt_square_half (A n : ℝ) (hA : 0 ≤ A) (hn : 0 ≤ n) :
    Real.sqrt ((A*n)^2) / 2 = (A/2)*n := by
  rw [Real.sqrt_sq (mul_nonneg hA hn)]
  ring
namespace IndexTheory.Index.SpinorVariationH3Bound4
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
/-- The same actual real H3 coefficient norm controls BOTH normalized original
L2 variations, with a constant before all coefficients and spinors. -/
theorem exists_uniform_smooth_variation_H3_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : SmoothRealOneForm (I := I) (M := M),
      ‖positiveVariationL2 g q hm hq β‖ ≤ K * ‖realSmoothH3 Q ρ a b ha hb β‖ ∧
      ‖negativeVariationL2 g q hm hq β‖ ≤ K * ‖realSmoothH3 Q ρ a b ha hb β‖ := by
  have hex := CotangentH3SupBound.exists_covectorSizeSq_le_realH3 Q ρ a b ha hb
  let A : ℝ := hex.choose
  have hA : 0 ≤ A := hex.choose_spec.1
  refine ⟨A / 2, div_nonneg hA (by norm_num), ?_⟩
  intro β
  have heq := sqrt_square_half A ‖realSmoothH3 Q ρ a b ha hb β‖ hA (norm_nonneg _)
  constructor
  · exact (norm_positiveVariationL2_le g q hm hq β _ (sq_nonneg _)
      (hex.choose_spec.2 β)).trans_eq heq
  · exact (norm_negativeVariationL2_le g q hm hq β _ (sq_nonneg _)
      (hex.choose_spec.2 β)).trans_eq heq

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

/-- Continuous coefficient dependence on the ORIGINAL real H3 completion,
with values in genuine complex L2 spinor operators. -/
def positiveVariationH3 : realH3Subspace Q ρ a b ha hb →L[ℝ]
    (PositiveL2Space C g →L[ℂ] NegativeL2Space C g) :=
  (positiveVariationRealLinear g q hm hq).extendOfNorm (realSmoothH3 Q ρ a b ha hb)

/-- The opposite genuine chirality on the SAME original coefficient carrier. -/
def negativeVariationH3 : realH3Subspace Q ρ a b ha hb →L[ℝ]
    (NegativeL2Space C g →L[ℂ] PositiveL2Space C g) :=
  (negativeVariationRealLinear g q hm hq).extendOfNorm (realSmoothH3 Q ρ a b ha hb)

theorem positiveVariationH3_smooth (β : SmoothRealOneForm (I := I) (M := M)) :
    positiveVariationH3 Q ρ a b ha hb q hm hq (realSmoothH3 Q ρ a b ha hb β) =
      positiveVariationL2 g q hm hq β := by
  have hex := exists_uniform_smooth_variation_H3_bound Q ρ a b ha hb q hm hq
  exact @LinearMap.extendOfNorm_eq ℝ ℝ (SmoothRealOneForm (I := I) (M := M))
      (realH3Subspace Q ρ a b ha hb) (PositiveL2Space C g →L[ℂ] NegativeL2Space C g)
      _ _ (RingHom.id ℝ) _ _ _ _ _ _ (originalCoefficientModule Q ρ a b ha hb) (originalCoefficientBoundedSMul Q ρ a b ha hb) _
      (positiveVariationRealLinear g q hm hq) (realSmoothH3 Q ρ a b ha hb) (denseRange_realSmoothH3 Q ρ a b ha hb)
    ⟨hex.choose,fun γ => (hex.choose_spec.2 γ).1⟩ β

theorem negativeVariationH3_smooth (β : SmoothRealOneForm (I := I) (M := M)) :
    negativeVariationH3 Q ρ a b ha hb q hm hq (realSmoothH3 Q ρ a b ha hb β) =
      negativeVariationL2 g q hm hq β := by
  have hex := exists_uniform_smooth_variation_H3_bound Q ρ a b ha hb q hm hq
  exact @LinearMap.extendOfNorm_eq ℝ ℝ (SmoothRealOneForm (I := I) (M := M))
      (realH3Subspace Q ρ a b ha hb) (NegativeL2Space C g →L[ℂ] PositiveL2Space C g)
      _ _ (RingHom.id ℝ) _ _ _ _ _ _ (originalCoefficientModule Q ρ a b ha hb) (originalCoefficientBoundedSMul Q ρ a b ha hb) _
      (negativeVariationRealLinear g q hm hq) (realSmoothH3 Q ρ a b ha hb) (denseRange_realSmoothH3 Q ρ a b ha hb)
    ⟨hex.choose,fun γ => (hex.choose_spec.2 γ).2⟩ β

/-- One geometric constant bounds BOTH actual completed coefficient families,
with the coefficient quantified after the constant. -/
theorem exists_uniform_completed_variation_H3_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b₀ : realH3Subspace Q ρ a b ha hb,
      ‖positiveVariationH3 Q ρ a b ha hb q hm hq b₀‖ ≤ K * ‖b₀‖ ∧
      ‖negativeVariationH3 Q ρ a b ha hb q hm hq b₀‖ ≤ K * ‖b₀‖ := by
  have hex := exists_uniform_smooth_variation_H3_bound Q ρ a b ha hb q hm hq
  refine ⟨hex.choose,hex.choose_spec.1,fun b₀ => ⟨?_,?_⟩⟩
  · exact @LinearMap.norm_extendOfNorm_apply_le ℝ ℝ (SmoothRealOneForm (I := I) (M := M))
      (realH3Subspace Q ρ a b ha hb) (PositiveL2Space C g →L[ℂ] NegativeL2Space C g)
      _ _ (RingHom.id ℝ) _ _ _ _ _ _ (originalCoefficientModule Q ρ a b ha hb) (originalCoefficientBoundedSMul Q ρ a b ha hb) _
      (positiveVariationRealLinear g q hm hq) (realSmoothH3 Q ρ a b ha hb)
      (denseRange_realSmoothH3 Q ρ a b ha hb) hex.choose
      (fun β => (hex.choose_spec.2 β).1) b₀
  · exact @LinearMap.norm_extendOfNorm_apply_le ℝ ℝ (SmoothRealOneForm (I := I) (M := M))
      (realH3Subspace Q ρ a b ha hb) (NegativeL2Space C g →L[ℂ] PositiveL2Space C g)
      _ _ (RingHom.id ℝ) _ _ _ _ _ _ (originalCoefficientModule Q ρ a b ha hb) (originalCoefficientBoundedSMul Q ρ a b ha hb) _
      (negativeVariationRealLinear g q hm hq) (realSmoothH3 Q ρ a b ha hb)
      (denseRange_realSmoothH3 Q ρ a b ha hb) hex.choose
      (fun β => (hex.choose_spec.2 β).2) b₀

/-- Continuity on the original real density determines the actual operator family. -/
theorem positiveVariationH3_unique
    (T : realH3Subspace Q ρ a b ha hb →L[ℝ]
      (PositiveL2Space C g →L[ℂ] NegativeL2Space C g))
    (hT : ∀ β, T (realSmoothH3 Q ρ a b ha hb β) = positiveVariationL2 g q hm hq β) :
    T = positiveVariationH3 Q ρ a b ha hb q hm hq := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_realSmoothH3 Q ρ a b ha hb)
    (isClosed_eq T.continuous (positiveVariationH3 Q ρ a b ha hb q hm hq).continuous)
  intro β
  exact (hT β).trans (positiveVariationH3_smooth Q ρ a b ha hb q hm hq β).symm

theorem negativeVariationH3_unique
    (T : realH3Subspace Q ρ a b ha hb →L[ℝ]
      (NegativeL2Space C g →L[ℂ] PositiveL2Space C g))
    (hT : ∀ β, T (realSmoothH3 Q ρ a b ha hb β) = negativeVariationL2 g q hm hq β) :
    T = negativeVariationH3 Q ρ a b ha hb q hm hq := by
  apply ContinuousLinearMap.ext
  intro u
  apply isClosed_property (denseRange_realSmoothH3 Q ρ a b ha hb)
    (isClosed_eq T.continuous (negativeVariationH3 Q ρ a b ha hb q hm hq).continuous)
  intro β
  exact (hT β).trans (negativeVariationH3_smooth Q ρ a b ha hb q hm hq β).symm
end IndexTheory.Index.SpinorVariationH3Bound4
