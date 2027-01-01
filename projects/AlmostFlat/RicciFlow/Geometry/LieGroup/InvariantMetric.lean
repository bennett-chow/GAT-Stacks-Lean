/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantTangent
import RicciFlow.Analysis.InnerProductSpace.CoreBilinear
import DifferentialGeometry.Geometry.Metric.BundlePullbackSmooth
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Geometry.Metric.Basic

/-!
# The left-invariant metric determined by an inner product at the identity

The supplied positive core is explicit data, independent of the model-space
norm. Left translation transports it to an actual smooth Riemannian metric.
The formula on invariant fields and comparison of two input cores are retained
in the public API; no metric or its smoothness is assumed as a witness.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

private def constantCoreMetric (c : InnerProductSpace.Core ℝ E) :
    ContMDiffRiemannianMetric I ∞ E (Bundle.Trivial G E) where
  inner _ := c.toContinuousBilinForm
  symm _ v w := by simpa using (c.conj_inner_symm w v)
  pos _ _ hv := c.toContinuousBilinForm_pos hv
  isVonNBounded _ := Geometry.posDef_isVonNBounded c.toContinuousBilinForm
    (fun _ hv => c.toContinuousBilinForm_pos hv)
  contMDiff := by
    intro x₀
    rw [Bundle.contMDiffAt_section]
    convert (contMDiffAt_const (I := I) (c := c.toContinuousBilinForm)) using 1
    ext x v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

/-- Extend a positive inner product at the identity by actual left translation. -/
def leftInvariantMetric (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G)) :
    SmoothRiemannianMetric I G :=
  ContMDiffRiemannianMetric.pullbackFiberwiseContinuousLinearEquiv
      (constantCoreMetric (I := I) (G := G) (show InnerProductSpace.Core ℝ E from c))
      (fun g => (leftTranslateTangentEquiv (I := I) g).symm)
      contMDiff_leftTranslateTangentEquiv_symm

theorem leftInvariantMetric_inner (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (g : G) (v w : TangentSpace I g) :
    (leftInvariantMetric c).inner g v w =
      c.inner ((leftTranslateTangentEquiv g).symm v)
        ((leftTranslateTangentEquiv g).symm w) := rfl

/-- Inner products of invariant fields are the constant prescribed inner products. -/
@[simp]
theorem leftInvariantMetric_inner_mulInvariantVectorField
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (g : G) (v w : GroupLieAlgebra I G) :
    (leftInvariantMetric c).inner g (mulInvariantVectorField v g)
      (mulInvariantVectorField w g) = c.inner v w := by
  rw [leftInvariantMetric_inner, ← leftTranslateTangentEquiv_apply,
    ← leftTranslateTangentEquiv_apply,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- Quadratic-form order at the identity persists at every tangent fiber. -/
theorem leftInvariantMetric_inner_self_le
    (c d : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (h : ∀ v, c.inner v v ≤ d.inner v v) (g : G) (v : TangentSpace I g) :
    (leftInvariantMetric c).inner g v v ≤ (leftInvariantMetric d).inner g v v := h _

/-- The constructed metric has exactly the prescribed value at the identity. -/
@[simp]
theorem leftInvariantMetric_inner_one (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (v w : GroupLieAlgebra I G) :
    (leftInvariantMetric c).inner 1 v w = c.inner v w := by
  simpa only [mulInvariantVectorField_one] using
    leftInvariantMetric_inner_mulInvariantVectorField c 1 v w

/-- Every left translation preserves the constructed metric on actual tangent vectors. -/
theorem leftInvariantMetric_inner_mfderiv_mul_left
    (c : InnerProductSpace.Core ℝ (GroupLieAlgebra I G))
    (a g : G) (v w : TangentSpace I g) :
    (leftInvariantMetric c).inner (a * g)
      (mfderiv I I (fun h : G => a * h) g v)
      (mfderiv I I (fun h : G => a * h) g w) =
    (leftInvariantMetric c).inner g v w := by
  obtain ⟨v₀, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective v
  obtain ⟨w₀, rfl⟩ := (leftTranslateTangentEquiv (I := I) g).surjective w
  simp only [leftTranslateTangentEquiv_apply, mfderiv_mul_left_mulInvariantVectorField,
    leftInvariantMetric_inner_mulInvariantVectorField]

end LieGroup
