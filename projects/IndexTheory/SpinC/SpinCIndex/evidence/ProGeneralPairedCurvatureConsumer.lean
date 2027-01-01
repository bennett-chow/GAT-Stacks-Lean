import SpinCIndex.evidence.ProChiralAlgebraConsumer
import SpinCIndex.evidence.ProGeneralCurvatureMatrixConsumer
import SpinCIndex.evidence.ProPairedCurvatureConsumer

/-! A bounded original-carrier check of the remaining finite-curvature interface.
The hypotheses are FULL block-operator matches. The chiral projection maps are
not asserted to preserve products of arbitrary matrices. This file constructs
no geometric curvature match and no heat coefficient. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProGradedFrameConsumer
open IndexTheory.SpinCIndex.ProGradedCoefficientConsumer
open IndexTheory.SpinCIndex.ProGeneralCurvatureMatrixConsumer
open scoped Manifold ContDiff BigOperators
open IndexTheory.SpinCIndex.ProPairedCurvatureConsumer
namespace IndexTheory.SpinCIndex.ProGeneralPairedCurvatureConsumer

private local instance : NormedAddCommGroup OriginalChiralEndPair :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalChiralEndPair
    (inferInstance : NonUnitalNormedRing OriginalChiralEndPair)
private local instance : NormedSpace ℝ OriginalChiralEndPair :=
  NormedAlgebra.toNormedSpace OriginalChiralEndPair
private local instance : NormedAddCommGroup OriginalFiberEnd :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalFiberEnd
    (inferInstance : NonUnitalNormedRing OriginalFiberEnd)
private local instance : NormedSpace ℝ OriginalFiberEnd :=
  NormedAlgebra.toNormedSpace OriginalFiberEnd

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- FULL center curvature matches give the original metric Pontryagin
contraction. All ordered tangent pairs and the same original frame are retained. -/
theorem originalPairCurvatureSquareTrace
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (F : SpinMatrix) (Ω : Fin 4 → Fin 4 → OriginalChiralEndPair)
    (h : ∀ i j, originalChiralAlgebraBlock (Ω i j) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        F i j).toEuclideanLin.toContinuousLinearMap) :
    (∑ i, ∑ j, chiralRealTrace (Ω i j * Ω i j)) =
      -(8 * Real.pi ^ 2) * metricPontryaginFourForm g x b := by
  simp_rw [originalPairSquareTrace_of_block_match _ _ (h _ _)]
  have ht := congrArg Complex.re
    (original_metric_spin_curvature_trace_eq_pontryagin g x b hb F)
  simpa only [Complex.re_sum, Complex.ofReal_re] using ht

/-- The normalized coefficient after FULL geometric matches, in the SAME
actual tangent frame. The coefficient equality is the intermediate output of
the proved U2 theorem, not a public index hypothesis. The curvature two-form F
is shared by BOTH matches. No orientation or integral-Chern comparison follows
from this pointwise algebraic result alone. -/
theorem normalizedOriginalPairCoefficient
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (s : ℝ)
    (F : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (K U2 : OriginalChiralEndPair) (Ω : Fin 4 → Fin 4 → OriginalChiralEndPair)
    (hK : originalChiralAlgebraBlock (-K) =
      (diracPotential s (TwoFormWedge4.coordinates F b)).toEuclideanLin.toContinuousLinearMap)
    (hΩ : ∀ i j, originalChiralAlgebraBlock (Ω i j) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        (fun k l => F ![b k, b l]) i j).toEuclideanLin.toContinuousLinearMap)
    (hU2 : chiralRealTrace U2 =
      (1 / 2 : ℝ) * chiralRealTrace (K * K) +
      (1 / 12 : ℝ) * ∑ i, ∑ j, chiralRealTrace (Ω i j * Ω i j)) :
    ((4 * Real.pi) ^ 2)⁻¹ * chiralRealTrace U2 =
      -(ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) b).re /
        (32 * Real.pi ^ 2) - metricPontryaginFourForm g x b / 24 := by
  rw [hU2, originalPairPotentialSquareTrace K s _ hK, complexWedgeTop_coordinates,
    originalPairCurvatureSquareTrace g x b hb _ Ω hΩ]
  field_simp [Real.pi_ne_zero]
  ring

#check @originalPairCurvatureSquareTrace
#print axioms originalPairCurvatureSquareTrace
#check @normalizedOriginalPairCoefficient
#print axioms normalizedOriginalPairCoefficient
end IndexTheory.SpinCIndex.ProGeneralPairedCurvatureConsumer
