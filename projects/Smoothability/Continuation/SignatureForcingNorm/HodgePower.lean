import Continuation.SignatureAlternatingL2.TwoFormNorm
import Continuation.SignatureRawLaplacian.Bridge

/-! Exact original energy and norm bounds for powers of the smooth Hodge Laplacian. -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem metric_sign_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (j : ℕ) (v : V) :
    D.inner ((-1 : ℝ) ^ j • v) ((-1 : ℝ) ^ j • v) = D.inner v v := by
  simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- The sign in the original Weitzenböck identity cancels in every squared norm. -/
theorem norm_sq_smoothFormToAlternatingL2_hodge_pow (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (j : ℕ) (α : DifferentialForm I M 2) :
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      metricTwoFormCurvaturePotential g x (ψ x)
    ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacianTwoForm g o ^ j) α)‖ ^ 2 =
      ∫ x, (twoFormMetricData g x).inner
        (((L^[j]) (fun y => α y)) x) (((L^[j]) (fun y => α y)) x)
        ∂riemannianVolumeMeasure I M g := by
  dsimp only
  rw [norm_sq_smoothFormToAlternatingL2]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [metricHodgeLaplacianTwoForm_pow_apply]
  exact metric_sign_self _ j _

/-- Original pointwise heat-generator energy bounds imply actual Hodge graph-norm bounds. -/
theorem norm_smoothFormToAlternatingL2_hodge_pow_le_of_pointwise
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (j n : ℕ) (α : DifferentialForm I M 2) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (h : let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
        metricTwoFormCurvaturePotential g x (ψ x)
      ∀ x, (twoFormMetricData g x).inner
        (((L^[j]) (fun y => α y)) x) (((L^[j]) (fun y => α y)) x) ≤ B * t ^ (2 * n)) :
    ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacianTwoForm g o ^ j) α)‖ ≤
      Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal) * t ^ n := by
  have hp : ∀ x, (twoFormMetricData g x).inner
      (((metricHodgeLaplacianTwoForm g o ^ j) α) x)
      (((metricHodgeLaplacianTwoForm g o ^ j) α) x) ≤ B * t ^ (2 * n) := by
    intro x
    rw [metricHodgeLaplacianTwoForm_pow_apply, metric_sign_self]
    exact h x
  have he := norm_sq_smoothFormToAlternatingL2_le g
    ((metricHodgeLaplacianTwoForm g o ^ j) α) (B * t ^ (2 * n)) hp
  have hv : 0 ≤ (riemannianVolumeMeasure I M g univ).toReal := ENNReal.toReal_nonneg
  have hs : (Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal) * t ^ n) ^ 2 =
      B * t ^ (2 * n) * (riemannianVolumeMeasure I M g univ).toReal := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hB hv), ← pow_mul, Nat.mul_comm n 2]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg ht n))).mp
    (he.trans_eq hs.symm)

end IndexTheory.Analysis
