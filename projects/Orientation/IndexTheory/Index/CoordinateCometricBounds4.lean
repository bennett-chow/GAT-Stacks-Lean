import IndexTheory.Index.CoordinateCliffordEllipticity4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.Spin4.CoordinateCometricBounds4
open CliffordCoordinateAlgebra4 CoordinateCliffordEllipticity4
open scoped BigOperators Topology ContDiff
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The original Euclidean vector is the finite sum of its coordinate vectors. -/
theorem sum_coordinates {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ξ j • EuclideanSpace.single j (1 : ℝ)) = ξ := by
  ext r
  simp [Pi.single_apply]

/-- Exact Gram expansion of the norm of an actual real covector map. -/
theorem gram_norm_square {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] E4)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∑ i, ∑ j, ξ i * ξ j * inner ℝ (L (EuclideanSpace.single i 1))
      (L (EuclideanSpace.single j 1))) = ‖L ξ‖ ^ 2 := by
  conv_rhs => rw [← real_inner_self_eq_norm_sq, ← sum_coordinates ξ]
  simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
    real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm]
  ring

section Actual
open ChartCoefficients4 DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)

/-- The Gram matrix of the genuine coordinate covector map, with the supplied
metric moving frame. It is not declared to be the identity matrix. -/
def coordinateGram (a b : M) (y : EuStd)
    (i j : Fin (Module.finrank ℝ E4)) : ℝ :=
  inner ℝ (coordinateCovector (C := C) g q a b y (EuclideanSpace.single i 1))
    (coordinateCovector (C := C) g q a b y (EuclideanSpace.single j 1))

theorem coordinateGram_symmetric (a b : M) (y : EuStd) (i j) :
    coordinateGram (C := C) g q a b y i j = coordinateGram (C := C) g q a b y j i :=
  real_inner_comm _ _

theorem coordinateGram_norm_square (a b : M) (y ξ : EuStd) :
    (∑ i, ∑ j, ξ i * ξ j * coordinateGram (C := C) g q a b y i j) =
      ‖coordinateCovector (C := C) g q a b y ξ‖ ^ 2 :=
  gram_norm_square _ ξ

/-- Each individual actual principal coefficient is the genuine Clifford
map of the same transported coordinate basis covector. -/
theorem positivePrincipal_eq_coordinate (a b : M) (y : EuStd)
    (j : Fin (Module.finrank ℝ E4)) :
    positivePrincipalCoefficient (C := C) g q a b j y =
      BundleCliffordCompatibility4.positiveCliffordAction
        (coordinateCovector (C := C) g q a b y (EuclideanSpace.single j 1)) := by
  rw [coordinateCovector, dualFrame_apply, map_sum]
  simp only [EuclideanSpace.inner_single_right, one_mul, map_smul]
  rfl

theorem negativePrincipal_eq_coordinate (a b : M) (y : EuStd)
    (j : Fin (Module.finrank ℝ E4)) :
    negativePrincipalCoefficient (C := C) g q a b j y =
      BundleCliffordCompatibility4.negativeCliffordAction
        (coordinateCovector (C := C) g q a b y (EuclideanSpace.single j 1)) := by
  rw [coordinateCovector, dualFrame_apply, map_sum]
  simp only [EuclideanSpace.inner_single_right, one_mul, map_smul]
  rfl

variable [I.Boundaryless]

/-- The actual variable Gram entries are smooth wherever the original chart
and spin frame are defined. -/
theorem contDiffAt_coordinateGram (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b)
    (i j : Fin (Module.finrank ℝ E4)) :
    ContDiffAt ℝ ∞ (fun z => coordinateGram (C := C) g q a b z i j) y := by
  exact ((contDiffAt_coordinateCovector g q A R a b hy).clm_apply contDiffAt_const).inner ℝ
    ((contDiffAt_coordinateCovector g q A R a b hy).clm_apply contDiffAt_const)

/-- A single smaller compact coordinate ball carries genuine two-sided norm
bounds for all covectors; constants precede the variable point and covector. -/
theorem exists_closedBall_bounds (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ∃ r c K : ℝ, 0 < r ∧ 0 < c ∧ 0 < K ∧
      IsCompact (Metric.closedBall y r) ∧
      Metric.closedBall y r ⊆ chartCoefficientDomain (C := C) a b ∧
      ∀ z ∈ Metric.closedBall y r, ∀ ξ : EuStd,
        c * ‖ξ‖ ≤ ‖coordinateCovector (C := C) g q a b z ξ‖ ∧
        ‖coordinateCovector (C := C) g q a b z ξ‖ ≤ K * ‖ξ‖ := by
  obtain ⟨ε,c,hε,hc,hΩ,hbound⟩ := exists_coordinateCovector_lower_bound g q A R a b hy
  let T := coordinateCovector (C := C) g q a b
  have hT : ContinuousAt T y := (contDiffAt_coordinateCovector g q A R a b hy).continuousAt
  have hnear : ∀ᶠ z in 𝓝 y, ‖T z - T y‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hT.eventually (Metric.ball_mem_nhds (T y) zero_lt_one)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hnear (Metric.ball_mem_nhds y hε))
  refine ⟨δ/2,c,1+‖T y‖,by positivity,hc,by positivity,isCompact_closedBall y (δ/2),?_,?_⟩
  · intro z hz
    exact hΩ (hδsub ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))).2
  · intro z hz ξ
    have hzδ : z ∈ Metric.ball y δ :=
      (Metric.mem_closedBall.mp hz).trans_lt (by linarith)
    have hnorm : ‖T z‖ ≤ 1 + ‖T y‖ := by
      calc
        ‖T z‖ = ‖(T z - T y) + T y‖ := by rw [sub_add_cancel]
        _ ≤ ‖T z - T y‖ + ‖T y‖ := norm_add_le _ _
        _ ≤ 1 + ‖T y‖ := add_le_add (hδsub hzδ).1.le le_rfl
    exact ⟨hbound z (hδsub hzδ).2 ξ,
      (T z).le_opNorm ξ |>.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg ξ))⟩

/-- The same genuine variable Gram form has uniform positive lower and finite
upper quadratic bounds on one smaller closed coordinate ball. -/
theorem exists_closedBall_gram_bounds (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ∃ r ell upper : ℝ, 0 < r ∧ 0 < ell ∧ 0 < upper ∧
      IsCompact (Metric.closedBall y r) ∧
      Metric.closedBall y r ⊆ chartCoefficientDomain (C := C) a b ∧
      ∀ z ∈ Metric.closedBall y r, ∀ ξ : EuStd,
        ell * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, ξ i * ξ j * coordinateGram (C := C) g q a b z i j) ∧
        (∑ i, ∑ j, ξ i * ξ j * coordinateGram (C := C) g q a b z i j) ≤ upper * ‖ξ‖ ^ 2 := by
  obtain ⟨r,c,K,hr,hc,hK,hcompact,hΩ,hbound⟩ := exists_closedBall_bounds g q A R a b hy
  refine ⟨r,c^2,K^2,hr,by positivity,by positivity,hcompact,hΩ,?_⟩
  intro z hz ξ
  rw [coordinateGram_norm_square]
  have h := hbound z hz ξ
  constructor
  · simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ c * ‖ξ‖) h.1 2
  · simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h.2 2

/-- The same compact ball and two constants bound both actual chiral symbols. -/
theorem exists_closedBall_chiral_bounds (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ∃ r ell upper : ℝ, 0 < r ∧ 0 < ell ∧ 0 < upper ∧
      IsCompact (Metric.closedBall y r) ∧
      Metric.closedBall y r ⊆ chartCoefficientDomain (C := C) a b ∧
      ∀ z ∈ Metric.closedBall y r, ∀ ξ : EuStd,
        (∀ ψ : positiveSpinors,
          ell * ‖ξ‖ ^ 2 * ‖ψ‖ ^ 2 ≤
            ‖(∑ j, ξ j • positivePrincipalCoefficient (C := C) g q a b j z) ψ‖ ^ 2 ∧
          ‖(∑ j, ξ j • positivePrincipalCoefficient (C := C) g q a b j z) ψ‖ ^ 2 ≤
            upper * ‖ξ‖ ^ 2 * ‖ψ‖ ^ 2) ∧
        (∀ ψ : negativeSpinors,
          ell * ‖ξ‖ ^ 2 * ‖ψ‖ ^ 2 ≤
            ‖(∑ j, ξ j • negativePrincipalCoefficient (C := C) g q a b j z) ψ‖ ^ 2 ∧
          ‖(∑ j, ξ j • negativePrincipalCoefficient (C := C) g q a b j z) ψ‖ ^ 2 ≤
            upper * ‖ξ‖ ^ 2 * ‖ψ‖ ^ 2) := by
  obtain ⟨r,ell,upper,hr,hell,hupper,hcompact,hΩ,hbound⟩ :=
    exists_closedBall_gram_bounds g q A R a b hy
  refine ⟨r,ell,upper,hr,hell,hupper,hcompact,hΩ,?_⟩
  intro z hz ξ
  have h := hbound z hz ξ
  rw [coordinateGram_norm_square] at h
  constructor
  · intro ψ
    rw [actual_positive_norm_square]
    exact ⟨mul_le_mul_of_nonneg_right h.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)⟩
  · intro ψ
    rw [actual_negative_norm_square]
    exact ⟨mul_le_mul_of_nonneg_right h.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)⟩
end Actual
end IndexTheory.Index.Spin4.CoordinateCometricBounds4
