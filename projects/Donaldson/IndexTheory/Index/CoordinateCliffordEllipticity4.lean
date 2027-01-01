import IndexTheory.Index.CliffordCoordinateAlgebra4
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.Spin4.CoordinateCliffordEllipticity4
open CliffordCoordinateAlgebra4
open scoped BigOperators Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem dualFrame_apply_coord {n : ℕ} (W : Fin 4 → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (r : Fin 4) :
    (dualFrame W ξ) r = inner ℝ (W r) ξ := by
  rw [dualFrame_apply]
  simp [Pi.single_apply]

theorem dualFrame_eq_adjoint {n : ℕ} (L : E4 →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    dualFrame (fun r => L (EuclideanSpace.single r 1)) = L.adjoint := by
  ext ξ r
  rw [dualFrame_apply_coord]
  have h := L.adjoint_inner_right (EuclideanSpace.single r 1) ξ
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h.symm

private theorem adjoint_isInvertible {n : ℕ}
    {L : E4 →L[ℝ] EuclideanSpace ℝ (Fin n)} (hL : L.IsInvertible) :
    L.adjoint.IsInvertible := by
  obtain ⟨e,he⟩ := hL
  rw [← he]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := e.symm.toContinuousLinearMap.adjoint)
  · rw [← ContinuousLinearMap.adjoint_comp]
    simp [ContinuousLinearMap.adjoint_id]
  · rw [← ContinuousLinearMap.adjoint_comp]
    simp [ContinuousLinearMap.adjoint_id]

/-- A continuous finite-dimensional injective operator family has one positive
lower constant on a neighborhood. This is a perturbation estimate, not UCP. -/
theorem exists_local_uniform_lower_bound {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : X → E →L[ℝ] F} {x : X} (hT : ContinuousAt T x)
    (hinj : Function.Injective (T x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ v, c * ‖v‖ ≤ ‖T y v‖ := by
  obtain ⟨K,hK,hanti⟩ := (T x).toLinearMap.injective_iff_antilipschitz.mp hinj
  have hKr : 0 < (K : ℝ) := hK
  let c : ℝ := (2 * (K : ℝ))⁻¹
  have hc : 0 < c := by positivity
  refine ⟨c,hc,?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, ‖T y - T x‖ < c := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hT.eventually (Metric.ball_mem_nhds (T x) hc)
  filter_upwards [hnear] with y hy
  intro v
  have h0 : ‖v‖ ≤ (K : ℝ) * ‖T x v‖ := (T x).bound_of_antilipschitz hanti v
  have htri : ‖T x v‖ ≤ ‖T y v‖ + c * ‖v‖ := by
    calc
      ‖T x v‖ = ‖T y v + (T x - T y) v‖ := by
        congr 1
        simp only [sub_apply]
        abel
      _ ≤ ‖T y v‖ + ‖(T x - T y) v‖ := norm_add_le _ _
      _ ≤ ‖T y v‖ + ‖T x - T y‖ * ‖v‖ :=
        add_le_add le_rfl ((T x - T y).le_opNorm v)
      _ ≤ ‖T y v‖ + c * ‖v‖ := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ((norm_sub_rev (T x) (T y)).trans_le hy.le) (norm_nonneg v))
  have hKc : (K : ℝ) * c = 1 / 2 := by
    dsimp [c]
    field_simp
  have hhalf : (K : ℝ) * (c * ‖v‖) = ‖v‖ / 2 := by
    rw [← mul_assoc,hKc]
    ring
  change (2 * (K : ℝ))⁻¹ * ‖v‖ ≤ ‖T y v‖
  apply (inv_mul_le_iff₀ (show 0 < 2 * (K : ℝ) by positivity)).2
  have hbound := mul_le_mul_of_nonneg_left htri (le_of_lt hKr)
  rw [mul_add,hhalf] at hbound
  nlinarith

section Actual
open ChartCoefficients4 DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)

/-- The actual pushed original orthonormal frame as one continuous linear map. -/
def frameTransport (a b : M) (y : EuStd) : E4 →L[ℝ] EuStd :=
  (toEuclidean : E4 ≃L[ℝ] EuStd).toContinuousLinearMap.comp
    ((mfderiv I 𝓘(ℝ,E4) (extChartAt I a) (chartInverse (I := I) a y)).comp
      ((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm.toContinuousLinearMap)

theorem frameTransport_isInvertible (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    (frameTransport (C := C) g q a b y).IsInvertible := by
  have hz := ((mem_chartCoefficientDomain (C := C) a b y).mp hy).1
  have hx : chartInverse (I := I) a y ∈ (extChartAt I a).source :=
    (extChartAt I a).map_target hz
  exact ContinuousLinearMap.isInvertible_equiv.comp
    ((isInvertible_mfderiv_extChartAt hx).comp ContinuousLinearMap.isInvertible_equiv)

theorem coordinateCovector_eq_adjoint (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    coordinateCovector (C := C) g q a b y = (frameTransport (C := C) g q a b y).adjoint := by
  have hw : (fun r => pushedFrameDirection (C := C) g q a b r y) =
      (fun r => frameTransport (C := C) g q a b y (EuclideanSpace.single r 1)) := by
    funext r
    exact pushedFrameDirection_eq_mfderiv (C := C) g q a b r hy
  change dualFrame _ = _
  rw [hw,dualFrame_eq_adjoint]

/-- Coordinate nonzero covectors remain nonzero in the genuine original frame.
This is derived from the actual chart derivative and coframe equivalences. -/
theorem coordinateCovector_isInvertible (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    (coordinateCovector (C := C) g q a b y).IsInvertible := by
  rw [coordinateCovector_eq_adjoint g q a b hy]
  exact adjoint_isInvertible (frameTransport_isInvertible g q a b hy)
variable [I.Boundaryless]

/-- Local smoothness is proved for the actual covector transport, using the
same smooth original moving frame as the coordinate Dirac coefficients. -/
theorem contDiffAt_coordinateCovector (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ContDiffAt ℝ ∞ (coordinateCovector (C := C) g q a b) y := by
  change ContDiffAt ℝ ∞ (fun z => ∑ r,
    (innerSL ℝ (pushedFrameDirection (C := C) g q a b r z)).smulRight
      (EuclideanSpace.single r 1)) y
  apply ContDiffAt.sum
  intro r _
  exact ((innerSL ℝ).contDiff.contDiffAt.comp y
    (contDiffAt_pushedFrameDirection A g q R a b r hy)).smulRight contDiffAt_const

/-- A genuine smaller coordinate ball and one positive lower constant for all
covectors and all points in that ball, with the original frame and norms. -/
theorem exists_coordinateCovector_lower_bound (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      Metric.ball y ε ⊆ chartCoefficientDomain (C := C) a b ∧
      ∀ z ∈ Metric.ball y ε, ∀ ξ : EuStd,
        c * ‖ξ‖ ≤ ‖coordinateCovector (C := C) g q a b z ξ‖ := by
  have hInv := coordinateCovector_isInvertible g q a b hy
  have hinj : Function.Injective (coordinateCovector (C := C) g q a b y) := by
    rw [← hInv.choose_spec]
    exact hInv.choose.injective
  have hcont := (contDiffAt_coordinateCovector g q A R a b hy).continuousAt
  obtain ⟨c,hc,hN⟩ := exists_local_uniform_lower_bound hcont hinj
  have hΩ := (isOpen_chartCoefficientDomain (C := C) a b).mem_nhds hy
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN hΩ)
  exact ⟨ε,c,hε,hc,fun z hz => (hball hz).2,fun z hz => (hball hz).1⟩

/-- One actual coordinate ball and one positive constant work for both chiral
principal symbols in the original Euclidean and spinor norms. -/
theorem exists_actual_chiral_lower_bounds (A : SpinCConnectionForms4 C)
    (R : SpinCFrameRegularity4 A g q) (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      Metric.ball y ε ⊆ chartCoefficientDomain (C := C) a b ∧
      ∀ z ∈ Metric.ball y ε, ∀ ξ : EuStd,
        (∀ s : positiveSpinors,
          (c * ‖ξ‖) ^ 2 * ‖s‖ ^ 2 ≤
            ‖(∑ j, ξ j • positivePrincipalCoefficient (C := C) g q a b j z) s‖ ^ 2) ∧
        (∀ s : negativeSpinors,
          (c * ‖ξ‖) ^ 2 * ‖s‖ ^ 2 ≤
            ‖(∑ j, ξ j • negativePrincipalCoefficient (C := C) g q a b j z) s‖ ^ 2) := by
  obtain ⟨ε,c,hε,hc,hΩ,hbound⟩ := exists_coordinateCovector_lower_bound g q A R a b hy
  refine ⟨ε,c,hε,hc,hΩ,?_⟩
  intro z hz ξ
  have hsq : (c * ‖ξ‖) ^ 2 ≤ ‖coordinateCovector (C := C) g q a b z ξ‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hbound z hz ξ) 2
  constructor
  · intro s
    rw [actual_positive_norm_square]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · intro s
    rw [actual_negative_norm_square]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end Actual
end IndexTheory.Index.Spin4.CoordinateCliffordEllipticity4
