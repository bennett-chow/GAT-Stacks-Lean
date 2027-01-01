import IndexTheory.Topology.BallBoundarySphere
import IndexTheory.Integration.SmoothDomainMetric
import DifferentialGeometry.Geometry.Operator.GradientPullback
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Boundary.ExtremumNormal

/-! # The actual outward normal of the Euclidean unit ball -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The gradient is computed for the actual Euclidean metric. -/
theorem gradientFun_euclidean_norm_sq (x : E) :
    gradientFun (euclideanMetric (E := E)) (fun y => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  apply (metricFlatEquiv (euclideanMetric (E := E)) x).injective
  ext v
  change (inner ℝ : E → E → ℝ) (gradientFun (euclideanMetric (E := E)) (fun y => ‖y‖ ^ 2) x) v =
    inner ℝ ((2 : ℝ) • x) v
  have h : (inner ℝ : E → E → ℝ) (gradientFun (euclideanMetric (E := E)) (fun y => ‖y‖ ^ 2) x) v =
      fderiv ℝ (fun y : E => ‖y‖ ^ 2) x v :=
    (inner_gradientFun (euclideanMetric (E := E)) (fun y => ‖y‖ ^ 2) x v).trans
      (congrArg (fun L => L v) (mvfderiv_eq_fderiv (f := fun y : E => ‖y‖ ^ 2) (x := x)))
  apply h.trans
  rw [fderiv_norm_sq_apply]
  let w : E := v
  change (2 • (innerSL ℝ x)) w = inner ℝ ((2 : ℝ) • x) w
  simp only [two_smul, _root_.add_apply, inner_add_left, innerSL_apply_apply]

end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ}
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
  ⟨by simp⟩

variable (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1)
  (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1))

/-- Under the domain inclusion, the actual outward unit normal is the radius
vector. The result holds for every smooth boundary atlas on the actual ball. -/
theorem closedBall_outwardNormal_mfderiv :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ x : BoundaryManifold (𝓡∂ (n+1))
      (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      mfderiv (𝓡∂ (n+1)) (𝓡 (n+1))
        (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1 →
          EuclideanSpace ℝ (Fin (n+1))) x.val
        (outwardNormal (C.inducedMetric euclideanMetric) x) = x.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  let E := EuclideanSpace ℝ (Fin (n+1))
  let K := closedBall (0 : E) 1
  let f : K → ℝ := fun y => ‖y.val‖ ^ 2
  let g := C.inducedMetric euclideanMetric
  let L := mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → E) x.val
  have hx : ‖x.val.val‖ = 1 := (C.closedBall_isBoundaryPoint_iff x.val).mp x.property
  have hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ) ∞ (fun y : E => ‖y‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := E)).contMDiff
  have hG : L (gradientFun g f x.val) = (2 : ℝ) • x.val.val := by
    have h := mfderiv_gradientFun_eq_of_pullback_inner g euclideanMetric
      (Subtype.val : K → E) x.val (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      (C.inducedMetric_inner euclideanMetric x.val)
      (C.mfderiv_subtypeVal_bijective x.val).surjective
      (fun y : E => ‖y‖ ^ 2) (hf.mdifferentiableAt (by simp))
    exact h.trans (gradientFun_euclidean_norm_sq x.val.val)
  have hnorm : g.inner x.val (gradientFun g f x.val) (gradientFun g f x.val) = 4 := by
    rw [C.inducedMetric_inner, euclideanMetric_inner, hG]
    change inner ℝ ((2 : ℝ) • x.val.val) ((2 : ℝ) • x.val.val) = 4
    have hinner : inner ℝ x.val.val x.val.val = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    simpa only [inner_smul_left, inner_smul_right, conj_trivial, hinner] using (by norm_num : (2 : ℝ) * (2 * 1) = 4)
  have hreg : mfderiv (𝓡∂ (n+1)) 𝓘(ℝ) f x.val ≠ 0 := by
    intro hz
    have hzero : normGradSqFun g f x.val = 0 := normGradSqFun_eq_zero_iff.mpr hz
    change g.inner x.val (gradientFun g f x.val) (gradientFun g f x.val) = 0 at hzero
    rw [hnorm] at hzero
    norm_num at hzero
  have hmax : IsLocalMax f x.val := Filter.Eventually.of_forall fun y => by
    change ‖y.val‖ ^ 2 ≤ ‖x.val.val‖ ^ 2
    rw [hx]
    have hy : ‖y.val‖ ≤ 1 := by simpa only [K, mem_closedBall, dist_zero_right] using y.property
    nlinarith [norm_nonneg y.val]
  have hν := outwardNormal_eq_levelSetOutwardNormal_of_isLocalMax g hmax
    ((hf.comp C.contMDiff_subtype_val).mdifferentiableAt (by simp)) hreg
  change L (outwardNormal g x) = x.val.val
  rw [hν, levelSetOutwardNormal_eq g f x.val (by rw [hnorm]; norm_num),
    hnorm, map_smul, hG]
  change (Real.sqrt 4)⁻¹ • ((2 : ℝ) • (x.val.val : E)) = (x.val.val : E)
  rw [smul_smul]
  norm_num

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
