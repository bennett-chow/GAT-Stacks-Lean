import Continuation.SignatureCompletedStar.Trace
import Continuation.SignatureHodgeSpectrum.Heat
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Positive completed heat eigenspaces contribute zero to the original Hodge-star heat trace. -/
noncomputable section
open DifferentialGeometry Module.End
open scoped Manifold ContDiff InnerProductSpace
namespace IndexTheory.Analysis
private theorem scalar_diagonal_on_eigenspace {X J : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis J ℝ X)
    (R T : X →L[ℝ] X) (v : X) (μ : ℝ) (r : J → ℝ) (w : ℝ → ℝ)
    (hv : R v = μ • v) (hR : ∀ i, b.repr (R v) i = r i * b.repr v i)
    (hT : ∀ i, b.repr (T v) i = w (r i) * b.repr v i) : T v = w μ • v := by
  apply b.repr.injective
  apply lp.ext
  funext i
  have hs (z : ℝ) : b.repr (z • v) i = z * b.repr v i :=
    (b.repr_apply_apply (z • v) i).trans ((real_inner_smul_right (b i) v z).trans
      (congrArg (z * ·) (b.repr_apply_apply v i).symm))
  refine (hT i).trans (Eq.trans ?_ (hs _).symm)
  by_cases hi : r i = μ
  · rw [hi]
  · have he : μ * b.repr v i = r i * b.repr v i :=
      (hs μ).symm.trans ((congrArg (fun z => b.repr z i) hv.symm).trans (hR i))
    have hz : b.repr v i = 0 := by
      by_contra hn
      exact hi (mul_right_cancel₀ hn he.symm)
    rw [hz, mul_zero, mul_zero]

variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- The actual bounded semigroup multiplies every vector in an entire completed
resolvent eigenspace by the heat factor at its unshifted Hodge rate. -/
theorem twoFormHeatSemigroup_apply_resolvent_eigenspace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (μ : ℝ)
    (u : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) (t : ℝ) (ht : 0 ≤ t) :
    twoFormHeatSemigroup g o t u = Real.exp (-(μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ +
      1)) * t) • (u : (tensorL2AlternatingProjection g 2).range) := by
  exact scalar_diagonal_on_eigenspace (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormCurvatureShiftedResolvent g) (twoFormHeatSemigroup g o t) u μ
    (fun i => (i.1 : ℝ)) (fun q => Real.exp (-(q⁻¹ -
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (mem_eigenspace_iff.mp u.property) (twoFormCurvatureShiftedResolvent_repr_apply g u)
    (twoFormHeatSemigroup_repr_apply g o ht u)

/-- The diagonal of the restricted star on a full finite eigenspace is its trace.
This identity uses the unbundled real shift parameter in both occurrences. -/
theorem sum_inner_star_resolvent_eigenspace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (μ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) :
    let D := eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ
    let L : Module.End ℝ D := (metricHodgeStarResolventEigenspaceTwoForm g o μ).toLinearMap
    (∑ j, inner ℝ (b j) (L (b j))) = LinearMap.trace ℝ D L := by
  dsimp only
  exact (LinearMap.trace_eq_sum_inner _ b).symm

private theorem sum_inner_star_positive_eigenspace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0)
    (hrate : μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≠ 0)
    {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) :
    (∑ j, inner ℝ (b j)
      ((metricHodgeStarResolventEigenspaceTwoForm g o μ).toLinearMap (b j))) = 0 :=
  (sum_inner_star_resolvent_eigenspace g o μ b).trans
    (metricHodgeStarResolventEigenspaceTwoForm_trace_eq_zero g o hμ hrate)

/-- For every orthonormal basis of a completed positive-rate eigenspace the finite sum of
the actual starred heat diagonal coefficients vanishes, at every nonnegative time. -/
theorem sum_star_twoFormHeatSemigroup_positive_eigenspace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4)
    (μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap)
    (hrate : 0 < (μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))
    (t : ℝ) (ht : 0 ≤ t) :
    ∑ j, inner ℝ ((b j : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
        (tensorL2AlternatingProjection g 2).range)
      (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b j))) = 0 := by
  let S := metricHodgeStarResolventEigenspaceTwoForm g o μ
  let c := Real.exp (-((μ : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)
  have he (j : κ) : inner ℝ ((b j : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
        (tensorL2AlternatingProjection g 2).range)
      (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b j))) =
      c * inner ℝ (b j) (S (b j)) := by
    let v : (tensorL2AlternatingProjection g 2).range := b j
    let A := metricHodgeStarTwoFormL2 g o
    have hs : A (twoFormHeatSemigroup g o t v) = c • A v :=
      (congrArg A (twoFormHeatSemigroup_apply_resolvent_eigenspace g o μ (b j) t ht)).trans
        (A.map_smul c v)
    exact (congrArg (inner ℝ v) hs).trans (real_inner_smul_right v (A v) c)
  have hz : (∑ j, inner ℝ (b j) (S (b j))) = 0 :=
    sum_inner_star_positive_eigenspace g o
      (twoFormCurvatureShiftedResolvent_eigenvalue_pos g μ.property).ne' hrate.ne' b
  calc
    _ = ∑ j, c * inner ℝ (b j) (S (b j)) := Finset.sum_congr rfl fun j _ => he j
    _ = c * ∑ j, inner ℝ (b j) (S (b j)) := (Finset.mul_sum _ _ _).symm
    _ = 0 := (congrArg (c * ·) hz).trans (mul_zero c)

end IndexTheory.Analysis
