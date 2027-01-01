import SpinCIndex.evidence.ProFamilyCutoffConsumer
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! Derivative support is separated from the center by the actual coordinate
radius. Derive local constancy from the retained inverse and the cutoff's
normalization, then use the original scalar gradient/Laplacian locality. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer

section Topological
variable {P M D : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [NormedAddCommGroup D]

/-- A cutoff normalized on the actual radius-r coordinates is identically one
near every point with inverse coordinate norm strictly less than r. -/
theorem family_cutoff_eventually_one
    {O : Set (P × M)} (hO : IsOpen O) (Φ : P × D → M) (Ψ : P × M → D)
    (hΨ : ContinuousOn Ψ O) (hright : ∀ z ∈ O, Φ (z.1, Ψ z) = z.2)
    (η : P × M → ℝ) {r : ℝ}
    (hone : ∀ p v, v ∈ Metric.closedBall (0 : D) r → η (p, Φ (p, v)) = 1)
    {p : P} {y : M} (hy : (p, y) ∈ O) (hv : ‖Ψ (p, y)‖ < r) :
    (fun x => η (p, x)) =ᶠ[𝓝 y] fun _ => 1 := by
  let T : Set M := {x | (p, x) ∈ O}
  have hT : IsOpen T := hO.preimage (continuous_const.prodMk continuous_id)
  have hc : ContinuousAt (fun x => Ψ (p, x)) y :=
    (hΨ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => hx)).continuousAt (hT.mem_nhds hy)
  have hsmall : ∀ᶠ x in 𝓝 y, Ψ (p, x) ∈ Metric.ball (0 : D) r :=
    hc.eventually (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_zero_right] using hv))
  filter_upwards [hT.mem_nhds hy, hsmall] with x hx hxv
  have h := hone p (Ψ (p, x)) (Metric.ball_subset_closedBall hxv)
  rwa [hright (p, x) hx] at h

/-- Outside the JOINT topological support, the same fixed-center slice is
identically zero on a spatial neighborhood. -/
theorem family_cutoff_slice_eventually_zero (η : P × M → ℝ)
    {p : P} {y : M} (hy : (p, y) ∉ tsupport η) :
    (fun x => η (p, x)) =ᶠ[𝓝 y] fun _ => 0 := by
  exact (continuous_const.prodMk continuous_id).continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hy)

end Topological

section Derivatives
variable {E H M P D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace P] [NormedAddCommGroup D]

/-- A nonzero original cutoff gradient or Laplacian can occur only inside
the actual chart domain and outside its radius-r coordinate neighborhood.
No derivative-support or phase-gap assumption is added. -/
theorem family_cutoff_derivative_inverse_gap
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    {O : Set (P × M)} (hO : IsOpen O) (Φ : P × D → M) (Ψ : P × M → D)
    (hΨ : ContinuousOn Ψ O) (hright : ∀ z ∈ O, Φ (z.1, Ψ z) = z.2)
    (η : P × M → ℝ) {r : ℝ}
    (hone : ∀ p v, v ∈ Metric.closedBall (0 : D) r → η (p, Φ (p, v)) = 1)
    (hsupport : tsupport η ⊆ O) (p : P) (y : M)
    (hder : laplacian cov g (fun x => η (p, x)) y ≠ 0 ∨
      gradientFun g (fun x => η (p, x)) y ≠ 0) :
    (p, y) ∈ tsupport η ∧ (p, y) ∈ O ∧ r ≤ ‖Ψ (p, y)‖ := by
  have hs : (p, y) ∈ tsupport η := by
    by_contra h
    have hz := laplacian_gradient_eq_zero_of_eventuallyEq_const cov g
      (family_cutoff_slice_eventually_zero η h)
    exact hder.elim (fun h => h hz.1) (fun h => h hz.2)
  have hy := hsupport hs
  refine ⟨hs, hy, ?_⟩
  by_contra h
  have hz := laplacian_gradient_eq_zero_of_eventuallyEq_const cov g
    (family_cutoff_eventually_one hO Φ Ψ hΨ hright η hone hy (lt_of_not_ge h))
  exact hder.elim (fun h => h hz.1) (fun h => h hz.2)

end Derivatives

#check @family_cutoff_eventually_one
#print axioms family_cutoff_eventually_one
#check @family_cutoff_slice_eventually_zero
#print axioms family_cutoff_slice_eventually_zero
#check @family_cutoff_derivative_inverse_gap
#print axioms family_cutoff_derivative_inverse_gap

end IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
