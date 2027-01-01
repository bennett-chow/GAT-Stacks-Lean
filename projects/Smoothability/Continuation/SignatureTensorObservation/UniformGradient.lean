import Continuation.SignatureTensorObservation.GradientEnergy

/-! Uniform scalar energy bound with the smooth test tensor fixed. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- A fixed smooth tensor on a compact manifold gives a uniformly bounded scalar observation
of the value and first covariant derivative of every smooth tensor of the same degree. -/
theorem exists_inner0S_value_gradient_bound (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) :
    ∃ C ≥ 0, ∀ (A : Tensor0SField ∞ k (I := I) (M := M)) (x : M),
      let f := fun y => inner0S g y k (A y) (B y)
      f x ^ 2 + g.inner x (gradientFun g f x) (gradientFun g f x) ≤
        C * (normSq0S g x k (A x) + normSq0S g x (k+1) (metricNabla0S g A x)) := by
  let D := metricNabla0S g B
  let q := fun x => normSq0S g x k (B x) + normSq0S g x (k+1) (D x)
  have hq : Continuous q := (contMDiff_inner0S g _ _ B.contMDiff B.contMDiff).continuous.add
    (contMDiff_inner0S g _ _ D.contMDiff D.contMDiff).continuous
  obtain ⟨c, hc⟩ := (isCompact_range hq).bddAbove
  let K := max c 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨3 * K, by positivity, fun A x => ?_⟩
  dsimp only
  have hx : q x ≤ K := (hc (Set.mem_range_self x)).trans (le_max_left _ _)
  have h0 := normSq0S_nonneg g x k (B x)
  have h1 := normSq0S_nonneg g x (k+1) (D x)
  change normSq0S g x k (B x) + normSq0S g x (k+1) (D x) ≤ K at hx
  have hb : normSq0S g x k (B x) ≤ K := by linarith
  have hd : normSq0S g x (k+1) (D x) ≤ K := by linarith
  have ha := normSq0S_nonneg g x k (A x)
  have hda := normSq0S_nonneg g x (k+1) (metricNabla0S g A x)
  have hg := gradientFun_inner0S_sq_le g A B x
  dsimp only at hg
  have hcs := inner0S_sq_le_mul g x k (A x) (B x)
  nlinarith only [hcs, hg, mul_le_mul_of_nonneg_left hb ha,
    mul_le_mul_of_nonneg_left hd ha, mul_le_mul_of_nonneg_right hb hda, mul_nonneg hK hda]

end DifferentialGeometry.Tensor0SBundle
