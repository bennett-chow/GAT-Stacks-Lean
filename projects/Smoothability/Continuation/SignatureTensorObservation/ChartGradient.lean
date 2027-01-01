import Continuation.SignatureScalarProduct.Gradient
import Smoothability.Topology.VectorChartDerivative
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-! On a compact subset of a fixed chart, the original metric gradient controls
the ordinary derivative of a scalar pulled back by the inverse chart. -/
noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem exists_compact_inverseChart_unit_bound (g : SmoothRiemannianMetric I M)
    (a : M) {K : Set M} (hK : IsCompact K)
    (hKa : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) :
    ∃ C ≥ 0, ∀ x ∈ K, ∀ w : E, ‖w‖ = 1 →
      let v := (trivializationAt E (TangentSpace I) a).symmL ℝ x w
      g.inner x v v ≤ C := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let e := trivializationAt E (TangentSpace I) a
  let q (z : M × E) := g.inner z.1 (e.symmL ℝ z.1 z.2) (e.symmL ℝ z.1 z.2)
  have hv : ContinuousOn (fun z : M × E =>
      TotalSpace.mk' E z.1 (e.symmL ℝ z.1 z.2)) e.target := by
    apply e.continuousOn_symm.congr
    intro z hz
    exact congrArg (TotalSpace.mk' E z.1) (e.symmL_apply (R := ℝ) (e.mem_target.mp hz) z.2)
  have hq : ContinuousOn q (K ×ˢ Metric.sphere (0 : E) 1) :=
    (hv.inner_bundle hv).mono (fun z hz => e.mem_target.mpr (hKa hz.1))
  obtain ⟨D, hD⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).bddAbove_image hq
  refine ⟨max D 0, le_max_right _ _, fun x hx w hw => ?_⟩
  have hs : w ∈ Metric.sphere (0 : E) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hw
  exact (hD ⟨(x, w), ⟨hx, hs⟩, rfl⟩).trans (le_max_left _ _)

/-- One constant controls the squared operator norm of the chart derivative in the model norm,
uniformly over real scalars and all points of the compact set interior to the manifold. -/
theorem exists_compact_fderiv_chart_norm_sq_le_gradient (g : SmoothRiemannianMetric I M)
    (a : M) {K : Set M} (hK : IsCompact K)
    (hKa : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) :
    ∃ C ≥ 0, ∀ (f : M → ℝ) (x : M), x ∈ K → I.IsInteriorPoint x →
      MDifferentiableAt I 𝓘(ℝ) f x →
      ‖fderiv ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a x)‖ ^ 2 ≤
        C * g.inner x (gradientFun g f x) (gradientFun g f x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨C, hC, hbound⟩ := exists_compact_inverseChart_unit_bound g a hK hKa
  refine ⟨C, hC, fun f x hx hi hf => ?_⟩
  let e := trivializationAt E (TangentSpace I) a
  let G := gradientFun g f x
  let D := fderiv ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a x)
  have hG : ‖G‖ ^ 2 = g.inner x G G := (real_inner_self_eq_norm_sq G).symm
  have hD : ‖D‖ ≤ ‖G‖ * Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    intro w hw
    let v := e.symmL ℝ x w
    have hv : ‖v‖ ≤ Real.sqrt C := by
      apply Real.le_sqrt_of_sq_le
      exact (real_inner_self_eq_norm_sq v).symm.trans_le (hbound x hx w hw)
    have he := Smoothability.mvfderiv_eq_fderiv_chart_apply a x (hKa hx) hi f hf v
    change mvfderiv I f x v = D (e.continuousLinearMapAt ℝ x (e.symmL ℝ x w)) at he
    rw [e.continuousLinearMapAt_symmL (hKa hx)] at he
    calc
      ‖D w‖ = ‖g.inner x G v‖ :=
        congrArg norm (he.symm.trans (inner_gradientFun g f x v).symm)
      _ ≤ ‖G‖ * ‖v‖ := norm_inner_le_norm (𝕜 := ℝ) G v
      _ ≤ ‖G‖ * Real.sqrt C := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  have hs := pow_le_pow_left₀ (norm_nonneg D) hD 2
  rw [mul_pow, Real.sq_sqrt hC, hG, mul_comm] at hs
  exact hs

end DifferentialGeometry.Geometry.Operator
