import IndexTheory.Analysis.WhitneySmoothingContinuity
import IndexTheory.Analysis.OneFormHeatAdjointContinuity
import IndexTheory.Analysis.OneFormHeatColumnRemainder
import IndexTheory.Analysis.OneFormHeatKernel
import IndexTheory.Analysis.OneFormHeatKernelSmoothness

/-! # Joint continuity after bounded differential operators on heat kernels -/
noncomputable section
open Bundle Manifold Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)

/-- A finite intrinsic jet bound makes a differential operator applied to fixed
positive-time heat flow jointly continuous in the L² input and output point. -/
theorem continuous_formVec_operator_oneFormHeat_of_jet_bound {k : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k)
    (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : M),
      metricExteriorInnerAt g x (S α x) (S α x) ≤
        C * ∑ i ∈ Finset.range N, riemannianFiberNormSq g 0 (1 + i) x
          ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x))
    (t : ℝ) (ht : 0 < t) :
    Continuous (fun q : (tensorL2AlternatingProjection g 1).range × M =>
      W.formVec k (S (smoothOneFormHeatSemigroup g o t ht q.1)) q.2) := by
  classical
  choose B hB hb using fun i : ℕ => exists_uniform_oneFormHeat_covariantDerivative_bound g o i t ht
  let D : ℝ := C * ∑ i ∈ Finset.range N, B i ^ 2
  have hD : 0 ≤ D := mul_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply W.continuous_formVec_family_of_metric_bound g
    (S.comp (smoothOneFormHeatSemigroup g o t ht)) (Real.sqrt_nonneg D)
  intro f x
  have hh := (hS (smoothOneFormHeatSemigroup g o t ht f) x).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hb i f x) hC)
  calc
    _ ≤ C * ∑ i ∈ Finset.range N, B i ^ 2 * ‖f‖ ^ 2 := hh
    _ = (Real.sqrt D * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD]
      dsimp [D]
      rw [← Finset.sum_mul, mul_assoc]

private theorem one_column_fixed_heat (a t : ℝ) (ha : 0 < a) (ht : 2 * a < t)
    (y : M) (v : TangentSpace 𝓘(ℝ, E) y [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatKernelColumn g o t (by linarith) y v =
      smoothOneFormHeatSemigroup g o a ha
        (oneFormHeatSemigroup g o (t - 2 * a)
          (oneFormHeatEvaluationAdjoint g o a ha y v)) := by
  apply ContMDiffSection.ext
  intro x
  rw [oneFormHeatKernelColumn_apply]
  have hta : 0 < t - a := by linarith
  have he := congrArg (fun L => L v) (oneFormHeatKernel_add g o a (t - a) ha hta x y)
  simp only [show a + (t - a) = t by ring] at he
  rw [he, ContinuousLinearMap.comp_apply,
    oneFormHeatEvaluationAdjoint_eq_heatSemigroup g o a (t - a) ha hta (by linarith),
    oneFormHeatEvaluation_apply]
  congr 2
  ring_nf

/-- Applying an operator with a finite intrinsic jet bound to an actual heat
kernel column preserves joint continuity in positive time and both base points. -/
theorem continuousOn_formVec_operator_oneFormHeatKernel_of_jet_bound {k : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k)
    (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : M),
      metricExteriorInnerAt g x (S α x) (S α x) ≤
        C * ∑ i ∈ Finset.range N, riemannianFiberNormSq g 0 (1 + i) x
          ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x))
    (v : DifferentialForm 𝓘(ℝ, E) M 1) :
    ContinuousOn (fun q : ℝ × M × M => if ht : 0 < q.1 then
      W.formVec k (S (oneFormHeatKernelColumn g o q.1 ht q.2.2 (v q.2.2))) q.2.1 else 0)
      (Ioi 0 ×ˢ univ) := by
  intro q hq
  have hq0 : 0 < q.1 := hq.1
  let a := q.1 / 4
  have ha : 0 < a := by dsimp [a]; linarith [hq0]
  have hqa : 2 * a < q.1 := by dsimp [a]; linarith [hq0]
  let U : Set (ℝ × M × M) := Ioi (2 * a) ×ˢ univ
  let F := fun p : ℝ × M × M => oneFormHeatSemigroup g o (p.1 - 2 * a)
    (oneFormHeatEvaluationAdjoint g o a ha p.2.2 (v p.2.2))
  have hF : ContinuousOn F U := by
    apply (oneFormHeatSemigroup g o).continuousOn_uncurry.comp
      (((continuous_fst.sub continuous_const).prodMk
        ((continuous_oneFormHeatEvaluationAdjoint_apply g o a ha v).comp
          continuous_snd.snd)).continuousOn)
    intro p hp
    have hp0 : 2 * a < p.1 := hp.1
    refine ⟨?_, mem_univ _⟩
    change 0 ≤ p.1 - 2 * a
    linarith
  have hc := (continuous_formVec_operator_oneFormHeat_of_jet_bound g o W S N hC hS a ha).continuousOn.comp
    (hF.prodMk continuous_snd.fst.continuousOn) (fun _ _ => mem_univ _)
  have he : ContinuousOn (fun p : ℝ × M × M => if ht : 0 < p.1 then
      W.formVec k (S (oneFormHeatKernelColumn g o p.1 ht p.2.2 (v p.2.2))) p.2.1 else 0) U := by
    apply hc.congr
    intro p hp
    have hp0 : 2 * a < p.1 := hp.1
    have ht : 0 < p.1 := by linarith
    dsimp only
    rw [dite_eq_left ht, one_column_fixed_heat g o a p.1 ha hp.1]
    rfl
  exact (he.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (show q ∈ U from ⟨hqa, mem_univ _⟩))).continuousWithinAt

end IndexTheory.Analysis
