/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm
import RicciFlow.Analysis.Sobolev.VectorAdjointForm

/-! # Literal scalar-volume form on the original vector L2 completion -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
section Multiplication
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
private lemma mul_mem (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    MemLp (fun x => φ x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hm.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

private def mulLp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (mul_mem φ hm hb f).toLp _

private lemma mulLp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulLp φ hm hb f =ᵐ[μ] fun x => φ x * f x := MemLp.coeFn_toLp _

private lemma mulLp_bound (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    ‖mulLp φ hm hb f‖ ≤ B * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulLp_ae φ hm hb f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private def mulOp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous {
    toFun := mulLp φ hm hb
    map_add' := by
      intro f h
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (f+h),mulLp_ae φ hm hb f,
        mulLp_ae φ hm hb h,Lp.coeFn_add f h,
        Lp.coeFn_add (mulLp φ hm hb f) (mulLp φ hm hb h)] with x h1 h2 h3 h4 h5
      simp only [h1,h5,Pi.add_apply,h2,h3,h4,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (c • f),mulLp_ae φ hm hb f,
        Lp.coeFn_smul c f,Lp.coeFn_smul c (mulLp φ hm hb f)] with x h1 h2 h3 h4
      simp only [h1,h4,Pi.smul_apply,h2,h3,smul_eq_mul,RingHom.id_apply]
      ring } B (mulLp_bound φ hm hb)

private lemma mulOp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulOp φ hm hb f =ᵐ[μ] fun x => φ x * f x := mulLp_ae φ hm hb f

private lemma weighted_square (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    Integrable (fun x => φ x * (f x) ^ 2) μ ∧
      ⟪mulOp φ hm hb f, f⟫_ℝ = ∫ x, φ x * (f x) ^ 2 ∂μ := by
  have he : (fun x => ⟪mulOp φ hm hb f x, f x⟫_ℝ) =ᵐ[μ]
      (fun x => φ x * (f x) ^ 2) := by
    filter_upwards [mulOp_ae φ hm hb f] with x hx
    simp only [Real.inner_apply, hx]
    ring
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (mulOp φ hm hb f) f).congr he,
    (L2.inner_def _ _).trans (integral_congr_ae he)⟩
end Multiplication

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The native scalar-curvature form is the integrable physical weighted square. -/
theorem vectorL2ScalarForm_eq_integral_physical_norm
    (g : SmoothRiemannianMetric I M) {K : ℝ}
    (hS : ∀ x : M, |metricScalarAt g x| ≤ K)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (u : TensorL2 1 0 g) :
    Integrable (fun x => metricScalarAt g x * (N u x) ^ 2)
      (riemannianVolumeMeasure I M g) ∧
    vectorL2ScalarForm g hS u u =
      ∫ x, metricScalarAt g x * (N u x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  have hm : AEStronglyMeasurable (metricScalarAt g) (riemannianVolumeMeasure I M g) :=
    (metricScalar_smooth g).continuous.aestronglyMeasurable
  have hb : ∀ x : M, ‖metricScalarAt g x‖ ≤ K := by
    simpa only [Real.norm_eq_abs] using hS
  let T := mulOp (metricScalarAt g) hm hb
  have hi (v : TensorL2 1 0 g) := weighted_square (metricScalarAt g) hm hb (N v)
  refine ⟨(hi u).1, ?_⟩
  rw [← (hi u).2]
  change vectorL2ScalarForm g hS u u = ⟪T (N u), N u⟫_ℝ
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_eq (by fun_prop) ((T.continuous.comp hN.continuous).inner hN.continuous)) ?_
  intro X
  rw [(vectorL2ScalarForm_core g hS X X).2, (hi (compactTangentTensorEquiv g X)).2]
  have hn := hcore (compactTangentTensorEquiv g X)
  simp only [compactTangentTensorEquiv_apply] at hn
  erw [reconstructVectorField_vectorCoreToTensor] at hn
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  simp only [compactTangentTensorEquiv_apply, hx]
  rw [Real.sq_sqrt (metric_inner_self_nonneg g x _)]
  rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
