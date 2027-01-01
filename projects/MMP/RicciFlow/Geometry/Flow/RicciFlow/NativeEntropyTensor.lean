/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyIncrement

/-! # The forward entropy square in the physical metric -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Squared physical norm of Hess u minus lag times Ricci plus half
the metric. All three bilinear forms act on the same tangent space. -/
def nativeEntropyCost (g : SmoothRiemannianMetric II M) (v : Sc) (h : ℝ) : M → ℝ :=
  tensorSq g (fun x => hessFun g v x - h • ricciBilinear g x +
    (1 / 2 : ℝ) • (metricFlatMap g x).toLinearMap)

/-- The two square actions imply integrability of both mixed terms
for the given probability measure. There is no density requirement. -/
def nativeEntropyTensorContract (g : SmoothRiemannianMetric II M) : Prop :=
  IsKahler g → ∀ v : Sc,
    let H := frobeniusSqGradVector g (fun y => gradFun g v y)
    let A := tensorSq g (ricciBilinear g)
    let L := ΔG g v
    let q := fun x => 2 * tensorPair g (ricciBilinear g) (hessFun g v) x
    let m : ℝ := Module.finrank ℝ E
    (∀ x, H x = tensorSq g (hessFun g v) x) ∧
    (∀ h x, 0 ≤ nativeEntropyCost g v h x ∧ nativeEntropyCost g v h x =
      H x + L x - h * q x - h * metricScalarAt g x + h ^ 2 * A x + m / 4) ∧
    ∀ ν : Measure M, IsProbabilityMeasure ν →
      Integrable H ν → Integrable A ν → Integrable (metricScalarAt g) ν →
      Integrable L ν ∧ Integrable q ν ∧ ∀ h,
        Integrable (nativeEntropyCost g v h) ν ∧
        (∫ x, nativeEntropyCost g v h x ∂ν) = (∫ x, H x ∂ν) + (∫ x, L x ∂ν) -
          h * (∫ x, q x ∂ν) - h * (∫ x, metricScalarAt g x ∂ν) + h ^ 2 * (∫ x, A x ∂ν) + m / 4

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle
open private frame_orthonormal from RicciFlow.Geometry.Operator.KahlerDirichletHessian
open private frozen_scalar from RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential

local notation "Met" => SmoothRiemannianMetric II M
local notation "Bil" => BilinearField (E := E) (M := M)

omit [SigmaCompactSpace M] in
private lemma full_norm (g : Met) (v : Sc) (x : M) :
    frobeniusSqGradVector g (fun y => gradFun g v y) x = tensorSq g (hessFun g v) x := by
  let e := smoothOrthoFrameBasis g x
  unfold frobeniusSqGradVector tensorSq tensorPair
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_self_eq_sum_sq_of_orthonormalBasis g x e (frame_orthonormal g x)]
  simp only [hessFun_eq_cov_grad g v.contMDiff, e, smoothOrthoFrameBasis_apply, pow_two]

private def metric_form (g : Met) : Bil := fun x => (metricFlatMap g x).toLinearMap

omit [SigmaCompactSpace M] [T2Space M] in
private lemma metric_contraction (g : Met) (B : Bil) (x : M) :
    tensorPair g (metric_form g) B x =
      ∑ i, B x (smoothOrthoFrameBasis g x i) (smoothOrthoFrameBasis g x i) := by
  unfold tensorPair
  simp [metric_form, metricFlatMap_apply, frame_orthonormal, -smoothOrthoFrameBasis_apply]

omit [SigmaCompactSpace M] in
private lemma metric_traces (g : Met) (v : Sc) (x : M) :
    tensorPair g (metric_form g) (hessFun g v) x = ΔG g v x ∧
    tensorPair g (metric_form g) (ricciBilinear g) x = metricScalarAt g x ∧
    tensorSq g (metric_form g) x = (Module.finrank ℝ E : ℝ) := by
  let e := smoothOrthoFrameBasis g x
  refine ⟨?_, ?_, ?_⟩
  · rw [metric_contraction]
    exact (laplacian_eq_sum_hessFun g v v.contMDiff x e (frame_orthonormal g x)).symm.trans
      (laplacian_levi_eq g v.contMDiff x)
  · rw [metric_contraction, frozen_scalar g x e (frame_orthonormal g x)]
    exact Finset.sum_congr rfl fun i _ =>
      (metricRicciAt_apply_eq_ricciTensor g x (e i) (e i)).symm
  rw [tensorSq, metric_contraction]
  simp [metric_form, metricFlatMap_apply, frame_orthonormal, -smoothOrthoFrameBasis_apply]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma bilinear_expansion (g : Met) (B R G : Bil) (h : ℝ) (x : M) :
    tensorSq g (fun y => B y - h • R y + (1 / 2 : ℝ) • G y) x =
      tensorSq g B x + tensorPair g G B x - h * (2 * tensorPair g R B x) -
      h * tensorPair g G R x + h ^ 2 * tensorSq g R x + tensorSq g G x / 4 := by
  unfold tensorSq tensorPair
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma product_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ^ 2 ≤ a * b) :
    2 * |c| ≤ a + b := by
  have he : (2 * |c|) ^ 2 ≤ (a + b) ^ 2 := by
    rw [mul_pow, sq_abs]
    linarith only [sq_nonneg (a - b), h]
  exact le_of_sq_le_sq he (add_nonneg ha hb)

omit [SigmaCompactSpace M] in
private lemma integrable_traces (g : Met) (hg : IsKahler g) (v : Sc)
    (ν : Measure M) [IsProbabilityMeasure ν]
    (hh : Integrable (frobeniusSqGradVector g (fun y => gradFun g v y)) ν)
    (ha : Integrable (tensorSq g (ricciBilinear g)) ν) :
    Integrable (ΔG g v) ν ∧
      Integrable (fun x => 2 * tensorPair g (ricciBilinear g) (hessFun g v) x) ν := by
  let m : ℝ := Module.finrank ℝ E
  have hi : Integrable (tensorSq g (hessFun g v)) ν := by
    rw [← funext (full_norm g v)]
    exact hh
  constructor
  · refine ((integrable_const m).add hi).mono'
      (Δ_g_contMDiff g v).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    obtain ⟨hl, _, hm⟩ := metric_traces g v x
    have h := product_bound (tensorSq_nonneg g (metric_form g) x)
      (tensorSq_nonneg g (hessFun g v) x) (tensorPair_sq_le g _ _ x)
    rw [hl, hm] at h
    rw [Real.norm_eq_abs]
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) one_le_two) h
  refine (ha.add hi).mono'
    (continuous_const.mul (ricci_pair_smooth g hg v).continuous).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  exact product_bound (tensorSq_nonneg g _ x) (tensorSq_nonneg g _ x) (tensorPair_sq_le g _ _ x)

omit [SigmaCompactSpace M] in
/-- The signed terms integrate separately on each good spatial
slice, so the expanded expression represents the actual cost. -/
theorem native_entropy_tensor (g : Met) : nativeEntropyTensorContract g := by
  intro hg v H A L q m
  have he (h x) : nativeEntropyCost g v h x =
      H x + L x - h * q x - h * metricScalarAt g x + h ^ 2 * A x + m / 4 := by
    obtain ⟨hl, hr, hm⟩ := metric_traces g v x
    have hq := bilinear_expansion g (hessFun g v) (ricciBilinear g) (metric_form g) h x
    rw [hl, hr, hm, ← full_norm g v x] at hq
    exact hq
  refine ⟨full_norm g v, fun h x => ⟨tensorSq_nonneg _ _ _, he h x⟩, ?_⟩
  intro ν hν hh ha hr
  obtain ⟨hl, hq⟩ := integrable_traces g hg v ν hh ha
  change Integrable L ν at hl
  change Integrable q ν at hq
  refine ⟨hl, hq, ?_⟩
  intro h
  have i₁ : Integrable (fun x => H x + L x) ν := hh.add hl
  have i₂ : Integrable (fun x => H x + L x - h * q x) ν := i₁.sub (hq.const_mul h)
  have i₃ : Integrable (fun x => H x + L x - h * q x - h * metricScalarAt g x) ν :=
    i₂.sub (hr.const_mul h)
  have i₄ : Integrable (fun x => H x + L x - h * q x - h * metricScalarAt g x + h ^ 2 * A x) ν :=
    i₃.add (ha.const_mul _)
  rw [funext (he h)]
  refine ⟨i₄.add (integrable_const _), ?_⟩
  rw [integral_add i₄ (integrable_const _), integral_add i₃ (ha.const_mul _),
    integral_sub i₂ (hr.const_mul h), integral_sub i₁ (hq.const_mul h), integral_add hh hl,
    integral_const_mul h q, integral_const_mul h (metricScalarAt g),
    integral_const_mul (h ^ 2) A, integral_const, probReal_univ, one_smul]

end DifferentialGeometry.PDE.RicciFlow
end
