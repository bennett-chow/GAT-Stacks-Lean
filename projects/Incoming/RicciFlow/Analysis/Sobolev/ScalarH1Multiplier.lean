/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.GradientProduct
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Bounded smooth multiplication on native scalar H¹

A smooth scalar with bounded value and actual metric gradient acts continuously
on the native H¹ completion. Core, scalar, gradient and supported-domain laws
refer to the existing canonical realizations.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Multiplication of genuine rank-zero compact tests by a smooth scalar. -/
def scalarH1MulCore (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (S : SmoothCcTensorH1 g 0 0) :
    SmoothCcTensorH1 g 0 0 :=
  ⟨SmoothCcTensor.ofScalar g (fun x => φ x * TensorRSField.scalar0 S.toCcTensor.toSection x)
    (hφ.mul (TensorRSField.scalar0_smooth S.toCcTensor.toSection))
    ((SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor).mul_left)⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma core_ext (g : SmoothRiemannianMetric I M)
    {S T : SmoothCcTensorH1 g 0 0}
    (h : TensorRSField.scalar0 S.toCcTensor.toSection =
      TensorRSField.scalar0 T.toCcTensor.toSection) : S = T := by
  rw [SmoothCcTensorH1.eq_ofScalar_scalar0 g S, SmoothCcTensorH1.eq_ofScalar_scalar0 g T]
  congr 2

private def coreMulLinear (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    SmoothCcTensorH1 g 0 0 →ₗ[ℝ] SmoothCcTensorH1 g 0 0 where
  toFun := scalarH1MulCore g φ hφ
  map_add' S T := by
    apply core_ext g
    simp only [scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar,
      SmoothCcTensorH1.toCcTensor_add, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add]
    ext x
    exact mul_add _ _ _
  map_smul' c S := by
    apply core_ext g
    simp only [scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar,
      SmoothCcTensorH1.toCcTensor_smul, SmoothCcTensor.toSection_smul,
      TensorRSField.scalar0_smul, RingHom.id_apply]
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_add_sq (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g.inner x (v + w) (v + w) ≤ 2 * g.inner x v v + 2 * g.inner x w w := by
  have h := metric_inner_self_nonneg g x (v - w)
  simp only [map_sub, sub_apply, map_add, add_apply] at h ⊢
  linarith

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma scalar_grad_mul (g : SmoothRiemannianMetric I M)
    {φ f : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) : gradFun g (fun y => φ y * f y) x =
      φ x • gradFun g f x + f x • gradFun g φ x :=
  DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.gradFun_mul_pointwise g
    (hφ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))

private lemma core_gradient_integrable (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    Integrable (fun x => g.inner x
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x))
      (riemannianVolumeMeasure I M g) := by
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := TensorRSField.scalar0_smooth _
  let Z := gradG g ⟨f, hf⟩
  have hc := TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor)
  intro x hx
  by_contra hxnot
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hxnot (support_gradFun_subset g f hne)
  apply hx
  change g.inner x (gradFun g f x) (gradFun g f x) = 0
  simp only [hz, map_zero]

omit [I.Boundaryless] in
private lemma core_scalar_sq_integrable (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    Integrable (fun x => (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2)
      (riemannianVolumeMeasure I M g) :=
  (memLp_two_iff_integrable_sq
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).aestronglyMeasurable).mp
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2)

private lemma core_norm_sq (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    ‖S‖ ^ 2 = (∫ x, (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2
      ∂riemannianVolumeMeasure I M g) +
    ∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
  simp only [pow_two]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_bound_sq (g : SmoothRiemannianMetric I M) {φ : M → ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) (x : M) :
    g.inner x (gradFun g φ x) (gradFun g φ x) ≤ B ^ 2 := by
  have h := sq_le_sq₀ (Real.sqrt_nonneg _) hB |>.mpr (hb x)
  rwa [Real.sq_sqrt (metric_inner_self_nonneg g x _)] at h

private lemma coreMul_bound_sq (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (S : SmoothCcTensorH1 g 0 0) :
    ‖scalarH1MulCore g φ hφ S‖ ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) * ‖S‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  let q := fun x => g.inner x (gradFun g f x) (gradFun g f x)
  have hq : Integrable q μ := core_gradient_integrable g S
  have hf : Integrable (fun x => f x ^ 2) μ := core_scalar_sq_integrable g S
  have hpt (x : M) : (φ x * f x) ^ 2 +
      g.inner x (gradFun g (fun y => φ y * f y) x)
        (gradFun g (fun y => φ y * f y) x) ≤
      2 * (A ^ 2 + B ^ 2) * (f x ^ 2 + q x) := by
    rw [scalar_grad_mul g hφ (TensorRSField.scalar0_smooth _)]
    have ht := metric_add_sq g x (φ x • gradFun g f x) (f x • gradFun g φ x)
    simp only [map_smul, smul_apply, smul_eq_mul] at ht
    have ha2 : φ x ^ 2 ≤ A ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA).mpr (ha x)
    have hb2 := grad_bound_sq g hB hb x
    have hqn := metric_inner_self_nonneg g x (gradFun g f x)
    have hm1 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (f x))
    have hm2 := mul_le_mul_of_nonneg_right ha2 hqn
    have hm3 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg (f x))
    dsimp only [q]
    nlinarith [mul_nonneg (sq_nonneg B) hqn, mul_nonneg (sq_nonneg A) (sq_nonneg (f x))]
  have hi := integral_mono
    ((core_scalar_sq_integrable g (scalarH1MulCore g φ hφ S)).add
      (core_gradient_integrable g (scalarH1MulCore g φ hφ S)))
    ((hf.add hq).const_mul (2 * (A ^ 2 + B ^ 2))) (by
      intro x
      simpa only [scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar, Pi.add_apply] using hpt x)
  simp only [Pi.add_apply] at hi
  change (∫ x, (TensorRSField.scalar0 (scalarH1MulCore g φ hφ S).toCcTensor.toSection x) ^ 2 +
    g.inner x (gradFun g (TensorRSField.scalar0 (scalarH1MulCore g φ hφ S).toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 (scalarH1MulCore g φ hφ S).toCcTensor.toSection) x) ∂μ) ≤
      ∫ x, 2 * (A ^ 2 + B ^ 2) * (f x ^ 2 + q x) ∂μ at hi
  rw [integral_const_mul, integral_add hf hq] at hi
  rw [integral_add (core_scalar_sq_integrable g _) (core_gradient_integrable g _)] at hi
  simpa only [core_norm_sq, scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar] using hi

private def coreMulContinuous (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    SmoothCcTensorH1 g 0 0 →L[ℝ] TensorH1Compl g 0 0 :=
  ((smoothToTensorH1Compl g 0 0).toLinearMap.comp (coreMulLinear g φ hφ)).mkContinuous
    (Real.sqrt (2 * (A ^ 2 + B ^ 2))) (by
      intro S
      change ‖smoothToTensorH1Compl g 0 0 (scalarH1MulCore g φ hφ S)‖ ≤ _
      rw [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact coreMul_bound_sq g φ hφ A B hA hB ha hb S)

/-- The canonical native H¹ multiplier, constructed by bounded extension of compact tests. -/
def scalarH1Mul (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 :=
  (coreMulContinuous g φ hφ A B hA hB ha hb).fromCompletion

/-- The multiplier agrees exactly with the genuine compact scalar product. -/
theorem scalarH1Mul_core (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (S : SmoothCcTensorH1 g 0 0) :
    scalarH1Mul g φ hφ A B hA hB ha hb (smoothToTensorH1Compl g 0 0 S) =
      smoothToTensorH1Compl g 0 0 (scalarH1MulCore g φ hφ S) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ S

/-- The safe quantitative H¹ bound holds for every completed element. -/
theorem scalarH1Mul_norm_sq_le (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    ‖scalarH1Mul g φ hφ A B hA hB ha hb a‖ ^ 2 ≤
      2 * (A ^ 2 + B ^ 2) * ‖a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_le ((scalarH1Mul g φ hφ A B hA hB ha hb).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))) ?_
  intro S
  change ‖scalarH1Mul g φ hφ A B hA hB ha hb (smoothToTensorH1Compl g 0 0 S)‖ ^ 2 ≤ _
  rw [scalarH1Mul_core, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe]
  exact coreMul_bound_sq g φ hφ A B hA hB ha hb S

/-- The compact-core law uniquely determines the native multiplier. -/
theorem scalarH1Mul_unique (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0)
    (hU : ∀ S, U (smoothToTensorH1Compl g 0 0 S) =
      smoothToTensorH1Compl g 0 0 (scalarH1MulCore g φ hφ S)) :
    U = scalarH1Mul g φ hφ A B hA hB ha hb := by
  ext a
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq U.continuous (scalarH1Mul g φ hφ A B hA hB ha hb).continuous) ?_
  intro S
  exact (hU S).trans (scalarH1Mul_core g φ hφ A B hA hB ha hb S).symm

omit [I.Boundaryless] in
private lemma mul_memLp (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A)
    {u : M → ℝ} (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun x => φ x * u x) 2 (riemannianVolumeMeasure I M g) :=
  (memLp_top_of_bound hφ.continuous.aestronglyMeasurable A
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (ha x))).fun_mul hu

private def scalarLpMul (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) := by
  let F := fun u : Lp ℝ 2 (riemannianVolumeMeasure I M g) =>
    (mul_memLp g φ hφ A ha (Lp.memLp u)).toLp (fun x => φ x * u x)
  let T : Lp ℝ 2 (riemannianVolumeMeasure I M g) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(mul_memLp g φ hφ A ha (Lp.memLp (u + v))).coeFn_toLp,
          (mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp,
          (mul_memLp g φ hφ A ha (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)] with x hx hu hv huv hF
        rw [hF]
        dsimp only [Pi.add_apply, F]
        rw [hx, hu, hv, huv]
        simp only [Pi.add_apply]
        exact mul_add _ _ _
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(mul_memLp g φ hφ A ha (Lp.memLp (c • u))).coeFn_toLp,
          (mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)] with x hx hu hcu hF
        rw [hF]
        dsimp only [Pi.smul_apply, F]
        rw [hx, hu, hcu]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  exact T.mkContinuous A (fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp] with x hx
    change ‖F u x‖ ≤ A * ‖u x‖
    rw [hx, norm_mul, Real.norm_eq_abs (φ x)]
    exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))

/-- The scalar realization is multiplication of the actual raw scalar class. -/
theorem scalarH1Mul_scalar (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    ∃ hp : MemLp (fun x => φ x * scalarH1ToL2 g a x) 2 (riemannianVolumeMeasure I M g),
      scalarH1ToL2 g (scalarH1Mul g φ hφ A B hA hB ha hb a) =
        hp.toLp (fun x => φ x * scalarH1ToL2 g a x) := by
  refine ⟨mul_memLp g φ hφ A ha (Lp.memLp (scalarH1ToL2 g a)), ?_⟩
  change scalarH1ToL2 g (scalarH1Mul g φ hφ A B hA hB ha hb a) =
    scalarLpMul g φ hφ A ha (scalarH1ToL2 g a)
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq ((scalarH1ToL2 g).continuous.comp (scalarH1Mul g φ hφ A B hA hB ha hb).continuous)
      ((scalarLpMul g φ hφ A ha).continuous.comp (scalarH1ToL2 g).continuous)) ?_
  intro S
  change scalarH1ToL2 g (scalarH1Mul g φ hφ A B hA hB ha hb
    (smoothToTensorH1Compl g 0 0 S)) = _
  rw [scalarH1Mul_core, scalarH1ToL2_smoothToTensorH1Compl]
  apply Lp.ext
  filter_upwards [
    (SmoothCcTensor.memLp_scalar0 g (scalarH1MulCore g φ hφ S).toCcTensor 2).coeFn_toLp,
    (mul_memLp g φ hφ A ha
      (Lp.memLp (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S)))).coeFn_toLp,
    (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp] with x hx hy hz
  change _ = (mul_memLp g φ hφ A ha
    (Lp.memLp (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S)))).toLp
      (fun y => φ y * scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) y) x
  rw [hx, hy]
  simp only [scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar,
    scalarH1ToL2_smoothToTensorH1Compl, hz]

/-- Compact support inside a set sends all native H¹ elements to its existing relative domain. -/
theorem scalarH1Mul_mem_relative (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (D : Set M) (hD : tsupport φ ⊆ D) (a : TensorH1Compl g 0 0) :
    scalarH1Mul g φ hφ A B hA hB ha hb a ∈ scalarRelativeFormDomain g D := by
  refine UniformSpace.Completion.induction_on a
    ((isClosed_scalarRelativeFormDomain g D).preimage
      (scalarH1Mul g φ hφ A B hA hB ha hb).continuous) ?_
  intro S
  change scalarH1Mul g φ hφ A B hA hB ha hb (smoothToTensorH1Compl g 0 0 S) ∈ _
  rw [scalarH1Mul_core]
  apply Submodule.le_topologicalClosure (Submodule.span ℝ (scalarRelativeCore g D))
  apply Submodule.subset_span
  refine ⟨scalarH1MulCore g φ hφ S, ?_, rfl⟩
  simpa only [scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar] using
    (tsupport_mul_subset_left (f := φ)
      (g := TensorRSField.scalar0 S.toCcTensor.toSection)).trans hD

/-- The actual scalar multiplication law also uniquely determines the multiplier. -/
theorem scalarH1Mul_unique_of_scalar (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0)
    (hU : ∀ a, (fun x => scalarH1ToL2 g (U a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => φ x * scalarH1ToL2 g a x)) :
    U = scalarH1Mul g φ hφ A B hA hB ha hb := by
  ext a
  apply scalarH1ToL2_injective g
  obtain ⟨hp, h⟩ := scalarH1Mul_scalar g φ hφ A B hA hB ha hb a
  rw [h]
  exact Lp.ext ((hU a).trans hp.coeFn_toLp.symm)

/-- Changing valid numerical bounds does not change the canonical operator. -/
theorem scalarH1Mul_bounds_independent (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B A' B' : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (ha' : ∀ x, |φ x| ≤ A')
    (hb' : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B') :
    scalarH1Mul g φ hφ A B hA hB ha hb = scalarH1Mul g φ hφ A' B' hA' hB' ha' hb' :=
  scalarH1Mul_unique g φ hφ A' B' hA' hB' ha' hb' _
    (scalarH1Mul_core g φ hφ A B hA hB ha hb)

omit [SigmaCompactSpace M] in
/-- Every compact smooth multiplier has finite global value and physical-gradient bounds. -/
theorem exists_scalarH1Mul_bounds_of_compactSupport (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ x, |φ x| ≤ A) ∧
      (∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hφ.continuous
  let Z := gradG g ⟨φ, hφ⟩
  have hZ := hasCompactSupport_grad_g g ⟨φ, hφ⟩ hc
  have hcont := Real.continuous_sqrt.comp
    (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
  have hcomp : HasCompactSupport (fun x => Real.sqrt (g.inner x (Z x) (Z x))) := by
    apply hZ.mono
    intro x hx hz
    apply hx
    have hh : Z x = (0 : TangentSpace I x) := hz
    simp only [hh, map_zero, Real.sqrt_zero]
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuous hcont
  refine ⟨max A 0, max B 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x
    have hx : |φ x| ≤ A := by simpa only [Real.norm_eq_abs] using hA x
    exact hx.trans (le_max_left _ _)
  · intro x
    have hx := hB x
    change ‖Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x))‖ ≤ B at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    exact hx.trans (le_max_left _ _)

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma ae_zero_of_vanishing_domination {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) (q : ℕ → X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hq : ∀ n x, 0 ≤ q n x)
    (hi : ∀ n, Integrable (q n) μ)
    (hle : ∀ n x, f x ≤ q n x)
    (hlim : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0)) : f =ᵐ[μ] 0 := by
  let h : X → ℝ≥0∞ := fun x => ⨅ n, ENNReal.ofReal (q n x)
  have hm : AEMeasurable h μ := AEMeasurable.iInf
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aestronglyMeasurable.aemeasurable)
  have ht : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (q n x) ∂μ) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (q n x) ∂μ) =
        ENNReal.ofReal (∫ x, q n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hq n))).symm
    simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  have hz : (∫⁻ x, h x ∂μ) = 0 := le_antisymm
    (ge_of_tendsto' ht (fun n => lintegral_mono (fun x => iInf_le _ n))) bot_le
  have ha := (lintegral_eq_zero_iff' hm).mp hz
  filter_upwards [ha] with x hx
  have hb : ENNReal.ofReal (f x) ≤ h x :=
    le_iInf (fun n => ENNReal.ofReal_le_ofReal (hle n x))
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm (hb.trans hx.le) bot_le)) (hf x)

/-- Both physical product-rule energy terms are integrable. -/
theorem scalarH1Mul_energy_terms (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    Integrable (fun x => φ x ^ 2 * g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => (scalarH1ToL2 g a x) ^ 2 *
      g.inner x (gradFun g φ x) (gradFun g φ x)) (riemannianVolumeMeasure I M g) := by
  constructor
  · apply (scalarGlobalGradient_energy g a).1.bdd_mul (c := A ^ 2)
      (hφ.continuous.pow 2).aestronglyMeasurable
    filter_upwards with x
    change ‖φ x ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA).mpr (ha x)
  · have hu := (memLp_two_iff_integrable_sq (Lp.memLp (scalarH1ToL2 g a)).aestronglyMeasurable).mp
      (Lp.memLp (scalarH1ToL2 g a))
    apply hu.mul_bdd (c := B ^ 2)
      (TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨φ, hφ⟩)
        (gradG g ⟨φ, hφ⟩)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x _)]
    exact grad_bound_sq g hB hb x

/-- The canonical global gradient obeys the physical product rule for every native H¹ element. -/
theorem scalarH1Mul_gradient (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1Mul g φ hφ A B hA hB ha hb a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
    (fun x => (φ x • scalarGlobalGradient g a x + scalarH1ToL2 g a x • gradFun g φ x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let T := scalarH1Mul g φ hφ A B hA hB ha hb
  obtain ⟨S, hS, hI, hL, _⟩ := exists_core_sequence_scalarGlobalGradient_tendsto g a
  let f := fun n => TensorRSField.scalar0 (S n).toCcTensor.toSection
  let u := fun x => scalarH1ToL2 g a x
  let G := scalarGlobalGradient g a
  let G' := scalarGlobalGradient g (T a)
  let V := fun x => φ x • G x + u x • gradFun g φ x
  let P := fun n => scalarH1MulCore g φ hφ (S n)
  have hP : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (P n)) atTop (𝓝 (T a)) := by
    simpa only [Function.comp_def, T, P, scalarH1Mul_core] using T.continuous.tendsto a |>.comp hS
  have hp := scalarGlobalGradient_core_tendsto g (T a) P hP
  let e := fun n x => g.inner x (gradFun g (f n) x - G x) (gradFun g (f n) x - G x)
  let e' := fun n x => g.inner x (gradFun g (fun y => φ y * f n y) x - G' x)
    (gradFun g (fun y => φ y * f n y) x - G' x)
  have hie n : Integrable (e n) μ := (hI n).1
  have hi' n : Integrable (e' n) μ := by
    simpa only [P, scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar] using (hp.1 n).1
  have hl' : Tendsto (fun n => ∫ x, e' n x ∂μ) atTop (𝓝 0) := by
    simpa only [P, scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar] using hp.2.1
  have hfn n : MemLp (f n) 2 μ := SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2
  have hu : MemLp u 2 μ := Lp.memLp (scalarH1ToL2 g a)
  have hd n : Integrable (fun x => (f n x - u x) ^ 2) μ :=
    (memLp_two_iff_integrable_sq ((hfn n).sub hu).aestronglyMeasurable).mp ((hfn n).sub hu)
  have hdn n : ‖scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)) - scalarH1ToL2 g a‖ ^ 2 =
      ∫ x, (f n x - u x) ^ 2 ∂μ := by
    rw [scalarH1ToL2_smoothToTensorH1Compl, ← Lp.toLp_coeFn (scalarH1ToL2 g a) hu,
      ← MemLp.toLp_sub, raw_norm_sq]
    rfl
  have hdl : Tendsto (fun n => ∫ x, (f n x - u x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have ht := ((scalarH1ToL2 g).continuous.tendsto a |>.comp hS).sub_const (scalarH1ToL2 g a)
    simpa only [Function.comp_def, sub_self, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), hdn] using ht.norm.pow 2
  let q := fun n x => 2 * e' n x + 4 * A ^ 2 * e n x + 4 * B ^ 2 * (f n x - u x) ^ 2
  have hqi n : Integrable (q n) μ :=
    ((hi' n).const_mul 2 |>.add ((hie n).const_mul (4 * A ^ 2))).add
      ((hd n).const_mul (4 * B ^ 2))
  have hqn n x : 0 ≤ q n x := by
    have he := metric_inner_self_nonneg g x (gradFun g (f n) x - G x)
    have he' := metric_inner_self_nonneg g x (gradFun g (fun y => φ y * f n y) x - G' x)
    dsimp only [q, e, e']
    positivity
  have hqint (n : ℕ) : (∫ x, q n x ∂μ) =
      2 * (∫ x, e' n x ∂μ) + 4 * A ^ 2 * (∫ x, e n x ∂μ) +
        4 * B ^ 2 * (∫ x, (f n x - u x) ^ 2 ∂μ) := by
    dsimp only [q]
    have hs := integral_add (((hi' n).const_mul 2).add ((hie n).const_mul (4 * A ^ 2)))
      ((hd n).const_mul (4 * B ^ 2))
    dsimp only [Pi.add_apply] at hs
    rw [hs, integral_add ((hi' n).const_mul 2) ((hie n).const_mul (4 * A ^ 2))]
    simp only [integral_const_mul]
  have hql : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
    have ht := ((hl'.const_mul 2).add (hL.const_mul (4 * A ^ 2))).add
      (hdl.const_mul (4 * B ^ 2))
    simpa only [hqint, mul_zero, add_zero] using ht
  have hz := ae_zero_of_vanishing_domination
    (fun x => g.inner x (G' x - V x) (G' x - V x)) q
    (fun x => metric_inner_self_nonneg g x _) hqn hqi (fun n x => ?_) hql
  · filter_upwards [hz] with x hx
    have heq : G' x - V x = 0 := by
      by_contra hn
      exact (g.pos x _ hn).ne' hx
    exact sub_eq_zero.mp heq
  · have ht := metric_add_sq g x
      (G' x - gradFun g (fun y => φ y * f n y) x)
      (φ x • (gradFun g (f n) x - G x) + (f n x - u x) • gradFun g φ x)
    have hs := metric_add_sq g x (φ x • (gradFun g (f n) x - G x))
      ((f n x - u x) • gradFun g φ x)
    have heq : G' x - gradFun g (fun y => φ y * f n y) x +
        (φ x • (gradFun g (f n) x - G x) + (f n x - u x) • gradFun g φ x) = G' x - V x := by
      rw [scalar_grad_mul g hφ (TensorRSField.scalar0_smooth _)]
      dsimp only [V]
      module
    rw [heq] at ht
    have hrev : g.inner x (G' x - gradFun g (fun y => φ y * f n y) x)
        (G' x - gradFun g (fun y => φ y * f n y) x) = e' n x := by
      dsimp only [e']
      simp only [map_sub, sub_apply]
      ring
    rw [hrev] at ht
    simp only [map_smul, smul_apply, smul_eq_mul] at hs
    have ha2 : φ x ^ 2 ≤ A ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hA).mpr (ha x)
    have hb2 := grad_bound_sq g hB hb x
    have hm := mul_le_mul_of_nonneg_right ha2
      (metric_inner_self_nonneg g x (gradFun g (f n) x - G x))
    have hm' := mul_le_mul_of_nonneg_left hb2 (sq_nonneg (f n x - u x))
    dsimp only [q, e]
    nlinarith

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
