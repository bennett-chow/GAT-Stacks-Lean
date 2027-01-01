/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCoreDensity
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.GradientProduct
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Bounded smooth multipliers on native vector L² and H¹

Value bounds define the vector L² multiplier; physical gradient bounds define
its scalar contraction. Their combination gives the native vector H¹ multiplier.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

section Fiber
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma rankOne_inner (D : MetricFiberData V) (f : V →ₗ[ℝ] ℝ) (z u : V)
    (hf : ∀ v, f v = D.inner z v) :
    (MetricFiberData.hom D D).inner (f.smulRight u) (f.smulRight u) =
      D.inner z z * D.inner u u := by
  classical
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  let b := stdOrthonormalBasis ℝ V
  rw [MetricFiberData.hom_inner, MetricFiberData.metric_adjoint_eq_adjoint,
    MetricFiberData.trace_adjoint_comp_eq_sum_inner]
  simp only [LinearMap.smulRight_apply, real_inner_smul_left, real_inner_smul_right]
  simp_rw [hf, ← D.toCore_inner]
  have hs := b.sum_sq_norm_inner_left z
  simp only [Real.norm_eq_abs, sq_abs, b] at hs
  simp_rw [real_inner_comm z]
  simp only [← mul_assoc, ← pow_two, ← Finset.sum_mul]
  rw [hs, ← real_inner_self_eq_norm_sq]

private lemma metric_add_bound (D : MetricFiberData V) (u v : V) :
    D.inner (u + v) (u + v) ≤ 2 * (D.inner u u + D.inner v v) := by
  have hp := D.inner_nonneg (u - v)
  have hc := D.inner_comm u v
  simp only [MetricFiberData.inner, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at *
  nlinarith
end Fiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Multiplication of actual compact smooth tangent fields by a smooth scalar. -/
def compactTangentMul (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) →ₗ[ℝ]
      compactlySupportedSmoothTangentSections (I := I) (M := M) where
  toFun U := ⟨⟨fun x => φ x • U.val x, hφ.smul_section U.val.contMDiff⟩,
    U.property.smul_left⟩
  map_add' U V := by ext x; exact smul_add _ _ _
  map_smul' r U := by ext x; exact smul_comm _ _ _

private abbrev mass (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :=
  g.inner x (U.val x) (V.val x)

private abbrev energy (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :=
  (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun U.val x).toLinearMap ((LeviCivita g).toFun V.val x).toLinearMap

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The physical Levi-Civita product rule on the actual compact vector core. -/
theorem compactTangentMul_covariant (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :
    (LeviCivita g).toFun (compactTangentMul φ hφ U).val x =
      (mvfderiv I φ x).smulRight (U.val x) + φ x • (LeviCivita g).toFun U.val x := by
  have h := (LeviCivita g).isCovariantDerivativeOnUniv.leibniz (x := x)
    (U.val.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt
    (hφ.mdifferentiable (by norm_num)).mdifferentiableAt
  exact h.trans (add_comm _ _)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The Hom-metric norm of the product-rule rank-one term has coefficient one. -/
theorem compactTangentMul_rankOne_inner (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) (x : M) :
    (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
      ((mvfderiv I φ x).smulRight (U.val x)).toLinearMap
      ((mvfderiv I φ x).smulRight (U.val x)).toLinearMap =
      g.inner x (gradFun g φ x) (gradFun g φ x) * g.inner x (U.val x) (U.val x) := by
  apply rankOne_inner (tangentMetricData g x).metric
  intro v
  exact (inner_gradFun g φ x v).symm

omit [I.Boundaryless] in
private lemma core_l2_norm (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖compactTangentTensorEquiv g U‖ ^ 2 = ∫ x, mass g U U x ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq]
  have he := inner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  simpa only [UniformSpace.Completion.inner_coe, compactTangentTensorEquiv_apply, mass,
    Submodule.coe_subtype] using he

private lemma core_h1_norm (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖(⟨compactTangentTensorEquiv g U⟩ : SmoothCcTensorH1 g 1 0)‖ ^ 2 =
      (∫ x, mass g U U x ∂riemannianVolumeMeasure I M g) +
        ∫ x, energy g U U x ∂riemannianVolumeMeasure I M g := by
  have he := inner_vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U U
  simpa only [smoothToTensorH1Compl_apply, UniformSpace.Completion.inner_coe,
    real_inner_self_eq_norm_sq, vectorCoreToTensorH1, compactTangentTensorEquiv_apply,
    mass, energy, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk] using he

omit [I.Boundaryless] in
private lemma integrable_mass (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (mass g U V) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V

private lemma integrable_energy (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (energy g U V) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V


omit [I.Boundaryless] in
private lemma core_l2_mul_bound (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖compactTangentTensorEquiv g (compactTangentMul φ hφ U)‖ ^ 2 ≤
      A ^ 2 * ‖compactTangentTensorEquiv g U‖ ^ 2 := by
  rw [core_l2_norm, core_l2_norm, ← integral_const_mul]
  apply integral_mono (integrable_mass g _ _) ((integrable_mass g U U).const_mul _)
  intro x
  have hsq : φ x ^ 2 ≤ A ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (φ x)) hA).mpr (ha x)
  have hm : 0 ≤ mass g U U x := (tangentMetricData g x).metric.inner_nonneg _
  change g.inner x (φ x • U.val x) (φ x • U.val x) ≤ _
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hsq hm]

private lemma core_h1_mul_bound (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖(⟨compactTangentTensorEquiv g (compactTangentMul φ hφ U)⟩ : SmoothCcTensorH1 g 1 0)‖ ^ 2 ≤
      2 * (A ^ 2 + B ^ 2) * ‖(⟨compactTangentTensorEquiv g U⟩ : SmoothCcTensorH1 g 1 0)‖ ^ 2 := by
  rw [core_h1_norm, core_h1_norm]
  have hi (x : M) : energy g (compactTangentMul φ hφ U) (compactTangentMul φ hφ U) x ≤
      2 * (B ^ 2 * mass g U U x + A ^ 2 * energy g U U x) := by
    have hp := metric_add_bound
      (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric)
      ((mvfderiv I φ x).smulRight (U.val x)).toLinearMap
      (φ x • ((LeviCivita g).toFun U.val x).toLinearMap)
    have hn : 0 ≤ g.inner x (gradFun g φ x) (gradFun g φ x) :=
      (tangentMetricData g x).metric.inner_nonneg _
    have hsq := Real.sq_sqrt hn
    have hbound : g.inner x (gradFun g φ x) (gradFun g φ x) ≤ B ^ 2 := by
      nlinarith [hb x, Real.sqrt_nonneg (g.inner x (gradFun g φ x) (gradFun g φ x))]
    have hval : φ x ^ 2 ≤ A ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (φ x)) hA).mpr (ha x)
    have hm := (tangentMetricData g x).metric.inner_nonneg (U.val x)
    change 0 ≤ g.inner x (U.val x) (U.val x) at hm
    have he := (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner_nonneg ((LeviCivita g).toFun U.val x).toLinearMap
    dsimp [energy]
    rw [compactTangentMul_covariant]
    change _ ≤ _
    rw [compactTangentMul_rankOne_inner] at hp
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
    dsimp [mass, energy]
    simp only [MetricFiberData.inner] at *
    nlinarith [mul_le_mul_of_nonneg_right hbound hm,
      mul_le_mul_of_nonneg_right hval he]
  have hmass := core_l2_mul_bound g φ hφ hA ha U
  rw [core_l2_norm, core_l2_norm] at hmass
  have he := integral_mono (integrable_energy g _ _)
    ((((integrable_mass g U U).const_mul (B ^ 2)).add
      ((integrable_energy g U U).const_mul (A ^ 2))).const_mul 2) hi
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_add ((integrable_mass g U U).const_mul _)
    ((integrable_energy g U U).const_mul _), integral_const_mul, integral_const_mul] at he
  have hm0 : 0 ≤ ∫ x, mass g U U x ∂riemannianVolumeMeasure I M g :=
    integral_nonneg (fun x => (tangentMetricData g x).metric.inner_nonneg (U.val x))
  have he0 : 0 ≤ ∫ x, energy g U U x ∂riemannianVolumeMeasure I M g :=
    integral_nonneg (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
    (tangentMetricData g x).metric).inner_nonneg ((LeviCivita g).toFun U.val x).toLinearMap)
  nlinarith [mul_nonneg (sq_nonneg A) hm0, mul_nonneg (sq_nonneg B) he0]


/-- The actual compact scalar contraction belongs to physical scalar L². -/
theorem memLp_compactTangent_contraction (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    MemLp (fun x => g.inner x (gradFun g φ x) (U.val x)) 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hcont := TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨φ, hφ⟩) U.val
  apply hcont.memLp_of_hasCompactSupport
  apply (compactlySupportedSmoothTangentSections_support U).mono
  intro x hx hz
  apply hx
  change g.inner x (gradFun g φ x) (U.val x) = 0
  exact (congrArg (g.inner x (gradFun g φ x))
    (show U.val x = (0 : TangentSpace I x) from hz)).trans (map_zero _)

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma contraction_bound (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ‖(memLp_compactTangent_contraction g φ hφ U).toLp
      (fun x => g.inner x (gradFun g φ x) (U.val x))‖ ^ 2 ≤
      B ^ 2 * ‖compactTangentTensorEquiv g U‖ ^ 2 := by
  rw [raw_norm_sq, core_l2_norm, ← integral_const_mul]
  apply integral_mono ((memLp_compactTangent_contraction g φ hφ U).integrable_sq)
    ((integrable_mass g U U).const_mul _)
  intro x
  have hn : 0 ≤ g.inner x (gradFun g φ x) (gradFun g φ x) :=
    (tangentMetricData g x).metric.inner_nonneg _
  have hsq := Real.sq_sqrt hn
  have hbound : g.inner x (gradFun g φ x) (gradFun g φ x) ≤ B ^ 2 := by
    nlinarith [hb x, Real.sqrt_nonneg (g.inner x (gradFun g φ x) (gradFun g φ x))]
  exact (DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.g_inner_cauchy_schwarz_sq
    g x _ _).trans (mul_le_mul_of_nonneg_right hbound
      ((tangentMetricData g x).metric.inner_nonneg _))

private def coreL2Linear (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    SmoothCcTensor g 1 0 →ₗ[ℝ] SmoothCcTensor g 1 0 :=
  (compactTangentTensorEquiv g).toLinearMap.comp ((compactTangentMul φ hφ).comp
    (compactTangentTensorEquiv g).symm.toLinearMap)

private def coreH1Linear (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    SmoothCcTensorH1 g 1 0 →ₗ[ℝ] SmoothCcTensorH1 g 1 0 where
  toFun S := ⟨coreL2Linear g φ hφ S.toCcTensor⟩
  map_add' S T := by apply SmoothCcTensorH1.ext; exact (coreL2Linear g φ hφ).map_add _ _
  map_smul' r S := by apply SmoothCcTensorH1.ext; exact (coreL2Linear g φ hφ).map_smul _ _

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma coreL2Linear_tangent (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    coreL2Linear g φ hφ (compactTangentTensorEquiv g U) =
      compactTangentTensorEquiv g (compactTangentMul φ hφ U) := by
  simp only [coreL2Linear, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private def coreContractionLinear (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun U := (memLp_compactTangent_contraction g φ hφ U).toLp _
  map_add' U V := by
    apply Lp.ext
    filter_upwards [(memLp_compactTangent_contraction g φ hφ (U + V)).coeFn_toLp,
      (memLp_compactTangent_contraction g φ hφ U).coeFn_toLp,
      (memLp_compactTangent_contraction g φ hφ V).coeFn_toLp,
      Lp.coeFn_add ((memLp_compactTangent_contraction g φ hφ U).toLp _)
        ((memLp_compactTangent_contraction g φ hφ V).toLp _)] with x huv hu hv ha
    rw [huv, ha]
    simp only [Pi.add_apply, hu, hv]
    exact map_add _ _ _
  map_smul' r U := by
    apply Lp.ext
    filter_upwards [(memLp_compactTangent_contraction g φ hφ (r • U)).coeFn_toLp,
      (memLp_compactTangent_contraction g φ hφ U).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_compactTangent_contraction g φ hφ U).toLp _)] with x hr hu hs
    simp only [RingHom.id_apply]
    rw [hr, hs]
    simp only [Pi.smul_apply, hu]
    exact map_smul _ _ _

private def coreL2Continuous (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ)
    (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) :
    SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g :=
  ((UniformSpace.Completion.toComplL : SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g).toLinearMap.comp
    (coreL2Linear g φ hφ)).mkContinuous A (by
      intro S
      obtain ⟨U, rfl⟩ := (compactTangentTensorEquiv g).surjective S
      change ‖(coreL2Linear g φ hφ _ : TensorL2 1 0 g)‖ ≤ _
      rw [coreL2Linear_tangent, UniformSpace.Completion.norm_coe]
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp
      rw [mul_pow]
      exact core_l2_mul_bound g φ hφ hA ha U)

private def coreH1Continuous (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    SmoothCcTensorH1 g 1 0 →L[ℝ] TensorH1Compl g 1 0 :=
  ((smoothToTensorH1Compl g 1 0).toLinearMap.comp (coreH1Linear g φ hφ)).mkContinuous
    (Real.sqrt (2 * (A ^ 2 + B ^ 2))) (by
      intro S
      obtain ⟨U, hU⟩ := (compactTangentTensorEquiv g).surjective S.toCcTensor
      have hS : S = ⟨compactTangentTensorEquiv g U⟩ := SmoothCcTensorH1.ext hU.symm
      subst S
      change ‖smoothToTensorH1Compl g 1 0 ⟨coreL2Linear g φ hφ _⟩‖ ≤ _
      rw [coreL2Linear_tangent, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact core_h1_mul_bound g φ hφ hA hB ha hb U)

private def coreContractionContinuous (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    SmoothCcTensor g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  ((coreContractionLinear g φ hφ).comp (compactTangentTensorEquiv g).symm.toLinearMap).mkContinuous
    B (by
      intro S
      obtain ⟨U, rfl⟩ := (compactTangentTensorEquiv g).surjective S
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
      rw [mul_pow]
      exact contraction_bound g φ hφ hB hb U)

/-- Value-bounded smooth multiplication on the existing native vector L² space. -/
def vectorL2Mul (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g := (coreL2Continuous g φ hφ A hA ha).fromCompletion

/-- Smooth multiplication on native vector H¹, using value and physical gradient bounds. -/
def vectorH1Mul (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0 :=
  (coreH1Continuous g φ hφ A B hA hB ha hb).fromCompletion

/-- Genuine scalar L² contraction by the physical gradient of a smooth multiplier. -/
def vectorL2GradientContraction (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    TensorL2 1 0 g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (coreContractionContinuous g φ hφ B hB hb).fromCompletion


omit [I.Boundaryless] in
/-- Literal compact-core action of the native L² multiplier. -/
theorem vectorL2Mul_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorL2Mul g φ hφ A hA ha (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
      (compactTangentTensorEquiv g (compactTangentMul φ hφ U) : TensorL2 1 0 g) := by
  rw [vectorL2Mul, ContinuousLinearMap.fromCompletion_apply_coe]
  change (coreL2Linear g φ hφ _ : TensorL2 1 0 g) = _
  rw [coreL2Linear_tangent]

/-- Literal compact-core action of the native H¹ multiplier. -/
theorem vectorH1Mul_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorH1Mul g φ hφ A B hA hB ha hb
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) =
      smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (compactTangentMul φ hφ U)⟩ := by
  rw [vectorH1Mul, smoothToTensorH1Compl_apply, ContinuousLinearMap.fromCompletion_apply_coe]
  change smoothToTensorH1Compl g 1 0 ⟨coreL2Linear g φ hφ _⟩ = _
  rw [coreL2Linear_tangent]

/-- The bounded contraction agrees with the actual physical scalar pairing on core fields. -/
theorem vectorL2GradientContraction_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    vectorL2GradientContraction g φ hφ B hB hb
      (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
      (memLp_compactTangent_contraction g φ hφ U).toLp
        (fun x => g.inner x (gradFun g φ x) (U.val x)) := by
  rw [vectorL2GradientContraction, ContinuousLinearMap.fromCompletion_apply_coe]
  change coreContractionLinear g φ hφ ((compactTangentTensorEquiv g).symm
    (compactTangentTensorEquiv g U)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

omit [I.Boundaryless] in
/-- The native L² multiplier obeys the value bound on every completed element. -/
theorem vectorL2Mul_bound (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (u : TensorL2 1 0 g) : ‖vectorL2Mul g φ hφ A hA ha u‖ ≤ A * ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (vectorL2Mul g φ hφ A hA ha).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro S
  obtain ⟨U, rfl⟩ := (compactTangentTensorEquiv g).surjective S
  rw [vectorL2Mul_core, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp
  rw [mul_pow]
  exact core_l2_mul_bound g φ hφ hA ha U

/-- The physical gradient bound controls the scalar contraction on the whole vector L² space. -/
theorem vectorL2GradientContraction_bound (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (u : TensorL2 1 0 g) : ‖vectorL2GradientContraction g φ hφ B hB hb u‖ ≤ B * ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (vectorL2GradientContraction g φ hφ B hB hb).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro S
  obtain ⟨U, rfl⟩ := (compactTangentTensorEquiv g).surjective S
  rw [vectorL2GradientContraction_core, UniformSpace.Completion.norm_coe]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow]
  exact contraction_bound g φ hφ hB hb U

/-- The H¹ multiplier has the safe physical mass-plus-energy bound. -/
theorem vectorH1Mul_bound_sq (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 1 0) :
    ‖vectorH1Mul g φ hφ A B hA hB ha hb a‖ ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) * ‖a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_le ((vectorH1Mul g φ hφ A B hA hB ha hb).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))) ?_
  intro S
  obtain ⟨U, rfl⟩ := vectorCoreToTensorH1_compactTangent_surjective g S
  rw [← smoothToTensorH1Compl_apply]
  change ‖vectorH1Mul g φ hφ A B hA hB ha hb
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)‖ ^ 2 ≤ _
  rw [vectorH1Mul_core, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
  exact core_h1_mul_bound g φ hφ hA hB ha hb U

omit [I.Boundaryless] in
/-- Operator norm bound for value-bounded native vector multiplication. -/
theorem vectorL2Mul_opNorm (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) :
    ‖vectorL2Mul g φ hφ A hA ha‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound _ hA (vectorL2Mul_bound g φ hφ A hA ha)

/-- Operator norm bound for the genuine physical gradient contraction. -/
theorem vectorL2GradientContraction_opNorm (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    ‖vectorL2GradientContraction g φ hφ B hB hb‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB (vectorL2GradientContraction_bound g φ hφ B hB hb)

/-- Operator norm bound for multiplication on the actual H¹ completion. -/
theorem vectorH1Mul_opNorm (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    ‖vectorH1Mul g φ hφ A B hA hB ha hb‖ ≤ Real.sqrt (2 * (A ^ 2 + B ^ 2)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro a
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact vectorH1Mul_bound_sq g φ hφ A B hA hB ha hb a


omit [I.Boundaryless] in
/-- Compact tangent core values uniquely determine the vector L² multiplier. -/
theorem vectorL2Mul_unique (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (T : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 g)
    (hT : ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
      T (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
        (compactTangentTensorEquiv g (compactTangentMul φ hφ U) : TensorL2 1 0 g)) :
    T = vectorL2Mul g φ hφ A hA ha := by
  apply ContinuousLinearMap.ext
  exact congrFun ((denseRange_compactTangentTensorL2 g).equalizer T.continuous
    (vectorL2Mul g φ hφ A hA ha).continuous
    (funext fun U => (hT U).trans (vectorL2Mul_core g φ hφ A hA ha U).symm))

/-- Compact tangent core values uniquely determine the vector H¹ multiplier. -/
theorem vectorH1Mul_unique (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (T : TensorH1Compl g 1 0 →L[ℝ] TensorH1Compl g 1 0)
    (hT : ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
      T (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) =
        smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (compactTangentMul φ hφ U)⟩) :
    T = vectorH1Mul g φ hφ A B hA hB ha hb := by
  apply ContinuousLinearMap.ext
  exact congrFun ((denseRange_compactTangentTensorH1 g).equalizer T.continuous
    (vectorH1Mul g φ hφ A B hA hB ha hb).continuous
    (funext fun U => (hT U).trans (vectorH1Mul_core g φ hφ A B hA hB ha hb U).symm))

/-- Actual scalar pairings on the dense vector core uniquely specify the contraction. -/
theorem vectorL2GradientContraction_unique (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (T : TensorL2 1 0 g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hT : ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
      T (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
        (memLp_compactTangent_contraction g φ hφ U).toLp
          (fun x => g.inner x (gradFun g φ x) (U.val x))) :
    T = vectorL2GradientContraction g φ hφ B hB hb := by
  apply ContinuousLinearMap.ext
  exact congrFun ((denseRange_compactTangentTensorL2 g).equalizer T.continuous
    (vectorL2GradientContraction g φ hφ B hB hb).continuous
    (funext fun U => (hT U).trans (vectorL2GradientContraction_core g φ hφ B hB hb U).symm))

/-- Multiplication commutes with the existing native H¹-to-L² projection. -/
theorem vectorH1Mul_toL2 (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    (TensorH1ComplToTensorL2 g 1 0).comp (vectorH1Mul g φ hφ A B hA hB ha hb) =
      (vectorL2Mul g φ hφ A hA ha).comp (TensorH1ComplToTensorL2 g 1 0) := by
  apply ContinuousLinearMap.ext
  apply congrFun ((denseRange_compactTangentTensorH1 g).equalizer
    ((TensorH1ComplToTensorL2 g 1 0).comp (vectorH1Mul g φ hφ A B hA hB ha hb)).continuous
    ((vectorL2Mul g φ hφ A hA ha).comp (TensorH1ComplToTensorL2 g 1 0)).continuous ?_)
  funext U
  change TensorH1ComplToTensorL2 g 1 0
    (vectorH1Mul g φ hφ A B hA hB ha hb
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) = _
  rw [vectorH1Mul_core, TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  change _ = vectorL2Mul g φ hφ A hA ha
    (TensorH1ComplToTensorL2 g 1 0 (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, vectorL2Mul_core]

omit [I.Boundaryless] in
/-- The vector L² multiplier is independent of the valid numerical value bound. -/
theorem vectorL2Mul_bounds_independent (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A A' : ℝ) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (ha : ∀ x, |φ x| ≤ A) (ha' : ∀ x, |φ x| ≤ A') :
    vectorL2Mul g φ hφ A hA ha = vectorL2Mul g φ hφ A' hA' ha' :=
  vectorL2Mul_unique g φ hφ A' hA' ha' _ (vectorL2Mul_core g φ hφ A hA ha)

/-- The vector H¹ multiplier is independent of both valid numerical bounds. -/
theorem vectorH1Mul_bounds_independent (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B A' B' : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (ha : ∀ x, |φ x| ≤ A) (ha' : ∀ x, |φ x| ≤ A')
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hb' : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B') :
    vectorH1Mul g φ hφ A B hA hB ha hb = vectorH1Mul g φ hφ A' B' hA' hB' ha' hb' :=
  vectorH1Mul_unique g φ hφ A' B' hA' hB' ha' hb' _
    (vectorH1Mul_core g φ hφ A B hA hB ha hb)

/-- The genuine contraction is independent of the numerical gradient bound. -/
theorem vectorL2GradientContraction_bounds_independent (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B B' : ℝ) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hb' : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B') :
    vectorL2GradientContraction g φ hφ B hB hb = vectorL2GradientContraction g φ hφ B' hB' hb' :=
  vectorL2GradientContraction_unique g φ hφ B' hB' hb' _
    (vectorL2GradientContraction_core g φ hφ B hB hb)

omit [I.Boundaryless] in
/-- Every genuine L²-convergent core sequence has the canonical multiplied limit. -/
theorem vectorL2Mul_tendsto_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (U : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (u : TensorL2 1 0 g)
    (hU : Tendsto (fun n => (compactTangentTensorEquiv g (U n) : TensorL2 1 0 g)) atTop (𝓝 u)) :
    Tendsto (fun n => (compactTangentTensorEquiv g (compactTangentMul φ hφ (U n)) :
      TensorL2 1 0 g)) atTop (𝓝 (vectorL2Mul g φ hφ A hA ha u)) := by
  simpa only [Function.comp_def, vectorL2Mul_core] using
    (vectorL2Mul g φ hφ A hA ha).continuous.continuousAt.tendsto.comp hU

/-- Every genuine H¹-convergent core sequence has the canonical multiplied limit. -/
theorem vectorH1Mul_tendsto_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (a : TensorH1Compl g 1 0)
    (hU : Tendsto (fun n => smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (U n)⟩)
      atTop (𝓝 a)) :
    Tendsto (fun n => smoothToTensorH1Compl g 1 0
      ⟨compactTangentTensorEquiv g (compactTangentMul φ hφ (U n))⟩)
      atTop (𝓝 (vectorH1Mul g φ hφ A B hA hB ha hb a)) := by
  simpa only [Function.comp_def, vectorH1Mul_core] using
    (vectorH1Mul g φ hφ A B hA hB ha hb).continuous.continuousAt.tendsto.comp hU

/-- All genuine L² core sequences converge to the actual scalar contraction. -/
theorem vectorL2GradientContraction_tendsto_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (u : TensorL2 1 0 g)
    (hU : Tendsto (fun n => (compactTangentTensorEquiv g (U n) : TensorL2 1 0 g)) atTop (𝓝 u)) :
    Tendsto (fun n => (memLp_compactTangent_contraction g φ hφ (U n)).toLp
      (fun x => g.inner x (gradFun g φ x) ((U n).val x)))
      atTop (𝓝 (vectorL2GradientContraction g φ hφ B hB hb u)) := by
  simpa only [Function.comp_def, vectorL2GradientContraction_core] using
    (vectorL2GradientContraction g φ hφ B hB hb).continuous.continuousAt.tendsto.comp hU


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_const (g : SmoothRiemannianMetric I M) (r : ℝ) (x : M) :
    gradFun g (fun _ : M => r) x = (0 : TangentSpace I x) :=
  gradFun_eq_zero_of_mfderiv_eq_zero g _ mfderiv_const

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma grad_const_mul (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (r : ℝ) (x : M) :
    gradFun g (fun x => r * φ x) x = r • gradFun g φ x := by
  rw [DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.gradFun_mul_pointwise g
    mdifferentiableAt_const (hφ.mdifferentiable (by norm_num)).mdifferentiableAt,
    grad_const, smul_zero, add_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sqrt_metric_smul (g : SmoothRiemannianMetric I M) (x : M)
    (r : ℝ) (v : TangentSpace I x) :
    Real.sqrt (g.inner x (r • v) (r • v)) = |r| * Real.sqrt (g.inner x v v) := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sqrt_metric_add (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    Real.sqrt (g.inner x (u + v) (u + v)) ≤
      Real.sqrt (g.inner x u u) + Real.sqrt (g.inner x v v) := by
  let D := (tangentMetricData g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  change Real.sqrt (D.inner (u + v) (u + v)) ≤ Real.sqrt (D.inner u u) + Real.sqrt (D.inner v v)
  simp only [← D.toCore_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact norm_add_le u v

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Multiplying a smooth scalar by a constant produces the expected physical gradient bound. -/
theorem vectorMultiplier_smul_gradient_bound (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B r : ℝ)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => r * φ y) x)
      (gradFun g (fun y => r * φ y) x)) ≤ |r| * B := by
  intro x
  rw [grad_const_mul g φ hφ r x, sqrt_metric_smul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg r)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The product of two bounded smooth multipliers has the actual Leibniz gradient bound. -/
theorem vectorMultiplier_mul_gradient_bound (g : SmoothRiemannianMetric I M)
    (φ ψ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (A B A' B' : ℝ) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (ha : ∀ x, |φ x| ≤ A) (ha' : ∀ x, |ψ x| ≤ A')
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hb' : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ B') :
    ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => φ y * ψ y) x)
      (gradFun g (fun y => φ y * ψ y) x)) ≤ A * B' + A' * B := by
  intro x
  rw [DifferentialGeometry.Analysis.Sobolev.EquivalenceReverse.gradFun_mul_pointwise g
    (hφ.mdifferentiable (by norm_num)).mdifferentiableAt
    (hψ.mdifferentiable (by norm_num)).mdifferentiableAt]
  apply (sqrt_metric_add g x _ _).trans
  rw [sqrt_metric_smul, sqrt_metric_smul]
  exact add_le_add (mul_le_mul (ha x) (hb' x) (Real.sqrt_nonneg _) hA)
    (mul_le_mul (ha' x) (hb x) (Real.sqrt_nonneg _) hA')

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma compactTangentMul_const (r : ℝ)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    compactTangentMul (fun _ => r) contMDiff_const U = r • U := by rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma compactTangentMul_smul (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (r : ℝ) (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    compactTangentMul (fun x => r * φ x) (contMDiff_const.mul hφ) U =
      r • compactTangentMul φ hφ U := by ext x; exact mul_smul _ _ _

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] in
private lemma compactTangentMul_mul (φ ψ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    compactTangentMul (fun x => φ x * ψ x) (hφ.mul hψ) U =
      compactTangentMul φ hφ (compactTangentMul ψ hψ U) := by ext x; exact mul_smul _ _ _

omit [I.Boundaryless] in
/-- A constant scalar acts as that scalar times the identity on native vector L2. -/
theorem vectorL2Mul_const (g : SmoothRiemannianMetric I M) (r : ℝ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ _x : M, |r| ≤ A) :
    vectorL2Mul g (fun _ => r) contMDiff_const A hA ha =
      r • ContinuousLinearMap.id ℝ (TensorL2 1 0 g) := by
  symm
  apply vectorL2Mul_unique
  intro U
  rw [compactTangentMul_const, map_smul]
  exact (map_smul (UniformSpace.Completion.toComplL :
    SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g) r _).symm

omit [I.Boundaryless] in
/-- Scaling a smooth multiplier scales its canonical native vector L2 operator. -/
theorem vectorL2Mul_smul (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (r : ℝ)
    (ha : ∀ x, |φ x| ≤ A)
    (hrA : ∀ x, |r * φ x| ≤ |r| * A) :
    vectorL2Mul g (fun x => r * φ x) (contMDiff_const.mul hφ)
      (|r| * A) (mul_nonneg (abs_nonneg r) hA) hrA =
      r • vectorL2Mul g φ hφ A hA ha := by
  symm
  apply vectorL2Mul_unique
  intro U
  change r • vectorL2Mul g φ hφ A hA ha ((compactTangentTensorEquiv g U : TensorL2 1 0 g)) = _
  rw [vectorL2Mul_core, compactTangentMul_smul φ hφ r U, map_smul]
  exact (map_smul (UniformSpace.Completion.toComplL :
    SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g) r _).symm

omit [I.Boundaryless] in
/-- Products of smooth scalars compose the canonical native vector L2 multipliers. -/
theorem vectorL2Mul_mul (g : SmoothRiemannianMetric I M) (φ ψ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (A A' : ℝ) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (ha : ∀ x, |φ x| ≤ A) (ha' : ∀ x, |ψ x| ≤ A')
    (hpA : ∀ x, |φ x * ψ x| ≤ A * A') :
    vectorL2Mul g (fun x => φ x * ψ x) (hφ.mul hψ) (A * A') (mul_nonneg hA hA') hpA =
      (vectorL2Mul g φ hφ A hA ha).comp (vectorL2Mul g ψ hψ A' hA' ha') := by
  symm
  apply vectorL2Mul_unique
  intro U
  simp only [ContinuousLinearMap.comp_apply, vectorL2Mul_core]
  rw [compactTangentMul_mul φ ψ hφ hψ U]

/-- A constant scalar acts as that scalar times the identity on native vector H1. -/
theorem vectorH1Mul_const (g : SmoothRiemannianMetric I M) (r : ℝ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ _x : M, |r| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g (fun _ : M => r) x)
      (gradFun g (fun _ : M => r) x)) ≤ B) :
    vectorH1Mul g (fun _ => r) contMDiff_const A B hA hB ha hb =
      r • ContinuousLinearMap.id ℝ (TensorH1Compl g 1 0) := by
  symm
  apply vectorH1Mul_unique
  intro U
  rw [compactTangentMul_const, map_smul]
  change r • smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩ =
    smoothToTensorH1Compl g 1 0 (r • (⟨compactTangentTensorEquiv g U⟩ : SmoothCcTensorH1 g 1 0))
  rw [map_smul]

/-- Scaling a smooth multiplier scales its canonical native vector H1 operator. -/
theorem vectorH1Mul_smul (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (r : ℝ)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hrA : ∀ x, |r * φ x| ≤ |r| * A)
    (hrB : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => r * φ y) x)
      (gradFun g (fun y => r * φ y) x)) ≤ |r| * B) :
    vectorH1Mul g (fun x => r * φ x) (contMDiff_const.mul hφ)
      (|r| * A) (|r| * B) (mul_nonneg (abs_nonneg r) hA) (mul_nonneg (abs_nonneg r) hB) hrA hrB =
      r • vectorH1Mul g φ hφ A B hA hB ha hb := by
  symm
  apply vectorH1Mul_unique
  intro U
  change r • vectorH1Mul g φ hφ A B hA hB ha hb
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) = _
  rw [vectorH1Mul_core, compactTangentMul_smul φ hφ r U, map_smul]
  change r • smoothToTensorH1Compl g 1 0 _ = smoothToTensorH1Compl g 1 0 (r • _)
  rw [map_smul]

/-- Products of smooth scalars compose the canonical native vector H1 multipliers. -/
theorem vectorH1Mul_mul (g : SmoothRiemannianMetric I M) (φ ψ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (A B A' B' : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (ha : ∀ x, |φ x| ≤ A) (ha' : ∀ x, |ψ x| ≤ A')
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hb' : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ B')
    (hpA : ∀ x, |φ x * ψ x| ≤ A * A')
    (hpB : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => φ y * ψ y) x)
      (gradFun g (fun y => φ y * ψ y) x)) ≤ A * B' + A' * B) :
    vectorH1Mul g (fun x => φ x * ψ x) (hφ.mul hψ) (A * A') (A * B' + A' * B)
      (mul_nonneg hA hA') (add_nonneg (mul_nonneg hA hB') (mul_nonneg hA' hB)) hpA hpB =
      (vectorH1Mul g φ hφ A B hA hB ha hb).comp (vectorH1Mul g ψ hψ A' B' hA' hB' ha' hb') := by
  symm
  apply vectorH1Mul_unique
  intro U
  simp only [ContinuousLinearMap.comp_apply, vectorH1Mul_core]
  rw [compactTangentMul_mul φ ψ hφ hψ U]

omit [SigmaCompactSpace M] in
/-- Every compact smooth scalar supplies its own value and physical gradient bounds. -/
theorem exists_vectorMultiplier_bounds_of_compactSupport (g : SmoothRiemannianMetric I M)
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


/-- Constant multipliers have zero physical-gradient contraction. -/
theorem vectorL2GradientContraction_const (g : SmoothRiemannianMetric I M)
    (r B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g (fun _ : M => r) x)
      (gradFun g (fun _ : M => r) x)) ≤ B) :
    vectorL2GradientContraction g (fun _ => r) contMDiff_const B hB hb = 0 := by
  symm
  apply vectorL2GradientContraction_unique
  intro U
  apply Lp.ext
  filter_upwards [(memLp_compactTangent_contraction g (fun _ => r) contMDiff_const U).coeFn_toLp
    , (Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := riemannianVolumeMeasure I M g))]
    with x hx hz
  change (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x = _
  rw [hz, Pi.zero_apply, hx, grad_const, map_zero, zero_apply]

/-- Scaling the multiplier scales its genuine physical-gradient contraction. -/
theorem vectorL2GradientContraction_smul (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B r : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hrB : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => r * φ y) x)
      (gradFun g (fun y => r * φ y) x)) ≤ |r| * B) :
    vectorL2GradientContraction g (fun x => r * φ x) (contMDiff_const.mul hφ)
      (|r| * B) (mul_nonneg (abs_nonneg r) hB) hrB =
      r • vectorL2GradientContraction g φ hφ B hB hb := by
  symm
  apply vectorL2GradientContraction_unique
  intro U
  change r • vectorL2GradientContraction g φ hφ B hB hb
    (compactTangentTensorEquiv g U : TensorL2 1 0 g) = _
  rw [vectorL2GradientContraction_core]
  apply Lp.ext
  filter_upwards [(memLp_compactTangent_contraction g φ hφ U).coeFn_toLp,
    (memLp_compactTangent_contraction g (fun x => r * φ x) (contMDiff_const.mul hφ) U).coeFn_toLp,
    Lp.coeFn_smul r ((memLp_compactTangent_contraction g φ hφ U).toLp _)] with x hx hr hs
  rw [hs, Pi.smul_apply, hx, hr, grad_const_mul g φ hφ r x, map_smul, smul_apply]

/-- Both mass and covariant-energy pairings of actual multiplied core fields are integrable. -/
theorem compactTangentMul_integrable (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (U V : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (fun x => g.inner x ((compactTangentMul φ hφ U).val x)
      ((compactTangentMul φ hφ V).val x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x =>
      (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (compactTangentMul φ hφ U).val x).toLinearMap
        ((LeviCivita g).toFun (compactTangentMul φ hφ V).val x).toLinearMap)
      (riemannianVolumeMeasure I M g) := ⟨integrable_mass g _ _, integrable_energy g _ _⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
