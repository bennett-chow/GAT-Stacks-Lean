/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm
import DifferentialGeometry.Geometry.Operator.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Canonical scalar H¹ transport between comparable metrics

Uniform quadratic metric bounds compare the actual scalar and gradient energies.
The same compact scalar core then extends to an equivalence of the native H¹
completions, with physical scalar representatives and relative domains preserved.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma metric_volume_le {g h : SmoothRiemannianMetric I M} {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    riemannianVolumeMeasure I M h ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • riemannianVolumeMeasure I M g :=
  volumeMeasure_le g h (lt_of_lt_of_le zero_lt_one hb.1) (fun x v => (hb.2 x (mem_univ x) v).2)

/-- The genuine compact scalar is unchanged when its measuring metric changes. -/
def scalarH1MetricCore (g h : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 0 0) :
    SmoothCcTensorH1 h 0 0 :=
  ⟨SmoothCcTensor.ofScalar h (TensorRSField.scalar0 S.toCcTensor.toSection)
    (TensorRSField.scalar0_smooth S.toCcTensor.toSection)
    (SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor)⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma core_ext (g : SmoothRiemannianMetric I M) {S T : SmoothCcTensorH1 g 0 0}
    (he : TensorRSField.scalar0 S.toCcTensor.toSection =
      TensorRSField.scalar0 T.toCcTensor.toSection) : S = T := by
  rw [SmoothCcTensorH1.eq_ofScalar_scalar0 g S, SmoothCcTensorH1.eq_ofScalar_scalar0 g T]
  congr 2

private def coreLinear (g h : SmoothRiemannianMetric I M) :
    SmoothCcTensorH1 g 0 0 →ₗ[ℝ] SmoothCcTensorH1 h 0 0 where
  toFun := scalarH1MetricCore g h
  map_add' S T := by
    apply core_ext h
    simp only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar,
      SmoothCcTensorH1.toCcTensor_add, SmoothCcTensor.toSection_add, TensorRSField.scalar0_add]
  map_smul' c S := by
    apply core_ext h
    simp only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar,
      SmoothCcTensorH1.toCcTensor_smul, SmoothCcTensor.toSection_smul,
      TensorRSField.scalar0_smul, RingHom.id_apply]

omit [I.Boundaryless] in
private lemma scalar_sq_integrable (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (hf.continuous.memLp_of_hasCompactSupport (p := 2) hfc).integrable_sq

private lemma gradient_integrable (g q : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Integrable (fun x => q.inner x (gradFun q f x) (gradFun q f x))
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Z := gradG q ⟨f, hf⟩
  have hc := TangentBundle.continuous_g_inner_of_smooth_sections q Z Z
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hn
  have hz : gradFun q f x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset q f hne)
  apply hx
  change q.inner x (gradFun q f x) (gradFun q f x) = 0
  rw [hz]
  simp

private lemma core_norm_sq (g : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 0 0) :
    ‖S‖ ^ 2 = (∫ x, (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2
        ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
        (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
        ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy]
  simp only [pow_two]

private lemma core_bound_sq (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (S : SmoothCcTensorH1 g 0 0) :
    ‖scalarH1MetricCore g h S‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖S‖ ^ 2 := by
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := TensorRSField.scalar0_smooth _
  have hfc : HasCompactSupport f := SmoothCcTensor.scalar0_hasCompactSupport g _
  let V := Real.sqrt (C ^ Module.finrank ℝ E)
  let μg := riemannianVolumeMeasure I M g
  let μh := riemannianVolumeMeasure I M h
  have hfs := scalar_sq_integrable g hf hfc
  have hqg := gradient_integrable g g hf hfc
  have hqh := gradient_integrable g h hf hfc
  have hvol : (∫ x, f x ^ 2 + h.inner x (gradFun h f x) (gradFun h f x) ∂μh) ≤
      V * ∫ x, f x ^ 2 + h.inner x (gradFun h f x) (gradFun h f x) ∂μg := by
    have hh := integral_mono_measure (metric_volume_le hb)
      (ae_of_all _ (fun x => add_nonneg (sq_nonneg _) (metric_inner_self_nonneg h x _)))
      ((hfs.add hqh).smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]
      using hh
  have hp : (∫ x, f x ^ 2 + h.inner x (gradFun h f x) (gradFun h f x) ∂μg) ≤
      C * ∫ x, f x ^ 2 + g.inner x (gradFun g f x) (gradFun g f x) ∂μg := by
    rw [← integral_const_mul]
    apply integral_mono (hfs.add hqh) ((hfs.add hqg).const_mul C)
    intro x
    have hgrad := inner_gradFun_le_of_metricUniformEquivalentOn g h hb f (mem_univ x)
    have hs := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (f x))
    simp only [Pi.add_apply] at *
    nlinarith
  have he := hvol.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
  rw [integral_add (scalar_sq_integrable h hf hfc) (gradient_integrable h h hf hfc),
    integral_add hfs hqg] at he
  simpa only [core_norm_sq, scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar,
    f, V, mul_assoc] using he

private def coreContinuous (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    SmoothCcTensorH1 g 0 0 →L[ℝ] TensorH1Compl h 0 0 :=
  ((smoothToTensorH1Compl h 0 0).toLinearMap.comp (coreLinear g h)).mkContinuous
    (Real.sqrt (Real.sqrt (C ^ Module.finrank ℝ E) * C)) (by
      intro S
      change ‖smoothToTensorH1Compl h 0 0 (scalarH1MetricCore g h S)‖ ≤ _
      rw [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hb.1]))]
      exact core_bound_sq g h hb S)

/-- Canonical extension of the unchanged scalar compact core between physical H¹ completions. -/
def scalarH1MetricMap (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl h 0 0 :=
  (coreContinuous g h hb).fromCompletion

/-- The completion map retains the exact canonical compact scalar. -/
theorem scalarH1MetricMap_core (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (S : SmoothCcTensorH1 g 0 0) :
    scalarH1MetricMap g h hb (smoothToTensorH1Compl g 0 0 S) =
      smoothToTensorH1Compl h 0 0 (scalarH1MetricCore g h S) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ S

/-- The physical squared-norm comparison persists on the entire native completion. -/
theorem scalarH1MetricMap_norm_sq_le (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (a : TensorH1Compl g 0 0) :
    ‖scalarH1MetricMap g h hb a‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_le ((scalarH1MetricMap g h hb).continuous.norm.pow 2)
      (continuous_const.mul (continuous_norm.pow 2))) ?_
  intro S
  rw [← smoothToTensorH1Compl_apply, scalarH1MetricMap_core]
  simp only [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe]
  exact core_bound_sq g h hb S

private lemma completion_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M) (A B : TensorH1Compl g 0 0 →L[ℝ] F)
    (hh : ∀ S : SmoothCcTensorH1 g 0 0,
      A (smoothToTensorH1Compl g 0 0 S) = B (smoothToTensorH1Compl g 0 0 S)) : A = B := by
  ext a
  exact UniformSpace.Completion.induction_on a (isClosed_eq A.continuous B.continuous) hh

private lemma map_inverse (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    (scalarH1MetricMap h g (metricUniformEquivalentOn_symm hb)).comp
      (scalarH1MetricMap g h hb) = ContinuousLinearMap.id ℝ (TensorH1Compl g 0 0) := by
  apply completion_ext g
  intro S
  simp only [ContinuousLinearMap.comp_apply, scalarH1MetricMap_core,
    ContinuousLinearMap.id_apply]
  congr 1
  apply core_ext g
  simp only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar]

/-- The same scalar compact core produces a canonical equivalence of the native completions. -/
def scalarH1MetricEquiv (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    TensorH1Compl g 0 0 ≃L[ℝ] TensorH1Compl h 0 0 where
  toLinearMap := (scalarH1MetricMap g h hb).toLinearMap
  invFun := scalarH1MetricMap h g (metricUniformEquivalentOn_symm hb)
  left_inv a := congrArg (fun F : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 => F a)
    (map_inverse g h hb)
  right_inv b := congrArg (fun F : TensorH1Compl h 0 0 →L[ℝ] TensorH1Compl h 0 0 => F b)
    (map_inverse h g (metricUniformEquivalentOn_symm hb))
  continuous_toFun := (scalarH1MetricMap g h hb).continuous
  continuous_invFun := (scalarH1MetricMap h g (metricUniformEquivalentOn_symm hb)).continuous

/-- A literal same-raw-function law on the canonical scalar lift. -/
theorem scalarH1MetricEquiv_ofScalar (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    scalarH1MetricEquiv g h hb
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩) =
      smoothToTensorH1Compl h 0 0 ⟨SmoothCcTensor.ofScalar h f hf hfc⟩ := by
  change scalarH1MetricMap g h hb _ = _
  rw [scalarH1MetricMap_core]
  congr 1
  apply core_ext h
  simp only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar]

/-- A continuous linear map with the same scalar compact-core law is uniquely determined. -/
theorem scalarH1MetricEquiv_unique (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (U : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl h 0 0)
    (hU : ∀ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f),
      U (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩) =
        smoothToTensorH1Compl h 0 0 ⟨SmoothCcTensor.ofScalar h f hf hfc⟩) :
    U = (scalarH1MetricEquiv g h hb).toContinuousLinearMap := by
  apply completion_ext g
  intro S
  change U (smoothToTensorH1Compl g 0 0 S) =
    scalarH1MetricEquiv g h hb (smoothToTensorH1Compl g 0 0 S)
  rw [SmoothCcTensorH1.eq_ofScalar_scalar0 g S, hU, scalarH1MetricEquiv_ofScalar]

/-- Neither the comparison constant nor its proof affects the canonical equivalence. -/
theorem scalarH1MetricEquiv_independent (g h : SmoothRiemannianMetric I M) {C C' : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (hb' : MetricUniformEquivalentOn (univ : Set M) g h C') :
    scalarH1MetricEquiv g h hb = scalarH1MetricEquiv g h hb' := by
  have he := scalarH1MetricEquiv_unique g h hb'
    (scalarH1MetricEquiv g h hb).toContinuousLinearMap
    (scalarH1MetricEquiv_ofScalar g h hb)
  ext a
  exact congrArg (fun F : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl h 0 0 => F a) he

/-- Transport within the same metric is the identity, for any valid comparison constant. -/
theorem scalarH1MetricEquiv_self (g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g g C) :
    scalarH1MetricEquiv g g hb = ContinuousLinearEquiv.refl ℝ (TensorH1Compl g 0 0) := by
  have he := scalarH1MetricEquiv_unique g g hb (ContinuousLinearMap.id ℝ _)
    (fun _ _ _ => rfl)
  ext a
  exact (congrArg (fun F : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 => F a) he).symm

/-- Reversing the metrics gives the actual inverse equivalence. -/
theorem scalarH1MetricEquiv_symm (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    scalarH1MetricEquiv h g (metricUniformEquivalentOn_symm hb) =
      (scalarH1MetricEquiv g h hb).symm := by
  ext a
  rfl

/-- Two-step transport is direct transport, with independently supplied valid bounds. -/
theorem scalarH1MetricEquiv_trans (g h k : SmoothRiemannianMetric I M) {C₁ C₂ C₃ : ℝ}
    (h₁ : MetricUniformEquivalentOn (univ : Set M) g h C₁)
    (h₂ : MetricUniformEquivalentOn (univ : Set M) h k C₂)
    (h₃ : MetricUniformEquivalentOn (univ : Set M) g k C₃) :
    scalarH1MetricEquiv g k h₃ = (scalarH1MetricEquiv g h h₁).trans
      (scalarH1MetricEquiv h k h₂) := by
  have he := scalarH1MetricEquiv_unique g k h₃
    ((scalarH1MetricEquiv h k h₂).toContinuousLinearMap.comp
      (scalarH1MetricEquiv g h h₁).toContinuousLinearMap) (by
        intro f hf hfc
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          scalarH1MetricEquiv_ofScalar])
  ext a
  exact (congrArg (fun F : TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl k 0 0 => F a) he).symm

private lemma scalar_projection_commutes (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    (scalarH1ToL2 h).comp (scalarH1MetricEquiv g h hb).toContinuousLinearMap =
      (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (metric_volume_le hb)).comp
        (scalarH1ToL2 g) := by
  apply completion_ext g
  intro S
  change scalarH1ToL2 h (scalarH1MetricMap g h hb _) = _
  rw [scalarH1MetricMap_core, scalarH1ToL2_smoothToTensorH1Compl]
  apply Lp.ext
  have hac := Measure.absolutelyContinuous_of_le_smul (metric_volume_le hb)
  have hg : (fun x => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x) =ᵐ[
      riemannianVolumeMeasure I M h] TensorRSField.scalar0 S.toCcTensor.toSection := by
    apply hac.ae_eq
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    exact (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp
  have hl := (SmoothCcTensor.memLp_scalar0 h (scalarH1MetricCore g h S).toCcTensor 2).coeFn_toLp
  have hr := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (metric_volume_le hb) (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S))
  filter_upwards [hl, hr, hg] with x hleft hright hscalar
  simp only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar] at hleft
  simpa only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar,
    ContinuousLinearMap.comp_apply] using hleft.trans (hright.trans hscalar).symm

/-- The same scalar representative is retained almost everywhere for both physical volumes. -/
theorem scalarH1MetricEquiv_ae (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 h (scalarH1MetricEquiv g h hb a) x) =ᵐ[
        riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x) ∧
    (fun x => scalarH1ToL2 h (scalarH1MetricEquiv g h hb a) x) =ᵐ[
        riemannianVolumeMeasure I M h] (fun x => scalarH1ToL2 g a x) := by
  have he := congrArg (fun F : TensorH1Compl g 0 0 →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M h) => F a) (scalar_projection_commutes g h hb)
  have hh := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (metric_volume_le hb) (scalarH1ToL2 g a)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at he
  rw [← he] at hh
  exact ⟨(Measure.absolutelyContinuous_of_le_smul
    (metric_volume_le (metricUniformEquivalentOn_symm hb))).ae_eq hh, hh⟩

/-- Both forward and inverse native squared norms have the exact geometric comparison bound. -/
theorem scalarH1MetricEquiv_norm_sq_le (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    (∀ a : TensorH1Compl g 0 0, ‖scalarH1MetricEquiv g h hb a‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖a‖ ^ 2) ∧
    (∀ b : TensorH1Compl h 0 0, ‖(scalarH1MetricEquiv g h hb).symm b‖ ^ 2 ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖b‖ ^ 2) :=
  ⟨scalarH1MetricMap_norm_sq_le g h hb,
    scalarH1MetricMap_norm_sq_le h g (metricUniformEquivalentOn_symm hb)⟩

/-- Existing supported form domains are mapped onto one another; their definitions are unchanged. -/
theorem scalarH1MetricEquiv_relative (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (D : Set M) :
    (scalarH1MetricEquiv g h hb : TensorH1Compl g 0 0 → TensorH1Compl h 0 0) ''
        (scalarRelativeFormDomain g D : Set (TensorH1Compl g 0 0)) =
      (scalarRelativeFormDomain h D : Set (TensorH1Compl h 0 0)) := by
  rw [scalarRelativeFormDomain_coe, scalarRelativeFormDomain_coe]
  change (scalarH1MetricEquiv g h hb).toHomeomorph '' closure (scalarCompactCore g D) = _
  rw [(scalarH1MetricEquiv g h hb).toHomeomorph.image_closure]
  congr 1
  ext b
  constructor
  · rintro ⟨a, ⟨f, hf, hfc, hfD, rfl⟩, rfl⟩
    exact ⟨f, hf, hfc, hfD, scalarH1MetricEquiv_ofScalar g h hb f hf hfc⟩
  · rintro ⟨f, hf, hfc, hfD, rfl⟩
    exact ⟨smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩,
      ⟨f, hf, hfc, hfD, rfl⟩, scalarH1MetricEquiv_ofScalar g h hb f hf hfc⟩

/-- A genuine convergent compact scalar sequence is transported with its original functions. -/
theorem scalarH1MetricEquiv_tendsto_core (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (v : ℕ → M → ℝ)
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n))
    (a : TensorH1Compl g 0 0)
    (ha : Tendsto (fun n => smoothToTensorH1Compl g 0 0
      ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩) atTop (𝓝 a)) :
    Tendsto (fun n => smoothToTensorH1Compl h 0 0
      ⟨SmoothCcTensor.ofScalar h (v n) (hv n).1 (hv n).2⟩) atTop
      (𝓝 (scalarH1MetricEquiv g h hb a)) := by
  simpa only [Function.comp_def, scalarH1MetricEquiv_ofScalar] using
    (scalarH1MetricEquiv g h hb).continuous.continuousAt.tendsto.comp ha

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
