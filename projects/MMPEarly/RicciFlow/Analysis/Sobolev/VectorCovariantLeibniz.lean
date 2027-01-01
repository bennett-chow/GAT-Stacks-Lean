/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1Multiplier
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarMultiplication

/-!
# Completed covariant Leibniz operators

Bounded scalar multiplication on actual tensor L² and the physical rank-one map
from vector L² give the native covariant Leibniz identity.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def scalar11Linear (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) : SmoothCcTensor g 1 1 →ₗ[ℝ] SmoothCcTensor g 1 1 where
  toFun := scalarSmul g 1 1 ⟨φ, hφ⟩
  map_add' S T := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    exact smul_add (φ x) (S.toSection x) (T.toSection x)
  map_smul' r S := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    exact smul_comm (φ x) r (S.toSection x)

omit [SigmaCompactSpace M] in
private lemma scalar11_toFun (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (S : SmoothCcTensor g 1 1) (x : M) :
    (scalarSmul g 1 1 ⟨φ,hφ⟩ S).toFun x = φ x • S.toFun x :=
  scalarSmul_toFun_apply g 1 1 ⟨φ,hφ⟩ S x

private def scalar11Continuous (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) :
    SmoothCcTensor g 1 1 →L[ℝ] TensorL2 1 1 g :=
  ((UniformSpace.Completion.toComplL : SmoothCcTensor g 1 1 →L[ℝ] TensorL2 1 1 g).toLinearMap.comp
    (scalar11Linear g φ hφ)).mkContinuous A (by
      intro S
      change ‖(scalarSmul g 1 1 ⟨φ,hφ⟩ S : TensorL2 1 1 g)‖ ≤ A * ‖S‖
      rw [UniformSpace.Completion.norm_coe]
      exact norm_scalarSmul_le g 1 1 ⟨φ,hφ⟩ hA ha S)

/-- Value-bounded smooth multiplication on the actual native (1,1)-tensor L² space. -/
def tensor11L2Mul (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) :
    TensorL2 1 1 g →L[ℝ] TensorL2 1 1 g := (scalar11Continuous g φ hφ A hA ha).fromCompletion

/-- The completed tensor multiplier has its literal smooth compact core action. -/
theorem tensor11L2Mul_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (S : SmoothCcTensor g 1 1) :
    tensor11L2Mul g φ hφ A hA ha (S : TensorL2 1 1 g) =
      (scalarSmul g 1 1 ⟨φ,hφ⟩ S : TensorL2 1 1 g) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

/-- A scalar value bound controls multiplication on the entire tensor L² space. -/
theorem tensor11L2Mul_bound (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (z : TensorL2 1 1 g) : ‖tensor11L2Mul g φ hφ A hA ha z‖ ≤ A * ‖z‖ := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_le (tensor11L2Mul g φ hφ A hA ha).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro S
  rw [tensor11L2Mul_core, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact norm_scalarSmul_le g 1 1 ⟨φ,hφ⟩ hA ha S

/-- Real scalar multiplication is symmetric in the actual tensor L² pairing. -/
theorem tensor11L2Mul_inner (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (z w : TensorL2 1 1 g) :
    ⟪tensor11L2Mul g φ hφ A hA ha z, w⟫_ℝ = ⟪z, tensor11L2Mul g φ hφ A hA ha w⟫_ℝ := by
  refine UniformSpace.Completion.induction_on₂ z w ?_ ?_
  · exact isClosed_eq
      (((tensor11L2Mul g φ hφ A hA ha).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((tensor11L2Mul g φ hφ A hA ha).continuous.comp continuous_snd))
  intro S T
  rw [tensor11L2Mul_core, tensor11L2Mul_core, UniformSpace.Completion.inner_coe,
    UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [scalar11_toFun, scalar11_toFun,
    tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]

/-- Compact tensor core values uniquely determine the completed scalar multiplier. -/
theorem tensor11L2Mul_unique (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A)
    (T : TensorL2 1 1 g →L[ℝ] TensorL2 1 1 g)
    (hT : ∀ S : SmoothCcTensor g 1 1, T (S : TensorL2 1 1 g) =
      (scalarSmul g 1 1 ⟨φ,hφ⟩ S : TensorL2 1 1 g)) : T = tensor11L2Mul g φ hφ A hA ha := by
  apply ContinuousLinearMap.ext
  intro z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq T.continuous (tensor11L2Mul g φ hφ A hA ha).continuous) ?_
  intro S
  exact (hT S).trans (tensor11L2Mul_core g φ hφ A hA ha S).symm

/-- The completed tensor multiplier does not depend on the chosen valid value bound. -/
theorem tensor11L2Mul_bound_independent (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (ha₁ : ∀ x, |φ x| ≤ A₁) (ha₂ : ∀ x, |φ x| ≤ A₂) :
    tensor11L2Mul g φ hφ A₁ hA₁ ha₁ = tensor11L2Mul g φ hφ A₂ hA₂ ha₂ :=
  tensor11L2Mul_unique g φ hφ A₂ hA₂ ha₂ _ (tensor11L2Mul_core g φ hφ A₁ hA₁ ha₁)

variable [I.Boundaryless]
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

/-- The canonical compact tensor representing the physical rank-one Leibniz term. -/
def compactTangentCovariantRankOne (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) : Core (I := I) (M := M) →ₗ[ℝ] SmoothCcTensor g 1 1 where
  toFun U := covGrad g 1 0 (compactTangentTensorEquiv g (compactTangentMul φ hφ U)) -
    scalarSmul g 1 1 ⟨φ,hφ⟩ (covGrad g 1 0 (compactTangentTensorEquiv g U))
  map_add' U V := by
    simp only [map_add, covGrad_add]
    change _ - scalar11Linear g φ hφ (_ + _) = _
    rw [map_add]
    abel
  map_smul' r U := by
    simp only [map_smul, covGrad_smul, RingHom.id_apply]
    change _ - scalar11Linear g φ hφ (r • _) = _
    rw [map_smul, smul_sub]
    rfl

omit [SigmaCompactSpace M] in
private lemma covariant_pair (g : SmoothRiemannianMetric I M) (U V : Core (I := I) (M := M))
    (x : M) :
    tensorInnerPointwise g 1 1 x ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x)
      ((covGrad g 1 0 (compactTangentTensorEquiv g V)).toFun x) =
      (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun U.val x).toLinearMap ((LeviCivita g).toFun V.val x).toLinearMap := by
  change tensorInnerPointwise g 1 (0 + 1) x
    (TensorRSSpace.toModel ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toSection x))
    (TensorRSSpace.toModel ((covGrad g 1 0 (compactTangentTensorEquiv g V)).toSection x)) = _
  rw [← tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad]
  exact tensorCovDerivPointwiseInner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V x

omit [SigmaCompactSpace M] in
/-- The compact rank-one tensor has exactly the physical coefficient-one squared norm. -/
theorem compactTangentCovariantRankOne_inner (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) (x : M) :
    tensorInnerPointwise g 1 1 x ((compactTangentCovariantRankOne g φ hφ U).toFun x)
      ((compactTangentCovariantRankOne g φ hφ U).toFun x) =
      g.inner x (gradFun g φ x) (gradFun g φ x) * g.inner x (U.val x) (U.val x) := by
  let V := compactTangentMul φ hφ U
  let F := (covGrad g 1 0 (compactTangentTensorEquiv g V)).toFun x
  let G := (covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x
  have he : (compactTangentCovariantRankOne g φ hφ U).toFun x = F - φ x • G := by
    change (covGrad g 1 0 (compactTangentTensorEquiv g V) -
      scalarSmul g 1 1 ⟨φ,hφ⟩ (covGrad g 1 0 (compactTangentTensorEquiv g U))).toFun x = _
    rw [SmoothCcTensor.toFun_sub, Pi.sub_apply, scalar11_toFun]
  rw [he, sub_eq_add_neg, ← neg_one_smul ℝ (φ x • G), smul_smul]
  simp only [tensorInnerPointwise_add_left, tensorInnerPointwise_add_right,
    tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]
  dsimp only [F, G]
  rw [covariant_pair, covariant_pair, covariant_pair, covariant_pair]
  let D := MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric
  let a := ((LeviCivita g).toFun V.val x).toLinearMap
  let b := ((LeviCivita g).toFun U.val x).toLinearMap
  have hd : D.inner (a - φ x • b) (a - φ x • b) =
      g.inner x (gradFun g φ x) (gradFun g φ x) * g.inner x (U.val x) (U.val x) := by
    have hv : a - φ x • b = ((mvfderiv I φ x).smulRight (U.val x)).toLinearMap := by
      dsimp only [a, b, V]
      rw [compactTangentMul_covariant]
      change (_ + φ x • _) - φ x • _ = _
      abel
    rw [hv]
    exact compactTangentMul_rankOne_inner g φ U x
  change D.inner a a + _ + _ = _
  simp only [MetricFiberData.inner, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hd ⊢
  nlinarith

/-- The physical rank-one squared norm is integrable for every actual compact tangent field. -/
theorem integrable_compactTangentCovariantRankOne (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) :
    Integrable (fun x => g.inner x (gradFun g φ x) (gradFun g φ x) *
      g.inner x (U.val x) (U.val x)) (riemannianVolumeMeasure I M g) := by
  apply (SmoothCcTensor.memL2_toFun
    (compactTangentCovariantRankOne g φ hφ U)).integrable_inner_self.congr
  exact Eventually.of_forall (compactTangentCovariantRankOne_inner g φ hφ U)

private lemma rank_core_norm (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) :
    ‖compactTangentCovariantRankOne g φ hφ U‖ ^ 2 =
      ∫ x, g.inner x (gradFun g φ x) (gradFun g φ x) * g.inner x (U.val x) (U.val x)
        ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_def]
  exact integral_congr_ae (Eventually.of_forall (compactTangentCovariantRankOne_inner g φ hφ U))

private lemma rank_core_bound (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : Core (I := I) (M := M)) :
    ‖compactTangentCovariantRankOne g φ hφ U‖ ≤ B * ‖compactTangentTensorEquiv g U‖ := by
  have hm : ‖compactTangentTensorEquiv g U‖ ^ 2 =
      ∫ x, g.inner x (U.val x) (U.val x) ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq]
    have h := inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U U
    simpa only [UniformSpace.Completion.inner_coe, compactTangentTensorEquiv_apply,
      Submodule.coe_subtype] using h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [rank_core_norm, mul_pow, hm, ← integral_const_mul]
  apply integral_mono (integrable_compactTangentCovariantRankOne g φ hφ U)
    ((integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U U).const_mul _)
  intro x
  have hn := (tangentMetricData g x).metric.inner_nonneg (gradFun g φ x)
  change 0 ≤ g.inner x (gradFun g φ x) (gradFun g φ x) at hn
  have hs : g.inner x (gradFun g φ x) (gradFun g φ x) ≤ B ^ 2 := by
    nlinarith [sq_nonneg (B - Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x))),
      Real.sq_sqrt hn, hb x, Real.sqrt_nonneg (g.inner x (gradFun g φ x) (gradFun g φ x))]
  exact mul_le_mul_of_nonneg_right hs ((tangentMetricData g x).metric.inner_nonneg _)

private def rankContinuous (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 1 g :=
  ((UniformSpace.Completion.toComplL : SmoothCcTensor g 1 1 →L[ℝ] TensorL2 1 1 g).toLinearMap.comp
    ((compactTangentCovariantRankOne g φ hφ).comp
      (compactTangentTensorEquiv g).symm.toLinearMap)).mkContinuous B (by
        intro S
        obtain ⟨U,rfl⟩ := (compactTangentTensorEquiv g).surjective S
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        change ‖(compactTangentCovariantRankOne g φ hφ U : TensorL2 1 1 g)‖ ≤ _
        rw [UniformSpace.Completion.norm_coe]
        exact rank_core_bound g φ hφ B hB hb U)

/-- The actual completed rank-one operator needs only the physical gradient bound. -/
def vectorL2CovariantRankOne (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    TensorL2 1 0 g →L[ℝ] TensorL2 1 1 g := (rankContinuous g φ hφ B hB hb).fromCompletion

/-- The rank-one map retains its exact compact tensor core value. -/
theorem vectorL2CovariantRankOne_core (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : Core (I := I) (M := M)) :
    vectorL2CovariantRankOne g φ hφ B hB hb (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
      (compactTangentCovariantRankOne g φ hφ U : TensorL2 1 1 g) := by
  rw [vectorL2CovariantRankOne, ContinuousLinearMap.fromCompletion_apply_coe]
  change ((compactTangentCovariantRankOne g φ hφ)
    ((compactTangentTensorEquiv g).symm ((compactTangentTensorEquiv g) U)) : TensorL2 1 1 g) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The completed rank-one map has the exact physical coefficient-one compact-core norm. -/
theorem vectorL2CovariantRankOne_core_norm_sq (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (U : Core (I := I) (M := M)) :
    ‖vectorL2CovariantRankOne g φ hφ B hB hb
      (compactTangentTensorEquiv g U : TensorL2 1 0 g)‖ ^ 2 =
      ∫ x, g.inner x (gradFun g φ x) (gradFun g φ x) * g.inner x (U.val x) (U.val x)
        ∂riemannianVolumeMeasure I M g := by
  rw [vectorL2CovariantRankOne_core, UniformSpace.Completion.norm_coe, rank_core_norm]

/-- The physical gradient bound controls the completed rank-one map with coefficient one. -/
theorem vectorL2CovariantRankOne_bound (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (u : TensorL2 1 0 g) : ‖vectorL2CovariantRankOne g φ hφ B hB hb u‖ ≤ B * ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (vectorL2CovariantRankOne g φ hφ B hB hb).continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro S
  obtain ⟨U,rfl⟩ := (compactTangentTensorEquiv g).surjective S
  rw [vectorL2CovariantRankOne_core, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe]
  exact rank_core_bound g φ hφ B hB hb U

/-- Actual compact tangent core values uniquely determine the completed rank-one operator. -/
theorem vectorL2CovariantRankOne_unique (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (T : TensorL2 1 0 g →L[ℝ] TensorL2 1 1 g)
    (hT : ∀ U : Core (I := I) (M := M),
      T (compactTangentTensorEquiv g U : TensorL2 1 0 g) =
        (compactTangentCovariantRankOne g φ hφ U : TensorL2 1 1 g)) :
    T = vectorL2CovariantRankOne g φ hφ B hB hb := by
  apply ContinuousLinearMap.ext
  exact congrFun ((denseRange_compactTangentTensorL2 g).equalizer T.continuous
    (vectorL2CovariantRankOne g φ hφ B hB hb).continuous
    (funext fun U => (hT U).trans (vectorL2CovariantRankOne_core g φ hφ B hB hb U).symm))

/-- The rank-one operator does not depend on the chosen valid gradient bound. -/
theorem vectorL2CovariantRankOne_bound_independent (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hb₁ : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B₁)
    (hb₂ : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B₂) :
    vectorL2CovariantRankOne g φ hφ B₁ hB₁ hb₁ = vectorL2CovariantRankOne g φ hφ B₂ hB₂ hb₂ :=
  vectorL2CovariantRankOne_unique g φ hφ B₂ hB₂ hb₂ _
    (vectorL2CovariantRankOne_core g φ hφ B₁ hB₁ hb₁)

/-- The true completed covariant derivative satisfies the scalar Leibniz identity. -/
theorem vectorH1Mul_covGrad (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 1 0) :
    tensorCovGradL2Compl g 1 0 (vectorH1Mul g φ hφ A B hA hB ha hb a) =
      tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 a) +
        vectorL2CovariantRankOne g φ hφ B hB hb (TensorH1ComplToTensorL2 g 1 0 a) := by
  refine (denseRange_compactTangentTensorH1 g).induction_on a ?_ ?_
  · exact isClosed_eq ((tensorCovGradL2Compl g 1 0).continuous.comp
      (vectorH1Mul g φ hφ A B hA hB ha hb).continuous)
      (((tensor11L2Mul g φ hφ A hA ha).continuous.comp (tensorCovGradL2Compl g 1 0).continuous).add
        ((vectorL2CovariantRankOne g φ hφ B hB hb).continuous.comp
          (TensorH1ComplToTensorL2 g 1 0).continuous))
  intro U
  change tensorCovGradL2Compl g 1 0 (vectorH1Mul g φ hφ A B hA hB ha hb
    (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) =
      tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0
        (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) +
      vectorL2CovariantRankOne g φ hφ B hB hb (TensorH1ComplToTensorL2 g 1 0
        (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩))
  rw [vectorH1Mul_core, tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, tensor11L2Mul_core,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, vectorL2CovariantRankOne_core]
  change (_ : TensorL2 1 1 g) = _ + ((covGrad g 1 0
    (compactTangentTensorEquiv g (compactTangentMul φ hφ U)) -
      scalarSmul g 1 1 ⟨φ,hφ⟩ (covGrad g 1 0 (compactTangentTensorEquiv g U)) :
        SmoothCcTensor g 1 1) : TensorL2 1 1 g)
  rw [UniformSpace.Completion.coe_sub]
  abel

/-- The covariant multiplier commutator has the coefficient-one lower-order bound. -/
theorem vectorH1Mul_covGrad_commutator_bound (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 1 0) :
    ‖tensorCovGradL2Compl g 1 0 (vectorH1Mul g φ hφ A B hA hB ha hb a) -
      tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 a)‖ ≤
      B * ‖TensorH1ComplToTensorL2 g 1 0 a‖ := by
  rw [vectorH1Mul_covGrad, add_sub_cancel_left]
  exact vectorL2CovariantRankOne_bound g φ hφ B hB hb _

/-- The weak energy commutator contains exactly the two physical rank-one pairings. -/
theorem vectorH1Mul_energy_commutator (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a b : TensorH1Compl g 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 (vectorH1Mul g φ hφ A B hA hB ha hb a),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ -
    ⟪tensorCovGradL2Compl g 1 0 a,
      tensorCovGradL2Compl g 1 0 (vectorH1Mul g φ hφ A B hA hB ha hb b)⟫_ℝ =
    ⟪vectorL2CovariantRankOne g φ hφ B hB hb (TensorH1ComplToTensorL2 g 1 0 a),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ -
    ⟪tensorCovGradL2Compl g 1 0 a,
      vectorL2CovariantRankOne g φ hφ B hB hb (TensorH1ComplToTensorL2 g 1 0 b)⟫_ℝ := by
  rw [vectorH1Mul_covGrad, vectorH1Mul_covGrad, inner_add_left, inner_add_right,
    tensor11L2Mul_inner]
  ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
