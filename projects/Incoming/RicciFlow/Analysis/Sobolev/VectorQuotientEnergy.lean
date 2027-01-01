/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz
import RicciFlow.Analysis.Sobolev.VectorAdjointForm
import DifferentialGeometry.Geometry.Connection.Laplacian.ConnectionLaplacian
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport

/-!
# Native weighted Green and quotient energy

Compact-core integration by parts extends to the original vector H¹ completion.
The reciprocal multiplier gives the exact spatial energy of the actual quotient.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

private lemma hom_rank_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (A : V →ₗ[ℝ] V)
    (f : V →ₗ[ℝ] ℝ) (z u : V) (hf : ∀ v, f v = D.inner z v) :
    (MetricFiberData.hom D D).inner A (f.smulRight u) = D.inner (A z) u := by
  classical
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ D.toCore
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  let b := stdOrthonormalBasis ℝ V
  rw [MetricFiberData.hom_inner, MetricFiberData.metric_adjoint_eq_adjoint,
    MetricFiberData.trace_adjoint_comp_eq_sum_inner]
  simp only [LinearMap.smulRight_apply, real_inner_smul_right, hf, ← D.toCore_inner]
  have hz := b.sum_repr z
  have hsum : (∑ i, ⟪z, b i⟫_ℝ • b i) = z := by
    simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using hz
  calc
    _ = ⟪A (∑ i, ⟪z, b i⟫_ℝ • b i), u⟫_ℝ := by
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, b]
    _ = _ := by rw [hsum]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private abbrev coreEnergy (g : SmoothRiemannianMetric I M)
    (U V : Core (I := I) (M := M)) (x : M) :=
  (MetricFiberData.hom (tangentMetricData g x).metric (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun U.val x).toLinearMap ((LeviCivita g).toFun V.val x).toLinearMap

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma core_product (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) (x : M) :
    coreEnergy g U (compactTangentMul φ hφ U) x = φ x * coreEnergy g U U x +
      g.inner x ((LeviCivita g).toFun U.val x (gradFun g φ x)) (U.val x) := by
  have hr := hom_rank_pair (tangentMetricData g x).metric
    ((LeviCivita g).toFun U.val x).toLinearMap (mvfderiv I φ x).toLinearMap
    (gradFun g φ x) (U.val x) (fun v => (inner_gradFun g φ x v).symm)
  change (MetricFiberData.hom (tangentMetricData g x).metric
    (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun U.val x).toLinearMap
    ((mvfderiv I φ x).smulRight (U.val x)).toLinearMap =
    g.inner x ((LeviCivita g).toFun U.val x (gradFun g φ x)) (U.val x) at hr
  dsimp only [coreEnergy]
  rw [compactTangentMul_covariant]
  change (MetricFiberData.hom _ _).inner _
    (((mvfderiv I φ x).smulRight (U.val x)).toLinearMap +
      φ x • ((LeviCivita g).toFun U.val x).toLinearMap) = _
  simp only [MetricFiberData.inner, map_add, map_smul, smul_eq_mul] at hr ⊢
  linarith

private lemma core_green (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A C : ℝ)
    (ha : ∀ x, |φ x| ≤ A) (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C)
    (U : Core (I := I) (M := M)) :
    (∫ x, coreEnergy g U (compactTangentMul φ hφ U) x ∂riemannianVolumeMeasure I M g) =
      (∫ x, φ x * coreEnergy g U U x ∂riemannianVolumeMeasure I M g) -
      (1 / 2 : ℝ) * ∫ x, ΔG g ⟨φ, hφ⟩ x * g.inner x (U.val x) (U.val x)
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let n := fun x => g.inner x (U.val x) (U.val x)
  let q := fun x => g.inner x ((LeviCivita g).toFun U.val x (gradFun g φ x)) (U.val x)
  have hi (V : Core (I := I) (M := M)) : Integrable (coreEnergy g U V) μ :=
    integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U V
  have hw : Integrable (fun x => φ x * coreEnergy g U U x) μ :=
    (hi U).bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ ha)
  have hm : Integrable (fun x => ΔG g ⟨φ, hφ⟩ x * n x) μ :=
    (integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U U).bdd_mul
      (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.aestronglyMeasurable (ae_of_all _ hc)
  have hq : Integrable q μ := by
    apply ((hi (compactTangentMul φ hφ U)).sub hw).congr
    filter_upwards [] with x
    dsimp only [Pi.sub_apply]
    rw [core_product]
    dsimp only [q]
    ring
  have hn : ContMDiff I 𝓘(ℝ) ∞ n := contMDiff_g_inner_of_smooth_sections g U.val U.val
  have hnc : HasCompactSupport n := by
    apply U.property.mono
    intro x hx hz
    apply hx
    have hz' : U.val x = 0 := by
      apply (tangentSpaceModelContinuousLinearEquiv x).injective
      simpa only [map_zero] using hz
    simp only [n, hz', map_zero]
  let X := smoothSmul n hn (gradG g ⟨φ, hφ⟩)
  have hX : HasCompactSupport (X : ∀ x, TangentSpace I x) := hnc.smul_right
  have hd (x : M) : divergenceG g X x = ΔG g ⟨φ, hφ⟩ x * n x + 2 * q x := by
    rw [divergence_g_smoothSmul]
    have hn' := mvfderiv_inner_self g U.val.contMDiff x (gradFun g φ x)
    change n x * ΔG g ⟨φ, hφ⟩ x + mvfderiv I n x (gradFun g φ x) = _
    rw [hn']
    dsimp only [q]
    ring
  have hz := integral_divergence_eq_zero_of_hasCompactSupport g X hX
  have he : (∫ x, divergenceG g X x ∂μ) =
      (∫ x, ΔG g ⟨φ, hφ⟩ x * n x ∂μ) + 2 * ∫ x, q x ∂μ := by
    simp_rw [hd]
    rw [integral_add hm (hq.const_mul 2), integral_const_mul]
  have hp : (∫ x, coreEnergy g U (compactTangentMul φ hφ U) x ∂μ) =
      (∫ x, φ x * coreEnergy g U U x ∂μ) + ∫ x, q x ∂μ := by
    simp_rw [core_product]
    exact integral_add hw hq
  change (∫ x, coreEnergy g U (compactTangentMul φ hφ U) x ∂μ) = _
  linarith

omit [SigmaCompactSpace M] in
private lemma covariant_pair (g : SmoothRiemannianMetric I M)
    (U V : Core (I := I) (M := M)) (x : M) :
    tensorInnerPointwise g 1 1 x ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x)
      ((covGrad g 1 0 (compactTangentTensorEquiv g V)).toFun x) = coreEnergy g U V x := by
  change tensorInnerPointwise g 1 (0 + 1) x
    (TensorRSSpace.toModel ((covGrad g 1 0 (compactTangentTensorEquiv g U)).toSection x))
    (TensorRSSpace.toModel ((covGrad g 1 0 (compactTangentTensorEquiv g V)).toSection x)) = _
  rw [← tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad]
  exact tensorCovDerivPointwiseInner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V x

private lemma weighted_gradient_core (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ)
    (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (U : Core (I := I) (M := M)) :
    let a := smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩
    ⟪tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 a),
      tensorCovGradL2Compl g 1 0 a⟫_ℝ =
      ∫ x, φ x * coreEnergy g U U x ∂riemannianVolumeMeasure I M g := by
  dsimp only
  rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, tensor11L2Mul_core,
    UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  have hs : (scalarSmul g 1 1 ⟨φ, hφ⟩
      (covGrad g 1 0 (compactTangentTensorEquiv g U))).toFun x =
      φ x • (covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x :=
    scalarSmul_toFun_apply g 1 1 ⟨φ, hφ⟩ _ x
  rw [hs, tensorInnerPointwise_smul_left, covariant_pair]

omit [I.Boundaryless] in
private lemma weighted_mass_core (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ)
    (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (U : Core (I := I) (M := M)) :
    ⟪vectorL2Mul g φ hφ A hA ha (compactTangentTensorEquiv g U : TensorL2 1 0 g),
      (compactTangentTensorEquiv g U : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, φ x * g.inner x (U.val x) (U.val x) ∂riemannianVolumeMeasure I M g := by
  rw [vectorL2Mul_core]
  change ⟪(vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support (compactTangentMul φ hφ U) : TensorL2 1 0 g),
    (vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U : TensorL2 1 0 g)⟫_ℝ = _
  refine (inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support (compactTangentMul φ hφ U) U).trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  change g.inner x (φ x • U.val x) (U.val x) = _
  rw [map_smul]
  rfl

/-- Weighted Green identity on the original vector H¹ completion. -/
theorem vectorH1_weighted_green (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C) (a : TensorH1Compl g 1 0) :
    vectorH1Energy g a (vectorH1Mul g φ hφ A B hA hB ha hb a) =
      ⟪tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 a),
        tensorCovGradL2Compl g 1 0 a⟫_ℝ -
      (1 / 2 : ℝ) * ⟪vectorL2Mul g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩)
        C hC hc (TensorH1ComplToTensorL2 g 1 0 a), TensorH1ComplToTensorL2 g 1 0 a⟫_ℝ := by
  refine (denseRange_compactTangentTensorH1 g).induction_on a ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro U
  let a₀ := smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩
  change vectorH1Energy g a₀ (vectorH1Mul g φ hφ A B hA hB ha hb a₀) =
    ⟪tensor11L2Mul g φ hφ A hA ha (tensorCovGradL2Compl g 1 0 a₀),
      tensorCovGradL2Compl g 1 0 a₀⟫_ℝ -
      (1 / 2 : ℝ) * ⟪vectorL2Mul g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩)
        C hC hc (TensorH1ComplToTensorL2 g 1 0 a₀), TensorH1ComplToTensorL2 g 1 0 a₀⟫_ℝ
  dsimp only [a₀]
  rw [vectorH1Mul_core, weighted_gradient_core g φ hφ A hA ha U,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    weighted_mass_core g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩) C hC hc U]
  have he := (vectorH1Energy_core g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U (compactTangentMul φ hφ U)).2
  exact he.trans (core_green g φ hφ A C ha hc U)

omit [I.Boundaryless] in
private lemma tensor_weight_nonneg (g : SmoothRiemannianMetric I M)
    (k : M → ℝ) (hk : ContMDiff I 𝓘(ℝ) ∞ k) (A : ℝ)
    (hA : 0 ≤ A) (ha : ∀ x, |k x| ≤ A) (hpos : ∀ x, 0 ≤ k x)
    (z : TensorL2 1 1 g) : 0 ≤ ⟪tensor11L2Mul g k hk A hA ha z, z⟫_ℝ := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_le continuous_const
      ((tensor11L2Mul g k hk A hA ha).continuous.inner continuous_id)) ?_
  intro S
  rw [tensor11L2Mul_core, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_nonneg
  intro x
  have hs : (scalarSmul g 1 1 ⟨k, hk⟩ S).toFun x = k x • S.toFun x :=
    scalarSmul_toFun_apply g 1 1 ⟨k, hk⟩ S x
  change 0 ≤ tensorInnerPointwise g 1 1 x ((scalarSmul g 1 1 ⟨k, hk⟩ S).toFun x) (S.toFun x)
  rw [hs, tensorInnerPointwise_smul_left]
  exact mul_nonneg (hpos x) (tensorInnerPointwise_nonneg g 1 1 x (S.toFun x))

private lemma reciprocal_mul (g : SmoothRiemannianMetric I M)
    (k : M → ℝ) (hk : ContMDiff I 𝓘(ℝ) ∞ k) (hpos : ∀ x, 0 < k x)
    (A B Ai Bi : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
    (ha : ∀ x, |k x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g k x) (gradFun g k x)) ≤ B)
    (hai : ∀ x, |(k x)⁻¹| ≤ Ai)
    (hbi : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => (k y)⁻¹) x)
      (gradFun g (fun y => (k y)⁻¹) x)) ≤ Bi) (a : TensorH1Compl g 1 0) :
    vectorH1Mul g k hk A B hA hB ha hb
      (vectorH1Mul g (fun x => (k x)⁻¹) (hk.inv₀ (fun x => (hpos x).ne'))
        Ai Bi hAi hBi hai hbi a) = a := by
  refine (denseRange_compactTangentTensorH1 g).induction_on a
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro U
  change vectorH1Mul g k hk A B hA hB ha hb
    (vectorH1Mul g (fun x => (k x)⁻¹) (hk.inv₀ (fun x => (hpos x).ne'))
      Ai Bi hAi hBi hai hbi (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩)) =
    smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩
  rw [vectorH1Mul_core, vectorH1Mul_core]
  have hU : compactTangentMul k hk (compactTangentMul (fun x => (k x)⁻¹)
      (hk.inv₀ (fun x => (hpos x).ne')) U) = U := by
    ext x
    change k x • ((k x)⁻¹ • U.val x) = U.val x
    rw [smul_smul, mul_inv_cancel₀ (hpos x).ne', one_smul]
  rw [hU]

/-- Exact nonnegative k-weighted covariant energy of the original H¹ quotient. -/
theorem vectorH1_quotient_energy (g : SmoothRiemannianMetric I M)
    (k : M → ℝ) (hk : ContMDiff I 𝓘(ℝ) ∞ k) (hpos : ∀ x, 0 < k x)
    (A B C Ai Bi : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi)
    (ha : ∀ x, |k x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g k x) (gradFun g k x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨k, hk⟩ x| ≤ C)
    (hai : ∀ x, |(k x)⁻¹| ≤ Ai)
    (hbi : ∀ x, Real.sqrt (g.inner x (gradFun g (fun y => (k y)⁻¹) x)
      (gradFun g (fun y => (k y)⁻¹) x)) ≤ Bi) (a : TensorH1Compl g 1 0) :
    let b := vectorH1Mul g (fun x => (k x)⁻¹) (hk.inv₀ (fun x => (hpos x).ne'))
      Ai Bi hAi hBi hai hbi a
    let Q := ⟪tensor11L2Mul g k hk A hA ha (tensorCovGradL2Compl g 1 0 b),
      tensorCovGradL2Compl g 1 0 b⟫_ℝ
    0 ≤ Q ∧ Q = vectorH1Energy g a b +
      (1 / 2 : ℝ) * ⟪vectorL2Mul g (ΔG g ⟨k, hk⟩) (Δ_g_contMDiff g ⟨k, hk⟩)
        C hC hc (TensorH1ComplToTensorL2 g 1 0 b), TensorH1ComplToTensorL2 g 1 0 b⟫_ℝ := by
  dsimp only
  let b := vectorH1Mul g (fun x => (k x)⁻¹) (hk.inv₀ (fun x => (hpos x).ne'))
    Ai Bi hAi hBi hai hbi a
  refine ⟨tensor_weight_nonneg g k hk A hA ha (fun x => (hpos x).le) _, ?_⟩
  have hgreen := vectorH1_weighted_green g k hk A B C hA hB hC ha hb hc b
  have hinv := reciprocal_mul g k hk hpos A B Ai Bi hA hB hAi hBi ha hb hai hbi a
  change vectorH1Mul g k hk A B hA hB ha hb b = a at hinv
  rw [hinv, vectorH1Energy_symm g b a] at hgreen
  linarith

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
