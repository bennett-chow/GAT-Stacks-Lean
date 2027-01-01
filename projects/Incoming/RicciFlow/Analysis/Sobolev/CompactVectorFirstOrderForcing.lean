/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactTensorL2Contraction
import RicciFlow.Analysis.Sobolev.VectorAdjointGeneratorLeibniz
import RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing
import DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.CompactInclusion

/-! # Actual L2 first-order forcing and its compact geometric Green identity -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The mixed geometric derivative term is a bounded physical scalar L2 forcing on vector H1. -/
def compactVectorFirstOrderForcingContract (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) : Prop :=
  let TG := compactTangentTensorEquiv g Γ
  let TA := compactTangentTensorEquiv g A
  let B := (2 : ℝ) • vectorWeakConnectionCoreOutput g TG - TA
  ∃ C : ℝ, 0 ≤ C ∧
    ∃! F : TensorH1Compl g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g),
      (∀ U : SmoothCcTensor g 1 0,
        F (smoothToTensorH1Compl g 1 0 ⟨U⟩) =ᵐ[riemannianVolumeMeasure I M g]
          fun x => tensorInnerPointwise g 1 0 x (B.toFun x) (U.toFun x) -
            2 * tensorInnerPointwise g 1 1 x ((covGrad g 1 0 TG).toFun x)
              ((covGrad g 1 0 U).toFun x)) ∧
      ‖F‖ ≤ C ∧
      ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (_hc : HasCompactSupport φ),
        ∃ hφL : MemLp φ 2 (riemannianVolumeMeasure I M g),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x, Y.val x = (LeviCivita g).toFun Γ.val x (gradFun g φ x)) ∧
          (∀ x, Y.val x = vectorReconstructionAt x
            ((TensorRSNabla.tensorRSCovariantDerivative I M 1 0 (LeviCivita g)).toFun
              (fun y => TG.toSection y) x (gradientFun g φ x))) ∧
          (tsupport (Y.val : ∀ x, TangentSpace I x) ⊆
            tsupport (Γ.val : ∀ x, TangentSpace I x)) ∧
          ∀ u : TensorH1Compl g 1 0,
            ⟪F u, hφL.toLp φ⟫_ℝ =
              -⟪TensorH1ComplToTensorL2 g 1 0 u,
                (compactTangentTensorEquiv g (compactTangentMul φ hφ A) : TensorL2 1 0 g)⟫_ℝ +
              2 * ⟪TensorH1ComplToTensorL2 g 1 0 u,
                (compactTangentTensorEquiv g Y : TensorL2 1 0 g)⟫_ℝ

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def contractL2 (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) : TensorL2 r s g →L[ℝ] Lp ℝ 2
      (riemannianVolumeMeasure I M g) :=
  (compact_tensor_l2_contraction g r s T).2.choose

omit [I.Boundaryless] in
private lemma contractL2_core (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T U : SmoothCcTensor g r s) : contractL2 g r s T (U : TensorL2 r s g) =ᵐ[
      riemannianVolumeMeasure I M g]
        fun x => tensorInnerPointwise g r s x (T.toFun x) (U.toFun x) :=
  (compact_tensor_l2_contraction g r s T).2.choose_spec.1.1 U

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma scalar_toFun (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (T : SmoothCcTensor g r s) (x : M) :
    (scalarSmul g r s ⟨φ, hφ⟩ T).toFun x = φ x • T.toFun x :=
  scalarSmul_toFun_apply g r s ⟨φ, hφ⟩ T x

omit [I.Boundaryless] in
private lemma contraction_scalar_pair (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφL : MemLp φ 2 (riemannianVolumeMeasure I M g)) (u : TensorL2 r s g) :
    ⟪contractL2 g r s T u, hφL.toLp φ⟫_ℝ =
      ⟪u, (scalarSmul g r s ⟨φ, hφ⟩ T : TensorL2 r s g)⟫_ℝ := by
  refine UniformSpace.Completion.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [L2.inner_def, UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [contractL2_core g r s T U, hφL.coeFn_toLp] with x hx hfx
  rw [hx, hfx]
  rw [scalar_toFun, tensorInnerPointwise_smul_right]
  change φ x * tensorInnerPointwise g r s x (T.toFun x) (U.toFun x) = _
  rw [tensorInnerPointwise_symm g r s x (U.toFun x) (T.toFun x)]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma covariant_zero_off (g : SmoothRiemannianMetric I M)
    (Γ : Core (I := I) (M := M)) {x : M}
    (hx : x ∉ tsupport (Γ.val : ∀ x, TangentSpace I x)) :
    (LeviCivita g).toFun Γ.val x = 0 := by
  have hn := (isClosed_tsupport (Γ.val : ∀ x, TangentSpace I x)).isOpen_compl.mem_nhds hx
  have he : ∀ᶠ y in 𝓝 x, Γ.val y = (0 : TangentSpace I y) := by
    filter_upwards [hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    Γ.val.mdifferentiableAt
    (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).mdifferentiableAt Filter.univ_mem he
  exact hc.trans ((LeviCivita g).isCovariantDerivativeOnUniv.zero (by trivial))

private def directional (g : SmoothRiemannianMetric I M)
    (Γ : Core (I := I) (M := M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    Core (I := I) (M := M) := by
  let Z := gradG g ⟨φ, hφ⟩
  have hs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, (LeviCivita g).toFun Γ.val x (Z x)⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp (covApply_contMDiffOn (cov := LeviCivita g) Z.contMDiff
      (by simpa using Γ.val.contMDiff))
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨_, hs⟩
  have hc : HasCompactSupport (Y : ∀ x, TangentSpace I x) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (compactlySupportedSmoothTangentSections_support Γ)
    intro x hx
    by_contra hn
    apply hx
    change (LeviCivita g).toFun Γ.val x (Z x) = 0
    rw [covariant_zero_off g Γ hn]
    rfl
  refine ⟨Y, ?_⟩
  apply hc.mono
  intro x hx hz
  apply hx
  change tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x) = 0
  exact (congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
    (show Y x = (0 : TangentSpace I x) from hz)).trans (map_zero _)

omit [SigmaCompactSpace M] in
private lemma directional_support (g : SmoothRiemannianMetric I M)
    (Γ : Core (I := I) (M := M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    tsupport ((directional g Γ φ hφ).val : ∀ x, TangentSpace I x) ⊆
      tsupport (Γ.val : ∀ x, TangentSpace I x) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  change (LeviCivita g).toFun Γ.val x (gradFun g φ x) = 0
  rw [covariant_zero_off g Γ hn]
  rfl

omit [SigmaCompactSpace M] in
private lemma directional_tensor (g : SmoothRiemannianMetric I M)
    (Γ : Core (I := I) (M := M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
    (directional g Γ φ hφ).val x = vectorReconstructionAt x
      ((TensorRSNabla.tensorRSCovariantDerivative I M 1 0 (LeviCivita g)).toFun
        (fun y => (compactTangentTensorEquiv g Γ).toSection y) x (gradientFun g φ x)) := by
  change (LeviCivita g).toFun Γ.val x (gradFun g φ x) = vectorReconstructionAt x
    ((TensorRSNabla.tensorRSCovariantDerivative I M 1 0 (LeviCivita g)).toFun
      (fun y => covectorEvaluationField Γ.val y) x (gradientFun g φ x))
  rw [tensorRSCovariantDerivative_covectorEvaluationField]
  exact ((vectorEvaluationEquiv x).symm_apply_apply _).symm

private lemma hom_rankOne {V : Type*} [AddCommGroup V] [Module ℝ V]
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
  simp only [LinearMap.smulRight_apply, real_inner_smul_right]
  simp_rw [hf, ← D.toCore_inner]
  have he := congrArg (fun v => ⟪A v, u⟫_ℝ) (b.sum_repr' z)
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left] at he
  simpa only [b, real_inner_comm z] using he

private lemma connection_green (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 1 0) (a : TensorH1Compl g 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 a, (covGrad g 1 0 T : TensorL2 1 1 g)⟫_ℝ =
      ⟪TensorH1ComplToTensorL2 g 1 0 a,
        (vectorWeakConnectionCoreOutput g T : TensorL2 1 0 g)⟫_ℝ := by
  obtain ⟨hT, hK⟩ := vectorWeakConnectionLaplacian_core g T
  obtain ⟨b, hb, _⟩ := vectorWeakConnectionLaplacian_unique_lift g ⟨(T : TensorL2 1 0 g), hT⟩
  have he : b = smoothToTensorH1Compl g 1 0 ⟨T⟩ :=
    vectorH1ToTensorL2_injective g (hb.1.trans
      (TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 1 0 ⟨T⟩).symm)
  have hh := hb.2.1 a
  rw [he, tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe, hK] at hh
  exact (real_inner_comm _ _).trans (hh.trans (real_inner_comm _ _))

section
open private covariant_pair from RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz
omit [SigmaCompactSpace M]
private lemma mixed_rankOne (g : SmoothRiemannianMetric I M)
    (Γ U : Core (I := I) (M := M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
    tensorInnerPointwise g 1 1 x ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x)
      ((compactTangentCovariantRankOne g φ hφ U).toFun x) =
        g.inner x ((directional g Γ φ hφ).val x) (U.val x) := by
  let V := compactTangentMul φ hφ U
  let G := (covGrad g 1 0 (compactTangentTensorEquiv g U)).toFun x
  have he : (compactTangentCovariantRankOne g φ hφ U).toFun x =
      (covGrad g 1 0 (compactTangentTensorEquiv g V)).toFun x - φ x • G := by
    change (covGrad g 1 0 (compactTangentTensorEquiv g V) -
      scalarSmul g 1 1 ⟨φ, hφ⟩ (covGrad g 1 0 (compactTangentTensorEquiv g U))).toFun x = _
    rw [SmoothCcTensor.toFun_sub, Pi.sub_apply, scalar_toFun]
  rw [he, sub_eq_add_neg, ← neg_one_smul ℝ (φ x • G), smul_smul]
  simp only [tensorInnerPointwise_add_right, tensorInnerPointwise_smul_right]
  dsimp only [G]
  rw [covariant_pair, covariant_pair]
  let D := (tangentMetricData g x).metric
  let a := ((LeviCivita g).toFun Γ.val x).toLinearMap
  let b := ((LeviCivita g).toFun U.val x).toLinearMap
  have hr := hom_rankOne D a (mvfderiv I φ x).toLinearMap (gradFun g φ x) (U.val x)
    (fun v => (inner_gradFun g φ x v).symm)
  dsimp only [V]
  rw [compactTangentMul_covariant]
  change (MetricFiberData.hom D D).inner a
    ((mvfderiv I φ x).toLinearMap.smulRight (U.val x) + φ x • b) +
    (-1 * φ x) * (MetricFiberData.hom D D).inner a b = D.inner (a (gradFun g φ x)) (U.val x)
  simp only [MetricFiberData.inner, map_add, map_smul, smul_eq_mul] at hr ⊢
  linarith
end

private lemma completed_rankOne_pair (g : SmoothRiemannianMetric I M)
    (Γ : Core (I := I) (M := M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (w : TensorL2 1 0 g) :
    ⟪vectorL2CovariantRankOne g φ hφ B hB hb w,
      (covGrad g 1 0 (compactTangentTensorEquiv g Γ) : TensorL2 1 1 g)⟫_ℝ =
        ⟪w, (compactTangentTensorEquiv g (directional g Γ φ hφ) : TensorL2 1 0 g)⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 g).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [vectorL2CovariantRankOne_core, UniformSpace.Completion.inner_coe,
    UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [tensorInnerPointwise_symm, mixed_rankOne]
  change _ = tensorInnerPointwise g 1 0 x
    (TensorRSSpace.toModel ((compactTangentTensorEquiv g U).toSection x))
    (TensorRSSpace.toModel ((compactTangentTensorEquiv g (directional g Γ φ hφ)).toSection x))
  exact (g.symm x _ _).trans
    (tensorInnerPointwise_interiorProduct_zero g x (U.val x)
      ((directional g Γ φ hφ).val x)).symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma tensor_scalar_core (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (U : Core (I := I) (M := M)) :
    scalarSmul g 1 0 ⟨φ, hφ⟩ (compactTangentTensorEquiv g U) =
      compactTangentTensorEquiv g (compactTangentMul φ hφ U) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  exact ((vectorEvaluationEquiv x).map_smul (φ x) (U.val x)).symm

omit [I.Boundaryless] in
private lemma vector_mul_tensor_core (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (T : SmoothCcTensor g 1 0) :
    vectorL2Mul g φ hφ A hA ha (T : TensorL2 1 0 g) =
      (scalarSmul g 1 0 ⟨φ, hφ⟩ T : TensorL2 1 0 g) := by
  obtain ⟨U, rfl⟩ := (compactTangentTensorEquiv g).surjective T
  rw [vectorL2Mul_core, tensor_scalar_core]

private def forcing (g : SmoothRiemannianMetric I M) (Γ A : Core (I := I) (M := M)) :
    TensorH1Compl g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (contractL2 g 1 0 ((2 : ℝ) • vectorWeakConnectionCoreOutput g
    (compactTangentTensorEquiv g Γ) - compactTangentTensorEquiv g A)).comp
      (TensorH1ComplToTensorL2 g 1 0) -
    (2 : ℝ) • (contractL2 g 1 1 (covGrad g 1 0 (compactTangentTensorEquiv g Γ))).comp
      (tensorCovGradL2Compl g 1 0)

private lemma forcing_core (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) (U : SmoothCcTensor g 1 0) :
    forcing g Γ A (smoothToTensorH1Compl g 1 0 ⟨U⟩) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => tensorInnerPointwise g 1 0 x
        (((2 : ℝ) • vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ) -
          compactTangentTensorEquiv g A).toFun x) (U.toFun x) -
        2 * tensorInnerPointwise g 1 1 x
          ((covGrad g 1 0 (compactTangentTensorEquiv g Γ)).toFun x)
          ((covGrad g 1 0 U).toFun x) := by
  change (contractL2 g 1 0 _ (TensorH1ComplToTensorL2 g 1 0 _) -
    (2 : ℝ) • contractL2 g 1 1 _ (tensorCovGradL2Compl g 1 0 _)) =ᵐ[_] _
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe]
  filter_upwards [Lp.coeFn_sub (contractL2 g 1 0 _ (U : TensorL2 1 0 g))
    ((2 : ℝ) • contractL2 g 1 1 _ (covGrad g 1 0 U : TensorL2 1 1 g)),
    Lp.coeFn_smul (2 : ℝ) (contractL2 g 1 1 _ (covGrad g 1 0 U : TensorL2 1 1 g)),
    contractL2_core g 1 0 _ U, contractL2_core g 1 1 _ (covGrad g 1 0 U)]
    with x hs hm h0 h1
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, h0, h1, smul_eq_mul]

private lemma green_multiplier (g : SmoothRiemannianMetric I M)
    (Γ : Core (I := I) (M := M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (a : TensorH1Compl g 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 a,
      (scalarSmul g 1 1 ⟨φ, hφ⟩ (covGrad g 1 0 (compactTangentTensorEquiv g Γ)) :
        TensorL2 1 1 g)⟫_ℝ +
      ⟪TensorH1ComplToTensorL2 g 1 0 a,
        (compactTangentTensorEquiv g (directional g Γ φ hφ) : TensorL2 1 0 g)⟫_ℝ =
      ⟪TensorH1ComplToTensorL2 g 1 0 a,
        (scalarSmul g 1 0 ⟨φ, hφ⟩
          (vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ)) :
            TensorL2 1 0 g)⟫_ℝ := by
  obtain ⟨A, B, hA, hB, ha, hb⟩ := exists_vectorMultiplier_bounds_of_compactSupport g φ hφ hc
  have h := connection_green g (compactTangentTensorEquiv g Γ)
    (vectorH1Mul g φ hφ A B hA hB ha hb a)
  rw [vectorH1Mul_covGrad, inner_add_left, tensor11L2Mul_inner, tensor11L2Mul_core,
    completed_rankOne_pair] at h
  have hm := congrArg (fun L : TensorH1Compl g 1 0 →L[ℝ] TensorL2 1 0 g => L a)
    (vectorH1Mul_toL2 g φ hφ A B hA hB ha hb)
  change TensorH1ComplToTensorL2 g 1 0 (vectorH1Mul g φ hφ A B hA hB ha hb a) =
    vectorL2Mul g φ hφ A hA ha (TensorH1ComplToTensorL2 g 1 0 a) at hm
  rw [hm, vectorL2Mul_pairing_symm, vector_mul_tensor_core] at h
  exact h

private lemma forcing_pair (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (hφL : MemLp φ 2 (riemannianVolumeMeasure I M g))
    (u : TensorH1Compl g 1 0) :
    ⟪forcing g Γ A u, hφL.toLp φ⟫_ℝ =
      -⟪TensorH1ComplToTensorL2 g 1 0 u,
        (compactTangentTensorEquiv g (compactTangentMul φ hφ A) : TensorL2 1 0 g)⟫_ℝ +
      2 * ⟪TensorH1ComplToTensorL2 g 1 0 u,
        (compactTangentTensorEquiv g (directional g Γ φ hφ) : TensorL2 1 0 g)⟫_ℝ := by
  let K := vectorWeakConnectionCoreOutput g (compactTangentTensorEquiv g Γ)
  have he : scalarSmul g 1 0 ⟨φ, hφ⟩ ((2 : ℝ) • K - compactTangentTensorEquiv g A) =
      (2 : ℝ) • scalarSmul g 1 0 ⟨φ, hφ⟩ K -
        scalarSmul g 1 0 ⟨φ, hφ⟩ (compactTangentTensorEquiv g A) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    exact (smul_sub (φ x) ((2 : ℝ) • K.toSection x)
      ((compactTangentTensorEquiv g A).toSection x)).trans
        (congrArg (fun v => v - φ x • (compactTangentTensorEquiv g A).toSection x)
          (smul_comm (φ x) (2 : ℝ) (K.toSection x)))
  change ⟪contractL2 g 1 0 _ (TensorH1ComplToTensorL2 g 1 0 u) -
    (2 : ℝ) • contractL2 g 1 1 _ (tensorCovGradL2Compl g 1 0 u), hφL.toLp φ⟫_ℝ = _
  rw [inner_sub_left, real_inner_smul_left,
    contraction_scalar_pair g 1 0 _ φ hφ hφL, contraction_scalar_pair g 1 1 _ φ hφ hφL]
  change ⟪TensorH1ComplToTensorL2 g 1 0 u,
    (scalarSmul g 1 0 ⟨φ, hφ⟩ ((2 : ℝ) • K - compactTangentTensorEquiv g A) :
      TensorL2 1 0 g)⟫_ℝ - _ = _
  rw [he, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_smul,
    inner_sub_right, real_inner_smul_right, tensor_scalar_core]
  have hg := green_multiplier g Γ φ hφ hc u
  change _ + _ = ⟪TensorH1ComplToTensorL2 g 1 0 u,
    (scalarSmul g 1 0 ⟨φ, hφ⟩ K : TensorL2 1 0 g)⟫_ℝ at hg
  have halg (p q r s : ℝ) (h : p + q = r) : 2 * r - s - 2 * p = -s + 2 * q := by
    linarith
  exact halg _ _ _ _ hg

/-- The actual compact geometric first-order term is a uniquely determined L2 forcing on H1. -/
theorem compact_vector_first_order_forcing (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    compactVectorFirstOrderForcingContract g Γ A := by
  refine ⟨‖forcing g Γ A‖, norm_nonneg _, forcing g Γ A, ⟨forcing_core g Γ A, le_rfl, ?_⟩, ?_⟩
  · intro φ hφ hc
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
    have hφL : MemLp φ 2 (riemannianVolumeMeasure I M g) :=
      hφ.continuous.memLp_of_hasCompactSupport hc
    exact ⟨hφL, directional g Γ φ hφ, fun _ => rfl, directional_tensor g Γ φ hφ,
      directional_support g Γ φ hφ, forcing_pair g Γ A φ hφ hc hφL⟩
  · intro F hF
    apply ContinuousLinearMap.ext
    intro u
    refine (denseRange_smoothToTensorH1Compl g 1 0).induction_on u
      (isClosed_eq F.continuous (forcing g Γ A).continuous) ?_
    intro U
    cases U with
    | mk U => exact Lp.ext ((hF.1 U).trans (forcing_core g Γ A U).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
