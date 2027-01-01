/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1Kato
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Actual vector/covector metric duality on the native completions -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def flatForm (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : DifferentialForm I M 1 :=
  DifferentialForm.ofCotangent (fun x => g.inner x (X x))
    (g.contMDiff.clm_bundle_apply X.contMDiff)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma flatForm_covector (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    asCovector (flatForm g X) = metricFlat g X := by
  funext x
  ext v
  rw [asCovector_apply, flatForm, DifferentialForm.ofCotangent_apply]
  rfl

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma flatForm_norm (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    normSq g (flatForm g X) x = g.inner x (X x) (X x) := by
  simp only [normSq, covectorPair, flatForm_covector, metricFlat, sharp_flat]

private def compactFlat (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    compactForms (I := I) (M := M) 1 := by
  refine ⟨flatForm g X.val, ?_⟩
  change IsCompact (closure {x : M | flatForm g X.val x ≠ 0})
  apply (compactlySupportedSmoothTangentSections_support X).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx hz
  apply hx
  apply ContinuousAlternatingMap.ext
  intro v
  change g.inner x (X.val x) (v 0) = 0
  rw [hz]
  exact congrArg (fun l : TangentSpace I x →L[ℝ] ℝ => l (v 0)) (g.inner x).map_zero

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma hom_frame (g : SmoothRiemannianMetric I M) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner A A =
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x (A (smoothOrthoFrame g x i x)) (A (smoothOrthoFrame g x i x)) := by
  classical
  let b := smoothOrthoFrameBasis g x
  let gi : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => if i = j then 1 else 0
  have hinv : MetricInverseInBasis g x b gi := by
    intro i j
    have ho : ∀ k, g.inner x (b i) (b k) = if i = k then 1 else 0 := by
      intro k
      let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      simpa only [b, smoothOrthoFrameBasis_apply] using
        smoothOrthoFrame_orthonormal_at_center g x i k
    constructor <;> simpa [gi] using ho j
  change MetricFiberData.homFlatLinear (tangentMetricData g x).metric
    (tangentMetricData g x).metric A A = _
  rw [hom_inner_eq_basis g x b gi hinv]
  simp only [gi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  rw [show b i = smoothOrthoFrame g x i x from smoothOrthoFrameBasis_apply g x i]
  rfl

omit [SigmaCompactSpace M] in
private lemma flatForm_energy (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    connectionEnergy g (flatForm g X) x =
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun X x).toLinearMap ((LeviCivita g).toFun X x).toLinearMap := by
  rw [hom_frame]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (cotangentCov (LeviCivita g)).toFun (asCovector (flatForm g X)) x
      (smoothOrthoFrame g x i x) =
      g.inner x ((LeviCivita g).toFun X x (smoothOrthoFrame g x i x)) := by
    rw [flatForm_covector]
    ext v
    exact cotangentCov_metricDuality g (X.contMDiff.mdifferentiableAt (by simp)) _ v
  simp only [hc, covectorPair, sharp_flat, ContinuousLinearMap.coe_coe]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma form_ext {α β : DifferentialForm I M 1}
    (h : asCovector α = asCovector β) : α = β := by
  ext x v
  have hh := congrArg (fun a => a x (v 0)) h
  have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Subsingleton.elim _ _)
  simpa only [asCovector_apply, hv] using hh

private def flatLinear (g : SmoothRiemannianMetric I M) :
    Core (I := I) (M := M) →ₗ[ℝ] compactForms (I := I) (M := M) 1 where
  toFun := compactFlat g
  map_add' X Y := by
    apply Subtype.ext
    apply form_ext
    funext x
    ext v
    change g.inner x (X.val x + Y.val x) v = g.inner x (X.val x) v + g.inner x (Y.val x) v
    simp only [map_add, add_apply]
  map_smul' r X := by
    apply Subtype.ext
    apply form_ext
    funext x
    ext v
    change g.inner x (r • X.val x) v = r * g.inner x (X.val x) v
    simp only [map_smul, smul_apply, smul_eq_mul]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma flat_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (flatLinear g) := by
  intro X Y h
  apply Subtype.ext
  ext x
  apply (metricFlatMap g x).injective
  ext v
  exact congrArg (fun α : compactForms (I := I) (M := M) 1 => asCovector α.val x v) h

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma raise_support (g : SmoothRiemannianMetric I M)
    (α : compactForms (I := I) (M := M) 1) :
    HasCompactSupport (fun x => raiseForm g α.val x) := by
  apply α.property.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx hz
  apply hx
  have hzero : asCovector α.val x = 0 := by
    ext v
    rw [asCovector_apply, hz]
    rfl
  change metricSharp g x (asCovector α.val x).toLinearMap = 0
  rw [hzero]
  exact map_zero (metricFlatMap g x).symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma flat_surjective (g : SmoothRiemannianMetric I M) :
    Function.Surjective (flatLinear g) := by
  intro α
  refine ⟨⟨raiseForm g α.val, raise_support g α⟩, ?_⟩
  apply Subtype.ext
  apply form_ext
  change asCovector (flatForm g (raiseForm g α.val)) = asCovector α.val
  rw [flatForm_covector]
  exact metricFlat_raiseForm g α.val

private def flatEquiv (g : SmoothRiemannianMetric I M) :
    Core (I := I) (M := M) ≃ₗ[ℝ] compactForms (I := I) (M := M) 1 :=
  LinearEquiv.ofBijective (flatLinear g) ⟨flat_injective g, flat_surjective g⟩

private def vectorL2Lift (g : SmoothRiemannianMetric I M) :
    Core (I := I) (M := M) →ₗ[ℝ] TensorL2 1 0 g :=
  SmoothCcTensor.toL2.toLinearMap.comp (compactTangentTensorEquiv g).toLinearMap

private def vectorH1Lift (g : SmoothRiemannianMetric I M) :
    Core (I := I) (M := M) →ₗ[ℝ] TensorH1Compl g 1 0 :=
  (smoothToTensorH1Compl g 1 0).toLinearMap.comp (vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support)

private lemma flat_l2_norm (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    ‖oneL2 (ScalarComparison.baseCore g) (flatEquiv g X)‖ = ‖vectorL2Lift g X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ScalarComparison.oneL2_norm_sq, ← real_inner_self_eq_norm_sq (vectorL2Lift g X)]
  have hh := inner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X X
  change _ = ⟪(compactTangentTensorEquiv g X : TensorL2 1 0 g),
    (compactTangentTensorEquiv g X : TensorL2 1 0 g)⟫_ℝ
  rw [compactTangentTensorEquiv_apply]
  erw [hh]
  apply integral_congr_ae
  filter_upwards with x
  exact flatForm_norm g X.val x

private lemma flat_h1_norm (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    ‖ScalarComparison.connectionLiftLinear g (flatEquiv g X)‖ = ‖vectorH1Lift g X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖ScalarComparison.connectionLift g (flatEquiv g X)‖ ^ 2 = _
  rw [ScalarComparison.connectionLift_norm_sq,
    flat_l2_norm, ← real_inner_self_eq_norm_sq (vectorH1Lift g X)]
  have hv := inner_vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X X
  change ⟪vectorH1Lift g X, vectorH1Lift g X⟫_ℝ = _ at hv
  rw [hv]
  have hm := inner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X X
  have hmass : ‖vectorL2Lift g X‖ ^ 2 = ∫ x, g.inner x (X.val x) (X.val x)
      ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq]
    exact hm
  rw [hmass]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact flatForm_energy g X.val x

private def flatL2 (g : SmoothRiemannianMetric I M) :
    TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g :=
  (flatEquiv g).extendOfIsometry (vectorL2Lift g) (oneL2 (ScalarComparison.baseCore g))
    (denseRange_compactTangentTensorL2 g) (ScalarComparison.oneL2_dense g) (flat_l2_norm g)

private def flatH1 (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 1 0 ≃ₗᵢ[ℝ] TensorH1Compl g 0 1 :=
  (flatEquiv g).extendOfIsometry (vectorH1Lift g) (ScalarComparison.connectionLiftLinear g)
    (denseRange_compactTangentTensorH1 g) (ScalarComparison.connectionLift_dense g) (flat_h1_norm g)

private lemma flatL2_core (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    flatL2 g (vectorL2Lift g X) = oneL2 (ScalarComparison.baseCore g) (flatEquiv g X) :=
  LinearEquiv.extendOfIsometry_eq ..

private lemma flatH1_core (g : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    flatH1 g (vectorH1Lift g X) = ScalarComparison.connectionLift g (flatEquiv g X) :=
  LinearEquiv.extendOfIsometry_eq ..

private lemma flat_commutes (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 1 0) :
    TensorH1ComplToTensorL2 g 0 1 (flatH1 g a) = flatL2 g (TensorH1ComplToTensorL2 g 1 0 a) := by
  refine (denseRange_compactTangentTensorH1 g).induction_on a
    (isClosed_eq ((TensorH1ComplToTensorL2 g 0 1).continuous.comp (flatH1 g).continuous)
      ((flatL2 g).continuous.comp (TensorH1ComplToTensorL2 g 1 0).continuous)) ?_
  intro X
  change TensorH1ComplToTensorL2 g 0 1 (flatH1 g (vectorH1Lift g X)) = _
  rw [flatH1_core]
  change TensorH1ComplToTensorL2 g 0 1 (smoothToTensorH1Compl g 0 1 _) =
    flatL2 g (TensorH1ComplToTensorL2 g 1 0 (smoothToTensorH1Compl g 1 0 _))
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  exact (flatL2_core g X).symm

private lemma h1_norm_split (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : TensorH1Compl g r s) :
    ‖a‖ ^ 2 = ‖TensorH1ComplToTensorL2 g r s a‖ ^ 2 + ‖tensorCovGradL2Compl g r s a‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq (continuous_norm.pow 2)
      (((TensorH1ComplToTensorL2 g r s).continuous.norm.pow 2).add
        ((tensorCovGradL2Compl g r s).continuous.norm.pow 2))) ?_
  intro S
  rw [← smoothToTensorH1Compl_apply,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    SmoothCcTensorH1.norm_sq_eq_inner_self, SmoothCcTensor.norm_sq_eq_inner_self,
    SmoothCcTensor.norm_sq_eq_inner_self, tensorH1Inner_def]
  congr 1
  rw [tensorL2Inner]
  apply integral_congr_ae
  filter_upwards with x
  exact tensorCovDerivPointwiseInner_eq_tensorInnerPointwise_grad g r s S.toCcTensor S.toCcTensor x

/-- Metric duality preserves both native completions and the actual covariant energy. -/
theorem exists_vector_covector_metric_duality (g : SmoothRiemannianMetric I M) :
    ∃ F₀ : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g,
      ∃ F₁ : TensorH1Compl g 1 0 ≃ₗᵢ[ℝ] TensorH1Compl g 0 1,
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
          ∃ α : compactForms (I := I) (M := M) 1,
            asCovector α.val = metricFlat g X.val ∧
            F₀ (compactTangentTensorEquiv g X : TensorL2 1 0 g) =
              oneL2 (ScalarComparison.baseCore g) α ∧
            F₁ (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
              (compactlySupportedSmoothTangentSections I M).subtype
              compactlySupportedSmoothTangentSections_support X)) =
                ScalarComparison.connectionLift g α) ∧
        (∀ a : TensorH1Compl g 1 0,
          TensorH1ComplToTensorL2 g 0 1 (F₁ a) = F₀ (TensorH1ComplToTensorL2 g 1 0 a)) ∧
        (∀ a : TensorH1Compl g 1 0,
          ‖tensorCovGradL2Compl g 0 1 (F₁ a)‖ = ‖tensorCovGradL2Compl g 1 0 a‖) := by
  refine ⟨flatL2 g, flatH1 g, ?_, flat_commutes g, ?_⟩
  · intro X
    exact ⟨flatEquiv g X, flatForm_covector g X.val, flatL2_core g X, flatH1_core g X⟩
  · intro a
    have hv := h1_norm_split g 1 0 a
    have hc := h1_norm_split g 0 1 (flatH1 g a)
    rw [(flatH1 g).norm_map, flat_commutes, (flatL2 g).norm_map] at hc
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hv, hc]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
