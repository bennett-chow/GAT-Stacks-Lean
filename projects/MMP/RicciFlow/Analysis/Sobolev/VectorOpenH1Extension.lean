/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorOpenExtension
import RicciFlow.Analysis.Sobolev.VectorH1CutoffLocalization
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype

/-! # Native vector H1 extension and actual covariant energy -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩


private def compactExtension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  exact ((exists_unique_native_vector_open_extension g U).choose_spec.1.1 X).choose

private lemma compactExtension_eq (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) (x : M) :
    (compactExtension g U X).val x = extendOpenTangentField U X.val x := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  exact ((exists_unique_native_vector_open_extension g U).choose_spec.1.1 X).choose_spec.1 x

private lemma extension_on (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) (x : U) :
    (compactExtension g U X).val (x : M) = X.val x := by
  rw [compactExtension_eq, extendOpenTangentField_apply, mfderiv_subtype_val_apply]

private lemma extension_off_support (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (x : M) (hx : x ∉ (Subtype.val : U → M) '' tsupport X.val) :
    (compactExtension g U X).val x = 0 := by
  classical
  rw [compactExtension_eq]
  by_cases hxu : x ∈ U
  · rw [show x = (↑(⟨x, hxu⟩ : U) : M) from rfl, extendOpenTangentField_apply,
      mfderiv_subtype_val_apply]
    exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨⟨x, hxu⟩, h, rfl⟩)
  · simp only [extendOpenTangentField, dite_eq_right hxu]

private lemma extension_off (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (x : M) (hx : x ∉ U) : (compactExtension g U X).val x = 0 := by
  apply extension_off_support
  rintro ⟨y, _hy, rfl⟩
  exact hx y.property

private def compactExtensionLinear (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    compactlySupportedSmoothTangentSections (I := I) (M := U) →ₗ[ℝ]
      compactlySupportedSmoothTangentSections (I := I) (M := M) where
  toFun := compactExtension g U
  map_add' X Y := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    by_cases hx : x ∈ U
    · change (compactExtension g U (X + Y)).val (↑(⟨x, hx⟩ : U)) =
        (compactExtension g U X).val (↑(⟨x, hx⟩ : U)) +
          (compactExtension g U Y).val (↑(⟨x, hx⟩ : U))
      rw [extension_on, extension_on, extension_on]
      rfl
    · change (compactExtension g U (X + Y)).val x =
        (compactExtension g U X).val x + (compactExtension g U Y).val x
      rw [extension_off g U _ x hx, extension_off g U _ x hx,
        extension_off g U _ x hx, add_zero]
  map_smul' a X := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    by_cases hx : x ∈ U
    · change (compactExtension g U (a • X)).val (↑(⟨x, hx⟩ : U)) =
        a • (compactExtension g U X).val (↑(⟨x, hx⟩ : U))
      rw [extension_on, extension_on]
      rfl
    · change (compactExtension g U (a • X)).val x = a • (compactExtension g U X).val x
      rw [extension_off g U _ x hx, extension_off g U _ x hx, smul_zero]

private lemma cov_extension_on (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (x : U) (v : TangentSpace I x) :
    (LeviCivita g).toFun (compactExtension g U X).val (x : M) v =
      (LeviCivita (g.restrictOpen U)).toFun X.val x v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := metricCov_restrictOpen_globalSection g U (compactExtension g U X).val x v
  have he : restrictOpenTangentField U (compactExtension g U X).val = X.val := by
    funext y
    rw [restrictOpenTangentField_apply]
    exact extension_on g U X y
  rw [he] at h
  exact h.symm

private lemma cov_extension_off (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (x : M) (hx : x ∉ U) : (LeviCivita g).toFun (compactExtension g U X).val x = 0 := by
  let K := (Subtype.val : U → M) '' tsupport X.val
  have hK : IsCompact K :=
    (compactlySupportedSmoothTangentSections_support X).image continuous_subtype_val
  have hxK : x ∉ K := by
    rintro ⟨y, _hy, rfl⟩
    exact hx y.property
  have he : ∀ᶠ y in 𝓝 x, (compactExtension g U X).val y = (0 : ∀ y, TangentSpace I y) y := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact extension_off_support g U X y hy
  exact ((LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (compactExtension g U X).val.mdifferentiableAt
    (mdifferentiableAt_zeroSection ..) (Filter.univ_mem) he).trans
    (LeviCivita g).isCovariantDerivativeOnUniv.zero

private lemma cov_energy_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    (∫ x, (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (compactExtension g U X).val x).toLinearMap
        ((LeviCivita g).toFun (compactExtension g U Y).val x).toLinearMap
        ∂riemannianVolumeMeasure I M g) =
      ∫ x, (MetricFiberData.hom (tangentMetricData (g.restrictOpen U) x).metric
        (tangentMetricData (g.restrictOpen U) x).metric).inner
          ((LeviCivita (g.restrictOpen U)).toFun X.val x).toLinearMap
          ((LeviCivita (g.restrictOpen U)).toFun Y.val x).toLinearMap
          ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let f := fun x => (MetricFiberData.hom (tangentMetricData g x).metric
    (tangentMetricData g x).metric).inner
      ((LeviCivita g).toFun (compactExtension g U X).val x).toLinearMap
      ((LeviCivita g).toFun (compactExtension g U Y).val x).toLinearMap
  have hi : Integrable f (riemannianVolumeMeasure I M g) :=
    integrable_vectorCore_covariant g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support (compactExtension g U X)
      (compactExtension g U Y)
  have hz : ∀ x : M, x ∉ U → f x = 0 := by
    intro x hx
    dsimp only [f]
    rw [cov_extension_off g U Y x hx]
    exact ((MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).flat _).map_zero
  have hm : AEStronglyMeasurable f (Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))) := by
    rw [map_riemannianVolumeMeasure_restrictOpen g U]
    exact hi.aestronglyMeasurable.restrict
  change (∫ x, f x ∂riemannianVolumeMeasure I M g) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g U,
    integral_map continuous_subtype_val.measurable.aemeasurable hm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    have hX : ((LeviCivita g).toFun (compactExtension g U X).val (x : M)).toLinearMap =
        ((LeviCivita (g.restrictOpen U)).toFun X.val x).toLinearMap := by
      ext v
      exact cov_extension_on g U X x v
    have hY : ((LeviCivita g).toFun (compactExtension g U Y).val (x : M)).toLinearMap =
        ((LeviCivita (g.restrictOpen U)).toFun Y.val x).toLinearMap := by
      ext v
      exact cov_extension_on g U Y x v
    dsimp only [f]
    rw [hX, hY]
    rfl

private lemma extension_unique (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hY : ∀ x : M, Y.val x = extendOpenTangentField U X.val x) :
    Y = compactExtension g U X := by
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  exact (hY x).trans (compactExtension_eq g U X x).symm

private lemma l2_core (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    L (compactTangentTensorEquiv (g.restrictOpen U) X) =
      (compactTangentTensorEquiv g (compactExtension g U X) : TensorL2 1 0 g) := by
  obtain ⟨Y, hY, hLY⟩ := hL X
  rw [extension_unique g U X Y hY] at hLY
  exact hLY

private lemma mass_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    (∫ x, g.inner x ((compactExtension g U X).val x) ((compactExtension g U Y).val x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, (g.restrictOpen U).inner x (X.val x) (Y.val x)
        ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  obtain ⟨L, hL, _⟩ := exists_unique_native_vector_open_extension g U
  have hh := L.inner_map_map (compactTangentTensorEquiv (g.restrictOpen U) X)
    (compactTangentTensorEquiv (g.restrictOpen U) Y)
  rw [l2_core g U L hL.1 X, l2_core g U L hL.1 Y] at hh
  simp only [compactTangentTensorEquiv_apply] at hh
  erw [inner_vectorCoreToTensor, inner_vectorCoreToTensor] at hh
  exact hh

private def tangentLift (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    TensorH1Compl g 1 0 := smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support X)

private lemma h1_inner_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    ⟪tangentLift g (compactExtension g U X), tangentLift g (compactExtension g U Y)⟫_ℝ =
      ⟪tangentLift (g.restrictOpen U) X, tangentLift (g.restrictOpen U) Y⟫_ℝ := by
  dsimp only [tangentLift]
  erw [inner_vectorCoreToTensorH1, inner_vectorCoreToTensorH1]
  exact congrArg₂ (· + ·) (mass_extension g U X Y) (cov_energy_extension g U X Y)

private def coreForget (g : SmoothRiemannianMetric I M) :
    SmoothCcTensorH1 g 1 0 →ₗ[ℝ] SmoothCcTensor g 1 0 where
  toFun := SmoothCcTensorH1.toCcTensor
  map_add' := SmoothCcTensorH1.toCcTensor_add
  map_smul' := SmoothCcTensorH1.toCcTensor_smul

private def h1CoreLinear (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    SmoothCcTensorH1 (g.restrictOpen U) 1 0 →ₗ[ℝ] TensorH1Compl g 1 0 :=
  (smoothToTensorH1Compl g 1 0).toLinearMap.comp
    ((vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support).comp
        ((compactExtensionLinear g U).comp
          ((compactTangentTensorEquiv (g.restrictOpen U)).symm.toLinearMap.comp
            (coreForget (g.restrictOpen U)))))

private lemma h1CoreLinear_lift (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    h1CoreLinear g U (vectorCoreToTensorH1 (g.restrictOpen U)
      (compactlySupportedSmoothTangentSections I U).subtype
      compactlySupportedSmoothTangentSections_support X) =
        tangentLift g (compactExtension g U X) := by
  change tangentLift g (compactExtension g U
    ((compactTangentTensorEquiv (g.restrictOpen U)).symm
      (compactTangentTensorEquiv (g.restrictOpen U) X))) = _
  rw [LinearEquiv.symm_apply_apply]

private def h1CoreIsometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    SmoothCcTensorH1 (g.restrictOpen U) 1 0 →ₗᵢ[ℝ] TensorH1Compl g 1 0 where
  __ := h1CoreLinear g U
  norm_map' a := by
    obtain ⟨X, rfl⟩ := vectorCoreToTensorH1_compactTangent_surjective (g.restrictOpen U) a
    rw [h1CoreLinear_lift]
    have hh := h1_inner_extension g U X X
    simp only [real_inner_self_eq_norm_sq] at hh
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact hh.trans (congrArg (fun r : ℝ => r ^ 2)
      (UniformSpace.Completion.norm_coe _))

private def h1Extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    TensorH1Compl (g.restrictOpen U) 1 0 →ₗᵢ[ℝ] TensorH1Compl g 1 0 :=
  (h1CoreIsometry g U).fromCompletion

private lemma h1Extension_core (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    h1Extension g U (tangentLift (g.restrictOpen U) X) =
      tangentLift g (compactExtension g U X) := by
  change (h1CoreIsometry g U).fromCompletion _ = _
  rw [tangentLift, smoothToTensorH1Compl_apply, LinearIsometry.fromCompletion_apply_coe]
  exact h1CoreLinear_lift g U X

private lemma h1Extension_toL2 (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    (u : TensorH1Compl (g.restrictOpen U) 1 0) :
    TensorH1ComplToTensorL2 g 1 0 (h1Extension g U u) =
      L (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 u) := by
  refine (denseRange_compactTangentTensorH1 (g.restrictOpen U)).induction_on u
    (isClosed_eq ((TensorH1ComplToTensorL2 g 1 0).continuous.comp
      (h1Extension g U).continuous)
      (L.continuous.comp (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0).continuous)) ?_
  intro X
  change TensorH1ComplToTensorL2 g 1 0
    (h1Extension g U (tangentLift (g.restrictOpen U) X)) = _
  rw [h1Extension_core]
  dsimp only [tangentLift]
  erw [TensorH1ComplToTensorL2_vectorCoreToTensorH1,
    TensorH1ComplToTensorL2_vectorCoreToTensorH1]
  exact (l2_core g U L hL X).symm

private lemma h1Extension_gradient_inner (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    (u v : TensorH1Compl (g.restrictOpen U) 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 (h1Extension g U u),
      tensorCovGradL2Compl g 1 0 (h1Extension g U v)⟫_ℝ =
      ⟪tensorCovGradL2Compl (g.restrictOpen U) 1 0 u,
        tensorCovGradL2Compl (g.restrictOpen U) 1 0 v⟫_ℝ := by
  have hn (a : TensorH1Compl (g.restrictOpen U) 1 0) :
      ‖tensorCovGradL2Compl g 1 0 (h1Extension g U a)‖ =
        ‖tensorCovGradL2Compl (g.restrictOpen U) 1 0 a‖ := by
    have hm := vectorH1_norm_sq_eq_mass_add_covGrad g (h1Extension g U a)
    have hu := vectorH1_norm_sq_eq_mass_add_covGrad (g.restrictOpen U) a
    rw [(h1Extension g U).norm_map, h1Extension_toL2 g U L hL, L.norm_map] at hm
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hm, hu]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [← map_add, hn]

/-- Canonical extension of the native minimal vector H¹ space, commuting with
native L² zero extension and preserving the actual covariant-gradient pairing. -/
theorem exists_unique_native_vector_open_H1_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := g.restrictOpen U
    let liftU := fun X : compactlySupportedSmoothTangentSections (I := I) (M := U) =>
      smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q
        (compactlySupportedSmoothTangentSections I U).subtype
        compactlySupportedSmoothTangentSections_support X)
    let liftM := fun X : compactlySupportedSmoothTangentSections (I := I) (M := M) =>
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
        (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support X)
    ∃! J : TensorH1Compl q 1 0 →ₗᵢ[ℝ] TensorH1Compl g 1 0,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          J (liftU X) = liftM Y) ∧
      ∀ L : TensorL2 1 0 q →ₗᵢ[ℝ] TensorL2 1 0 g,
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
            (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
            L (compactTangentTensorEquiv q X) =
              (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
        (∀ u : TensorH1Compl q 1 0,
          TensorH1ComplToTensorL2 g 1 0 (J u) = L (TensorH1ComplToTensorL2 q 1 0 u)) ∧
        ∀ u v : TensorH1Compl q 1 0,
          ⟪tensorCovGradL2Compl g 1 0 (J u), tensorCovGradL2Compl g 1 0 (J v)⟫_ℝ =
            ⟪tensorCovGradL2Compl q 1 0 u, tensorCovGradL2Compl q 1 0 v⟫_ℝ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q liftU liftM
  refine ⟨h1Extension g U, ⟨?_, ?_⟩, ?_⟩
  · intro X
    exact ⟨compactExtension g U X, compactExtension_eq g U X, h1Extension_core g U X⟩
  · intro L hL
    exact ⟨h1Extension_toL2 g U L hL, h1Extension_gradient_inner g U L hL⟩
  · intro J hJ
    apply LinearIsometry.ext
    have he : (J : TensorH1Compl q 1 0 → TensorH1Compl g 1 0) = h1Extension g U :=
      (denseRange_compactTangentTensorH1 q).equalizer J.continuous
        (h1Extension g U).continuous (by
          funext X
          obtain ⟨Y, hY, hJX⟩ := hJ.1 X
          have hy := extension_unique g U X Y hY
          rw [hy] at hJX
          change J (tangentLift (g.restrictOpen U) X) =
            h1Extension g U (tangentLift (g.restrictOpen U) X)
          exact hJX.trans (h1Extension_core g U X).symm)
    intro u
    exact congrFun he u

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
