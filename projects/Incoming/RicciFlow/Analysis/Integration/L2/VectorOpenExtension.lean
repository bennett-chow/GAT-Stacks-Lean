/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm
import RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
import DifferentialGeometry.Geometry.VectorField.OpenExtension

/-! # Native vector L2 extension from open submanifolds -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma extension_off_support (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (x : M) (hx : x ∉ (Subtype.val : U → M) '' tsupport X.val) :
    extendOpenTangentField U X.val x = 0 := by
  classical
  by_cases hxu : x ∈ U
  · rw [show x = (↑(⟨x, hxu⟩ : U) : M) from rfl, extendOpenTangentField_apply]
    have hn : (⟨x, hxu⟩ : U) ∉ tsupport X.val := fun h => hx ⟨⟨x, hxu⟩, h, rfl⟩
    rw [mfderiv_subtype_val_apply]
    exact image_eq_zero_of_notMem_tsupport hn
  · simp only [extendOpenTangentField, dite_eq_right hxu]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private def extendCompact (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) := by
  classical
  let K := (Subtype.val : U → M) '' tsupport X.val
  have hK : IsCompact K :=
    (compactlySupportedSmoothTangentSections_support X).image continuous_subtype_val
  have hKU : K ⊆ (U : Set M) := fun _ hx => by
    obtain ⟨x, _hx, rfl⟩ := hx
    exact x.property
  have hs : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, extendOpenTangentField U X.val x⟩ : TangentBundle I M)) U := by
    have hr : Set.range (Subtype.val : U → M) = (U : Set M) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    simpa only [Set.image_univ, hr] using
      contMDiffOn_extendOpenTangentField U X.val isOpen_univ X.val.contMDiff.contMDiffOn
  have hz : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, extendOpenTangentField U X.val x⟩ : TangentBundle I M)) Kᶜ := by
    apply ((contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffOn).congr
    intro x hx
    simp only [extension_off_support U X x hx, zeroSection]
  have hsm : ContMDiff I I.tangent ∞
      (fun x => (⟨x, extendOpenTangentField U X.val x⟩ : TangentBundle I M)) :=
    contMDiff_of_contMDiffOn_union_of_isOpen hs hz
      (Set.compl_subset_iff_union.mp (Set.compl_subset_compl.mpr hKU))
      U.isOpen hK.isClosed.isOpen_compl
  refine ⟨⟨extendOpenTangentField U X.val, hsm⟩, ?_⟩
  apply HasCompactSupport.intro hK
  intro x hx
  change tangentSpaceModelContinuousLinearEquiv (I := I) x
    (extendOpenTangentField U X.val x) = 0
  rw [extension_off_support U X x hx, map_zero]

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
private lemma extendCompact_on (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) (x : U) :
    (extendCompact U X).val (x : M) = X.val x := by
  change extendOpenTangentField U X.val (x : M) = _
  rw [extendOpenTangentField_apply, mfderiv_subtype_val_apply]

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
private lemma extendCompact_off (U : TopologicalSpace.Opens M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U))
    (x : M) (hx : x ∉ U) : (extendCompact U X).val x = 0 := by
  classical
  change extendOpenTangentField U X.val x = 0
  simp only [extendOpenTangentField, dite_eq_right hx]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private def extendCompactLinear (U : TopologicalSpace.Opens M) :
    compactlySupportedSmoothTangentSections (I := I) (M := U) →ₗ[ℝ]
      compactlySupportedSmoothTangentSections (I := I) (M := M) where
  toFun := extendCompact U
  map_add' X Y := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    by_cases hx : x ∈ U
    · change (extendCompact U (X + Y)).val (↑(⟨x, hx⟩ : U)) =
        (extendCompact U X).val (↑(⟨x, hx⟩ : U)) +
          (extendCompact U Y).val (↑(⟨x, hx⟩ : U))
      rw [extendCompact_on, extendCompact_on, extendCompact_on]
      rfl
    · change (extendCompact U (X + Y)).val x =
        (extendCompact U X).val x + (extendCompact U Y).val x
      rw [extendCompact_off U _ x hx, extendCompact_off U _ x hx,
        extendCompact_off U _ x hx, add_zero]
  map_smul' a X := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    by_cases hx : x ∈ U
    · change (extendCompact U (a • X)).val (↑(⟨x, hx⟩ : U)) =
        a • (extendCompact U X).val (↑(⟨x, hx⟩ : U))
      rw [extendCompact_on, extendCompact_on]
      rfl
    · change (extendCompact U (a • X)).val x = a • (extendCompact U X).val x
      rw [extendCompact_off U _ x hx, extendCompact_off U _ x hx, smul_zero]

omit [I.Boundaryless] in
private lemma inner_core (g : SmoothRiemannianMetric I M)
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ⟪(compactTangentTensorEquiv g X : TensorL2 1 0 g),
      (compactTangentTensorEquiv g Y : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, g.inner x (X.val x) (Y.val x) ∂riemannianVolumeMeasure I M g :=
  inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X Y

private lemma inner_extendCompact (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    ⟪(compactTangentTensorEquiv g (extendCompact U X) : TensorL2 1 0 g),
      (compactTangentTensorEquiv g (extendCompact U Y) : TensorL2 1 0 g)⟫_ℝ =
      ⟪(compactTangentTensorEquiv (g.restrictOpen U) X : TensorL2 1 0 (g.restrictOpen U)),
        (compactTangentTensorEquiv (g.restrictOpen U) Y : TensorL2 1 0 (g.restrictOpen U))⟫_ℝ := by
  rw [inner_core, inner_core]
  have hc : Continuous (fun x =>
      g.inner x ((extendCompact U X).val x) ((extendCompact U Y).val x)) :=
    (Geometry.Operator.contMDiff_g_inner_of_smooth_sections g
      (extendCompact U X).val (extendCompact U Y).val).continuous
  have hz : ∀ x : M, x ∉ U →
      g.inner x ((extendCompact U X).val x) ((extendCompact U Y).val x) = 0 := by
    intro x hx
    rw [extendCompact_off U Y x hx, map_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g U,
    integral_map continuous_subtype_val.measurable.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change g.inner (x : M) ((extendCompact U X).val (x : M))
      ((extendCompact U Y).val (x : M)) = (g.restrictOpen U).inner x (X.val x) (Y.val x)
    rw [extendCompact_on, extendCompact_on]
    rfl

private def extensionCoreLinear (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    SmoothCcTensor (g.restrictOpen U) 1 0 →ₗ[ℝ] TensorL2 1 0 g :=
  (UniformSpace.Completion.toComplₗᵢ : SmoothCcTensor g 1 0 →ₗᵢ[ℝ] TensorL2 1 0 g).toLinearMap.comp
    ((compactTangentTensorEquiv g).toLinearMap.comp
      ((extendCompactLinear U).comp
        (compactTangentTensorEquiv (g.restrictOpen U)).symm.toLinearMap))

private lemma extensionCoreLinear_norm (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (a : SmoothCcTensor (g.restrictOpen U) 1 0) : ‖extensionCoreLinear g U a‖ = ‖a‖ := by
  let X := (compactTangentTensorEquiv (g.restrictOpen U)).symm a
  have hh := inner_extendCompact g U X X
  have hx : compactTangentTensorEquiv (g.restrictOpen U) X = a :=
    (compactTangentTensorEquiv (g.restrictOpen U)).apply_symm_apply a
  rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact hh.trans (congrArg (fun r : ℝ => r ^ 2) (UniformSpace.Completion.norm_coe a))

private def extensionCoreIsometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    SmoothCcTensor (g.restrictOpen U) 1 0 →ₗᵢ[ℝ] TensorL2 1 0 g where
  __ := extensionCoreLinear g U
  norm_map' := extensionCoreLinear_norm g U

private def extensionIsometry (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] :
    TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g :=
  (extensionCoreIsometry g U).fromCompletion

private lemma extensionIsometry_core (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (X : compactlySupportedSmoothTangentSections (I := I) (M := U)) :
    extensionIsometry g U (compactTangentTensorEquiv (g.restrictOpen U) X) =
      (compactTangentTensorEquiv g (extendCompact U X) : TensorL2 1 0 g) := by
  rw [extensionIsometry, LinearIsometry.fromCompletion_apply_coe]
  change (compactTangentTensorEquiv g (extendCompact U
    ((compactTangentTensorEquiv (g.restrictOpen U)).symm
      (compactTangentTensorEquiv (g.restrictOpen U) X))) : TensorL2 1 0 g) = _
  rw [LinearEquiv.symm_apply_apply]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma reconstruct_core (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    reconstructVectorField g (compactTangentTensorEquiv g X) = X.val :=
  reconstructVectorField_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X

private lemma extension_physical_norm (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (NU : TensorL2 1 0 (g.restrictOpen U) →
      Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
    (hN : LipschitzWith 1 N)
    (hNc : ∀ a : SmoothCcTensor g 1 0,
      N a =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g a x)
          (reconstructVectorField g a x))))
    (hNU : LipschitzWith 1 NU)
    (hNUc : ∀ a : SmoothCcTensor (g.restrictOpen U) 1 0,
      NU a =ᵐ[riemannianVolumeMeasure I U (g.restrictOpen U)]
        (fun x => Real.sqrt ((g.restrictOpen U).inner x
          (reconstructVectorField (g.restrictOpen U) a x)
          (reconstructVectorField (g.restrictOpen U) a x))))
    (u : TensorL2 1 0 (g.restrictOpen U)) :
    N (extensionIsometry g U u) = scalarOpenL2Isometry g U (NU u) := by
  refine (denseRange_compactTangentTensorL2 (g.restrictOpen U)).induction_on u
    (isClosed_eq (hN.continuous.comp (extensionIsometry g U).continuous)
      ((scalarOpenL2Isometry g U).continuous.comp hNU.continuous)) ?_
  intro X
  rw [extensionIsometry_core]
  apply Lp.ext
  have hlocal := hNUc (compactTangentTensorEquiv (g.restrictOpen U) X)
  simp only [reconstruct_core] at hlocal
  have hamb := hNc (compactTangentTensorEquiv g (extendCompact U X))
  simp only [reconstruct_core] at hamb
  have he := scalarOpenL2Isometry_coe_of_ae g U
    (NU (compactTangentTensorEquiv (g.restrictOpen U) X)) _ hlocal
  filter_upwards [hamb, he] with x hx heq
  rw [hx, heq]
  by_cases hxu : x ∈ U
  · change Real.sqrt (g.inner (↑(⟨x, hxu⟩ : U))
      ((extendCompact U X).val (↑(⟨x, hxu⟩ : U)))
      ((extendCompact U X).val (↑(⟨x, hxu⟩ : U)))) = _
    rw [extendCompact_on]
    have hi : Function.Injective (Subtype.val : U → M) := Subtype.val_injective
    exact (hi.extend_apply (fun y => Real.sqrt
      ((g.restrictOpen U).inner y (X.val y) (X.val y))) (0 : M → ℝ) ⟨x, hxu⟩).symm
  · rw [extendCompact_off U X x hxu]
    have hz : (g.inner x (0 : TangentSpace I x)) 0 = 0 := (g.inner x 0).map_zero
    rw [hz, Real.sqrt_zero]
    symm
    apply Function.extend_apply'
    rintro ⟨y, rfl⟩
    exact hxu y.property

/-- The unique native vector L² zero extension, including compatibility with
any physical norm maps specified by their compact-core formula. -/
theorem exists_unique_native_vector_open_extension (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∃! J : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          J (compactTangentTensorEquiv (g.restrictOpen U) X) =
            (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) ∧
      ∀ (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
        (NU : TensorL2 1 0 (g.restrictOpen U) →
          Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
        LipschitzWith 1 N →
        (∀ a : SmoothCcTensor g 1 0,
          N a =ᵐ[riemannianVolumeMeasure I M g]
            (fun x => Real.sqrt (g.inner x (reconstructVectorField g a x)
              (reconstructVectorField g a x)))) →
        LipschitzWith 1 NU →
        (∀ a : SmoothCcTensor (g.restrictOpen U) 1 0,
          NU a =ᵐ[riemannianVolumeMeasure I U (g.restrictOpen U)]
            (fun x => Real.sqrt ((g.restrictOpen U).inner x
              (reconstructVectorField (g.restrictOpen U) a x)
              (reconstructVectorField (g.restrictOpen U) a x)))) →
        ∀ u : TensorL2 1 0 (g.restrictOpen U),
          N (J u) = scalarOpenL2Isometry g U (NU u) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  refine ⟨extensionIsometry g U, ⟨?_, ?_⟩, ?_⟩
  · intro X
    exact ⟨extendCompact U X, fun _ => rfl, extensionIsometry_core g U X⟩
  · intro N NU hN hNc hNU hNUc u
    exact extension_physical_norm g U N NU hN hNc hNU hNUc u
  · intro J hJ
    apply LinearIsometry.ext
    have he : (J : TensorL2 1 0 (g.restrictOpen U) → TensorL2 1 0 g) =
        extensionIsometry g U :=
      (denseRange_compactTangentTensorL2 (g.restrictOpen U)).equalizer
        J.continuous (extensionIsometry g U).continuous (by
          funext X
          obtain ⟨Y, hY, hJX⟩ := hJ.1 X
          have hy : Y = extendCompact U X := by
            apply Subtype.ext
            apply ContMDiffSection.ext
            exact hY
          simpa only [hy, Function.comp_apply, extensionIsometry_core] using hJX)
    intro u
    exact congrFun he u

end DifferentialGeometry.Integral.L2
