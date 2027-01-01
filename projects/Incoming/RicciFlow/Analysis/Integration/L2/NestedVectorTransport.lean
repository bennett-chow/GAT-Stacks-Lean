/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.NestedScalarTransport
import RicciFlow.Analysis.Integration.L2.VectorOpenExtension
import DifferentialGeometry.Bundle.TangentSectionPullback
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
import DifferentialGeometry.Analysis.Integration.Measure.Pullback

/-! # Native vector transport between direct and nested open carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.TensorMetric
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

section FlatTransport
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N]
    [SigmaCompactSpace N] in
private def flatCompact (F : M ≃ₘ⟮I, I⟯ N)
    (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := N)) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : ∀ x, (mfderiv I I F x).IsInvertible := by
    intro x
    refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
    exact (hF x).symm
  have he : VectorField.mpullback I I F X.val = (fun x => X.val (F x)) := by
    funext x
    change (mfderiv I I F x : E →L[ℝ] E).inverse (X.val (F x)) = _
    have hi : (mfderiv I I F x : E →L[ℝ] E).inverse = ContinuousLinearMap.id ℝ E :=
      (congrArg (fun A : E →L[ℝ] E => A.inverse) (hF x)).trans
        ContinuousLinearMap.inverse_id
    exact DFunLike.congr_fun hi (X.val (F x))
  refine ⟨⟨(fun x => X.val (F x)), ?_⟩, ?_⟩
  · have hs := X.val.contMDiff.mpullback_vectorField F.contMDiff hinv (by simp)
    convert hs using 1
    funext x
    exact congrArg (fun v : E => (⟨x, v⟩ : TangentBundle I M)) (congrFun he x).symm
  · exact X.property.comp_homeomorph F.toHomeomorph

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N]
    [SigmaCompactSpace N] in
private def flatCompactLinear (F : M ≃ₘ⟮I, I⟯ N)
    (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E) :
    compactlySupportedSmoothTangentSections (I := I) (M := N) →ₗ[ℝ]
      compactlySupportedSmoothTangentSections (I := I) (M := M) where
  toFun := flatCompact F hF
  map_add' X Y := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    rfl
  map_smul' a X := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    rfl

omit [I.Boundaryless] in
private lemma inner_compact (g : SmoothRiemannianMetric I M)
    (X Y : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ⟪(compactTangentTensorEquiv g X : TensorL2 1 0 g),
      (compactTangentTensorEquiv g Y : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, g.inner x (X.val x) (Y.val x) ∂riemannianVolumeMeasure I M g :=
  inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X Y

private def flatCore (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : M ≃ₘ⟮I, I⟯ N) (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E) :
    SmoothCcTensor h 1 0 →ₗ[ℝ] TensorL2 1 0 g :=
  (UniformSpace.Completion.toComplₗᵢ : SmoothCcTensor g 1 0 →ₗᵢ[ℝ] TensorL2 1 0 g).toLinearMap.comp
    ((compactTangentTensorEquiv g).toLinearMap.comp
      ((flatCompactLinear F hF).comp (compactTangentTensorEquiv h).symm.toLinearMap))

omit [I.Boundaryless] in
private lemma flatCore_norm (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (F : M ≃ₘ⟮I, I⟯ N)
    (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E)
    (hg : ∀ (x : M) (v w : E), g.inner x v w = h.inner (F x) v w)
    (hμ : MeasurePreserving F (riemannianVolumeMeasure I M g)
      (riemannianVolumeMeasure I N h))
    (a : SmoothCcTensor h 1 0) : ‖flatCore g h F hF a‖ = ‖a‖ := by
  let X := (compactTangentTensorEquiv h).symm a
  have hx : compactTangentTensorEquiv h X = a := (compactTangentTensorEquiv h).apply_symm_apply a
  have hi : ⟪(compactTangentTensorEquiv g (flatCompact F hF X) : TensorL2 1 0 g),
      (compactTangentTensorEquiv g (flatCompact F hF X) : TensorL2 1 0 g)⟫_ℝ =
      ⟪(compactTangentTensorEquiv h X : TensorL2 1 0 h),
        (compactTangentTensorEquiv h X : TensorL2 1 0 h)⟫_ℝ := by
    rw [inner_compact, inner_compact]
    change (∫ x, g.inner x (X.val (F x)) (X.val (F x)) ∂_) = _
    exact (integral_congr_ae (Filter.Eventually.of_forall
      (fun x => hg x (X.val (F x)) (X.val (F x))))).trans
        (hμ.integral_comp F.toHomeomorph.measurableEmbedding
          (fun y => h.inner y (X.val y) (X.val y)))
  rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact hi.trans (congrArg (fun r : ℝ => r ^ 2) (UniformSpace.Completion.norm_coe a))

private def flatMap (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : M ≃ₘ⟮I, I⟯ N) (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E)
    (hg : ∀ (x : M) (v w : E), g.inner x v w = h.inner (F x) v w)
    (hμ : MeasurePreserving F (riemannianVolumeMeasure I M g)
      (riemannianVolumeMeasure I N h)) : TensorL2 1 0 h →ₗᵢ[ℝ] TensorL2 1 0 g :=
  (show SmoothCcTensor h 1 0 →ₗᵢ[ℝ] TensorL2 1 0 g from
    { toLinearMap := flatCore g h F hF
      norm_map' := flatCore_norm g h F hF hg hμ }).fromCompletion

omit [I.Boundaryless] in
private lemma flatMap_core (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : M ≃ₘ⟮I, I⟯ N) (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E)
    (hg : ∀ (x : M) (v w : E), g.inner x v w = h.inner (F x) v w)
    (hμ : MeasurePreserving F (riemannianVolumeMeasure I M g)
      (riemannianVolumeMeasure I N h))
    (X : compactlySupportedSmoothTangentSections (I := I) (M := N)) :
    flatMap g h F hF hg hμ (compactTangentTensorEquiv h X) =
      (compactTangentTensorEquiv g (flatCompact F hF X) : TensorL2 1 0 g) := by
  rw [flatMap, LinearIsometry.fromCompletion_apply_coe]
  change (compactTangentTensorEquiv g (flatCompact F hF
    ((compactTangentTensorEquiv h).symm (compactTangentTensorEquiv h X))) : TensorL2 1 0 g) = _
  rw [LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space N] [SigmaCompactSpace N] [IsManifold I ∞ M] [IsManifold I ∞ N] in
private lemma flat_symm (F : M ≃ₘ⟮I, I⟯ N)
    (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E) :
    ∀ x, mfderiv I I F.symm x = ContinuousLinearMap.id ℝ E := by
  intro x
  have hc := mfderiv_comp x (F.mdifferentiable (by simp) (F.symm x))
    (F.symm.mdifferentiable (by simp) x)
  have he : (F : M → N) ∘ (F.symm : N → M) = id := funext F.apply_symm_apply
  rw [he, mfderiv_id, hF] at hc
  ext v
  have hv := DFunLike.congr_fun hc v
  change v = (mfderiv I I F.symm x) v at hv
  exact hv.symm

omit [I.Boundaryless] in
private lemma flatMap_inverse (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (F : M ≃ₘ⟮I, I⟯ N)
    (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E)
    (hFi : ∀ x, mfderiv I I F.symm x = ContinuousLinearMap.id ℝ E)
    (hg : ∀ (x : M) (v w : E), g.inner x v w = h.inner (F x) v w)
    (hgi : ∀ (x : N) (v w : E), h.inner x v w = g.inner (F.symm x) v w)
    (hμ : MeasurePreserving F (riemannianVolumeMeasure I M g)
      (riemannianVolumeMeasure I N h))
    (hμi : MeasurePreserving F.symm (riemannianVolumeMeasure I N h)
      (riemannianVolumeMeasure I M g))
    (u : TensorL2 1 0 h) :
    flatMap h g F.symm hFi hgi hμi (flatMap g h F hF hg hμ u) = u := by
  have he : (fun v => flatMap h g F.symm hFi hgi hμi (flatMap g h F hF hg hμ v)) =
      (id : TensorL2 1 0 h → TensorL2 1 0 h) :=
    (denseRange_compactTangentTensorL2 h).equalizer
      ((flatMap h g F.symm hFi hgi hμi).continuous.comp
        (flatMap g h F hF hg hμ).continuous) continuous_id (by
          funext X
          dsimp only [Function.comp_def, id_eq]
          rw [flatMap_core, flatMap_core]
          have hx : flatCompact F.symm hFi (flatCompact F hF X) = X := by
            apply Subtype.ext
            apply ContMDiffSection.ext
            intro x
            exact congrArg (fun y => (X.val y : E)) (F.apply_symm_apply x)
          rw [hx])
  exact congrFun he u

private def flatEquiv (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : M ≃ₘ⟮I, I⟯ N) (hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E)
    (hg : ∀ (x : M) (v w : E), g.inner x v w = h.inner (F x) v w)
    (hgi : ∀ (x : N) (v w : E), h.inner x v w = g.inner (F.symm x) v w)
    (hμ : MeasurePreserving F (riemannianVolumeMeasure I M g)
      (riemannianVolumeMeasure I N h))
    (hμi : MeasurePreserving F.symm (riemannianVolumeMeasure I N h)
      (riemannianVolumeMeasure I M g)) : TensorL2 1 0 h ≃ₗᵢ[ℝ] TensorL2 1 0 g where
  toLinearEquiv :=
    { toLinearMap := (flatMap g h F hF hg hμ).toLinearMap
      invFun := flatMap h g F.symm (flat_symm F hF) hgi hμi
      left_inv := flatMap_inverse g h F hF (flat_symm F hF) hg hgi hμ hμi
      right_inv := flatMap_inverse h g F.symm (flat_symm F hF) hF hgi hg hμi hμ }
  norm_map' := (flatMap g h F hF hg hμ).norm_map

end FlatTransport

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] in
private lemma raw_vector_nested {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (X : ∀ x : nestedOpen (U := U) (V := V), TangentSpace I x)
    (Y : ∀ x : V, TangentSpace I x) (B : ∀ x : U, TangentSpace I x)
    (hY : ∀ x, Y x = X (flatNestedDiffeo (I := I) hVU x))
    (hB : ∀ x, B x = extendOpenTangentField (nestedOpen (U := U) (V := V)) X x)
    (x : M) : extendOpenTangentField V Y x = extendOpenTangentField U B x := by
  classical
  by_cases hxV : x ∈ V
  · have hxU := hVU hxV
    rw [show x = (↑(⟨x, hxV⟩ : V) : M) from rfl,
      extendOpenTangentField_apply, mfderiv_subtype_val_apply]
    rw [show (↑(⟨x, hxV⟩ : V) : M) = (↑(⟨x, hxU⟩ : U) : M) from rfl,
      extendOpenTangentField_apply, mfderiv_subtype_val_apply, hY, hB]
    have hh := extendOpenTangentField_apply _ X (flatNestedDiffeo (I := I) hVU ⟨x, hxV⟩)
    rw [mfderiv_subtype_val_apply] at hh
    exact hh.symm
  · rw [extendOpenTangentField, dite_eq_right hxV]
    by_cases hxU : x ∈ U
    · rw [show x = (↑(⟨x, hxU⟩ : U) : M) from rfl,
        extendOpenTangentField_apply, mfderiv_subtype_val_apply, hB]
      have hn : (⟨x, hxU⟩ : U) ∉ nestedOpen (U := U) (V := V) := hxV
      rw [extendOpenTangentField, dite_eq_right hn]
      rfl
    · rw [extendOpenTangentField, dite_eq_right hxU]

def nativeNestedVectorTransportContract
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let F := flatNestedDiffeo (I := I) hVU
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let μV := riemannianVolumeMeasure I V gV
    let μW := riemannianVolumeMeasure I W gW
    ∃! J : TensorL2 1 0 gW ≃ₗᵢ[ℝ] TensorL2 1 0 gV,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := V),
          (∀ x : V, Y.val x = X.val (F x)) ∧
          J (compactTangentTensorEquiv gW X) =
            (compactTangentTensorEquiv gV Y : TensorL2 1 0 gV)) ∧
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := W),
          (∀ x : W, Y.val x = X.val (F.symm x)) ∧
          J.symm (compactTangentTensorEquiv gV X) =
            (compactTangentTensorEquiv gW Y : TensorL2 1 0 gW)) ∧
      (∀ (LV : TensorL2 1 0 gV →ₗᵢ[ℝ] TensorL2 1 0 g)
        (LU : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
        (LW : TensorL2 1 0 gW →ₗᵢ[ℝ] TensorL2 1 0 (g.restrictOpen U)),
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
            (∀ x : M, Y.val x = extendOpenTangentField V X.val x) ∧
            LV (compactTangentTensorEquiv gV X) =
              (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
            (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
            LU (compactTangentTensorEquiv (g.restrictOpen U) X) =
              (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
            (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
            LW (compactTangentTensorEquiv gW X) =
              (compactTangentTensorEquiv (g.restrictOpen U) Y :
                TensorL2 1 0 (g.restrictOpen U))) →
        ∀ u : TensorL2 1 0 gW, LV (J u) = LU (LW u)) ∧
      (∀ (L : Lp ℝ 2 μW ≃ₗᵢ[ℝ] Lp ℝ 2 μV)
        (NV : TensorL2 1 0 gV → Lp ℝ 2 μV)
        (NW : TensorL2 1 0 gW → Lp ℝ 2 μW),
        (∀ f : Lp ℝ 2 μW, L f =ᵐ[μV] (fun x => f (F x))) →
        LipschitzWith 1 NV → LipschitzWith 1 NW →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V),
          NV (compactTangentTensorEquiv gV X) =ᵐ[μV]
            (fun x => Real.sqrt (gV.inner x (X.val x) (X.val x)))) →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
          NW (compactTangentTensorEquiv gW X) =ᵐ[μW]
            (fun x => Real.sqrt (gW.inner x (X.val x) (X.val x)))) →
        ∀ u : TensorL2 1 0 gW, NV (J u) = L (NW u))

omit [I.Boundaryless] in
private lemma extension_commutes
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let F := flatNestedDiffeo (I := I) hVU
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let _μV := riemannianVolumeMeasure I V gV
    let _μW := riemannianVolumeMeasure I W gW
    ∀ J : TensorL2 1 0 gW ≃ₗᵢ[ℝ] TensorL2 1 0 gV,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := V),
          (∀ x : V, Y.val x = X.val (F x)) ∧
          J (compactTangentTensorEquiv gW X) =
            (compactTangentTensorEquiv gV Y : TensorL2 1 0 gV)) →
      (∀ (LV : TensorL2 1 0 gV →ₗᵢ[ℝ] TensorL2 1 0 g)
        (LU : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
        (LW : TensorL2 1 0 gW →ₗᵢ[ℝ] TensorL2 1 0 (g.restrictOpen U)),
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
            (∀ x : M, Y.val x = extendOpenTangentField V X.val x) ∧
            LV (compactTangentTensorEquiv gV X) =
              (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
            (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
            LU (compactTangentTensorEquiv (g.restrictOpen U) X) =
              (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
          ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := U),
            (∀ x : U, Y.val x = extendOpenTangentField W X.val x) ∧
            LW (compactTangentTensorEquiv gW X) =
              (compactTangentTensorEquiv (g.restrictOpen U) Y :
                TensorL2 1 0 (g.restrictOpen U))) →
        ∀ u : TensorL2 1 0 gW, LV (J u) = LU (LW u)) := by
  intro _σU _σV W _σW F gV gW μV μW J hJ LV LU LW hLV hLU hLW u
  have he : (fun v => LV (J v)) = (fun v => LU (LW v)) :=
    (denseRange_compactTangentTensorL2 gW).equalizer
      (LV.continuous.comp J.continuous) (LU.continuous.comp LW.continuous) (by
        funext X
        dsimp only [Function.comp_def]
        obtain ⟨Y, hY, hJY⟩ := hJ X
        obtain ⟨A, hA, hLVA⟩ := hLV Y
        obtain ⟨B, hB, hLWB⟩ := hLW X
        obtain ⟨C, hC, hLUC⟩ := hLU B
        rw [hJY, hLVA, hLWB, hLUC]
        have hAC : A = C := by
          apply Subtype.ext
          apply ContMDiffSection.ext
          intro x
          exact (hA x).trans ((raw_vector_nested hVU X.val Y.val B.val hY hB x).trans
            (hC x).symm)
        rw [hAC])
  exact congrFun he u

private lemma physical_norm_commutes
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let F := flatNestedDiffeo (I := I) hVU
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let μV := riemannianVolumeMeasure I V gV
    let μW := riemannianVolumeMeasure I W gW
    ∀ J : TensorL2 1 0 gW ≃ₗᵢ[ℝ] TensorL2 1 0 gV,
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := V),
          (∀ x : V, Y.val x = X.val (F x)) ∧
          J (compactTangentTensorEquiv gW X) =
            (compactTangentTensorEquiv gV Y : TensorL2 1 0 gV)) →
      (∀ (L : Lp ℝ 2 μW ≃ₗᵢ[ℝ] Lp ℝ 2 μV)
        (NV : TensorL2 1 0 gV → Lp ℝ 2 μV)
        (NW : TensorL2 1 0 gW → Lp ℝ 2 μW),
        (∀ f : Lp ℝ 2 μW, L f =ᵐ[μV] (fun x => f (F x))) →
        LipschitzWith 1 NV → LipschitzWith 1 NW →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V),
          NV (compactTangentTensorEquiv gV X) =ᵐ[μV]
            (fun x => Real.sqrt (gV.inner x (X.val x) (X.val x)))) →
        (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
          NW (compactTangentTensorEquiv gW X) =ᵐ[μW]
            (fun x => Real.sqrt (gW.inner x (X.val x) (X.val x)))) →
        ∀ u : TensorL2 1 0 gW, NV (J u) = L (NW u)) := by
  intro _σU _σV W _σW F gV gW μV μW J hJ L NV NW hL hNV hNW hNVc hNWc u
  have hg : ∀ (x : V) (v w : E), gV.inner x v w = gW.inner (F x) v w := by
    intro x v w
    rfl
  have hm := (exists_unique_native_nested_scalar_transport g hVU).2.1
  have he : (fun v => NV (J v)) = (fun v => L (NW v)) :=
    (denseRange_compactTangentTensorL2 gW).equalizer
      (hNV.continuous.comp J.continuous) (L.continuous.comp hNW.continuous) (by
        funext X
        dsimp only [Function.comp_def]
        obtain ⟨Y, hY, hJY⟩ := hJ X
        rw [hJY]
        apply Lp.ext
        have hc := (hNWc X).comp_tendsto hm.quasiMeasurePreserving.tendsto_ae
        filter_upwards [hNVc Y, hL (NW (compactTangentTensorEquiv gW X)), hc]
          with x hv hl hw
        change NW (compactTangentTensorEquiv gW X) (F x) =
          Real.sqrt (gW.inner (F x) (X.val (F x)) (X.val (F x))) at hw
        rw [hv, hl, hw]
        exact congrArg Real.sqrt (by rw [hY]; exact hg x _ _))
  exact congrFun he u

/-- Native vector transport preserves compact tangent fields, zero extension and
physical pointwise norm maps across direct and nested open carriers. -/
theorem exists_unique_native_nested_vector_transport
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedVectorTransportContract g hVU := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let F := flatNestedDiffeo (I := I) hVU
  let gV := g.restrictOpen V
  let gW := (g.restrictOpen U).restrictOpen W
  let μV := riemannianVolumeMeasure I V gV
  let μW := riemannianVolumeMeasure I W gW
  have hF : ∀ x, mfderiv I I F x = ContinuousLinearMap.id ℝ E := flatNested_mfderiv hVU
  have hg : ∀ (x : V) (v w : E), gV.inner x v w = gW.inner (F x) v w := by
    intro x v w
    rfl
  have hgi : ∀ (x : W) (v w : E), gW.inner x v w = gV.inner (F.symm x) v w := by
    intro x v w
    rfl
  obtain ⟨_hmetric, hm, hmi, _hscalar⟩ := exists_unique_native_nested_scalar_transport g hVU
  let J := flatEquiv gV gW F hF hg hgi hm hmi
  have hJ : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := V),
        (∀ x : V, Y.val x = X.val (F x)) ∧
        J (compactTangentTensorEquiv gW X) =
          (compactTangentTensorEquiv gV Y : TensorL2 1 0 gV) := by
    intro X
    exact ⟨flatCompact F hF X, fun _ => rfl, flatMap_core gV gW F hF hg hm X⟩
  have hJi : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := W),
        (∀ x : W, Y.val x = X.val (F.symm x)) ∧
        J.symm (compactTangentTensorEquiv gV X) =
          (compactTangentTensorEquiv gW Y : TensorL2 1 0 gW) := by
    intro X
    exact ⟨flatCompact F.symm (flat_symm F hF) X, fun _ => rfl,
      flatMap_core gW gV F.symm (flat_symm F hF) hgi hmi X⟩
  refine ⟨J, ⟨hJ, hJi, ?_, ?_⟩, ?_⟩
  · exact extension_commutes g hVU J hJ
  · exact physical_norm_commutes g hVU J hJ
  · intro J' hJ'
    have he : (J' : TensorL2 1 0 gW → TensorL2 1 0 gV) = J :=
      (denseRange_compactTangentTensorL2 gW).equalizer J'.continuous J.continuous (by
        funext X
        dsimp only [Function.comp_def]
        obtain ⟨Y, hY, hJY⟩ := hJ'.1 X
        obtain ⟨Z, hZ, hJZ⟩ := hJ X
        have hyz : Y = Z := by
          apply Subtype.ext
          apply ContMDiffSection.ext
          intro x
          exact (hY x).trans (hZ x).symm
        rw [hJY, hJZ, hyz])
    exact DFunLike.ext _ _ (congrFun he)

end DifferentialGeometry.Integral.L2
