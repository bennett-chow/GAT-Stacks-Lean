/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeSourceOpenExtension
import RicciFlow.Analysis.Integration.L2.NestedSourceOrder

/-! # Native weighted source coherence across nested carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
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

def nativeNestedWeightedSourceContract
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gU := g.restrictOpen U
    let gW := gU.restrictOpen W
    let μM := riemannianVolumeMeasure I M g
    let μW := riemannianVolumeMeasure I W gW
    let Js := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    let Jv := (exists_unique_native_nested_vector_transport g hVU).choose
    let MU := (exists_unique_native_source_open_extension g U Z hZ hunit).choose_spec.1.2.choose
    let MV := (exists_unique_native_source_open_extension g V Z hZ hunit).choose_spec.1.2.choose
    let LW := (exists_unique_native_vector_open_extension gU W).choose
    let RU := (exists_unique_scalar_open_L2_restriction g U).choose
    let RV := (exists_unique_scalar_open_L2_restriction g V).choose
    let RW := (exists_unique_scalar_open_L2_restriction gU W).choose
    let NW := (VectorPhysicalNorm.exists_unique_physical_vector_norm gW).choose
    ∃! MW : Lp ℝ 2 μW →L[ℝ] TensorL2 1 0 gW,
      ((∀ (k : Lp ℝ 2 μW)
          (X : compactlySupportedSmoothTangentSections (I := I) (M := W)),
        Integrable (fun x => k x * gW.inner x (Z x.val.val) (X.val x)) μW ∧
        ⟪MW k, (compactTangentTensorEquiv gW X : TensorL2 1 0 gW)⟫_ℝ =
          ∫ x, k x * gW.inner x (Z x.val.val) (X.val x) ∂μW) ∧
      ‖MW‖ ≤ 1 ∧
      (∀ k, ∀ᵐ x ∂μW, NW (MW k) x ≤ |k x|) ∧
      (∀ k l, ∀ᵐ x ∂μW, NW (MW k - MW l) x ≤ |k x - l x|) ∧
      (∀ k l, (∀ᵐ x ∂μW, l x ≤ k x) →
        ∀ᵐ x ∂μW, NW (MW k - MW l) x ≤ k x - l x)) ∧
      (∀ k : Lp ℝ 2 μW, Jv (MW k) = MV (Js k)) ∧
      (∀ k : Lp ℝ 2 μW, LW (MW k) = MU (scalarOpenL2Isometry gU W k)) ∧
      (∀ k : Lp ℝ 2 μM, Jv (MW (RW (RU k))) = MV (RV k))

private lemma weighted_source_data
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gU := g.restrictOpen U
    let gW := gU.restrictOpen W
    let μW := riemannianVolumeMeasure I W gW
    let Js := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    let Jv := (exists_unique_native_nested_vector_transport g hVU).choose
    let MV := (exists_unique_native_source_open_extension g V Z hZ hunit).choose_spec.1.2.choose
    let NW := (VectorPhysicalNorm.exists_unique_physical_vector_norm gW).choose
    ∃ MW : Lp ℝ 2 μW →L[ℝ] TensorL2 1 0 gW,
      ((∀ (k : Lp ℝ 2 μW)
          (X : compactlySupportedSmoothTangentSections (I := I) (M := W)),
        Integrable (fun x => k x * gW.inner x (Z x.val.val) (X.val x)) μW ∧
        ⟪MW k, (compactTangentTensorEquiv gW X : TensorL2 1 0 gW)⟫_ℝ =
          ∫ x, k x * gW.inner x (Z x.val.val) (X.val x) ∂μW) ∧
      ‖MW‖ ≤ 1 ∧
      (∀ k, ∀ᵐ x ∂μW, NW (MW k) x ≤ |k x|) ∧
      (∀ k l, ∀ᵐ x ∂μW, NW (MW k - MW l) x ≤ |k x - l x|) ∧
      (∀ k l, (∀ᵐ x ∂μW, l x ≤ k x) →
        ∀ᵐ x ∂μW, NW (MW k - MW l) x ≤ k x - l x)) ∧
      (∀ k : Lp ℝ 2 μW, Jv (MW k) = MV (Js k)) := by
  intro _σU _σV W _σW gU gW μW Js Jv MV NW
  let gV := g.restrictOpen V
  let μV := riemannianVolumeMeasure I V gV
  let F := flatNestedDiffeo (I := I) hVU
  let NV := (VectorPhysicalNorm.exists_unique_physical_vector_norm gV).choose
  let MW : Lp ℝ 2 μW →L[ℝ] TensorL2 1 0 gW :=
    Jv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (MV.comp Js.toContinuousLinearEquiv.toContinuousLinearMap)
  have hc (k : Lp ℝ 2 μW) : Jv (MW k) = MV (Js k) := Jv.apply_symm_apply _
  have sourceV := exists_unique_native_source_open_extension g V Z hZ hunit
  have hMV := sourceV.choose_spec.1.2.choose_spec.1.1
  have hF : MeasurePreserving F μV μW :=
    (exists_unique_native_nested_scalar_transport g hVU).2.1
  have hiF : MeasurePreserving F.symm μW μV :=
    (exists_unique_native_nested_scalar_transport g hVU).2.2.1
  have hJs (k : Lp ℝ 2 μW) : Js k =ᵐ[μV] fun x => k (F x) :=
    (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.1 k
  have hnorm (u : TensorL2 1 0 gW) : NV (Jv u) = Js (NW u) :=
    (native_nested_source_order g hVU).2.2.2.2.1 u
  have hcore (k : Lp ℝ 2 μW)
      (X : compactlySupportedSmoothTangentSections (I := I) (M := W)) :
      Integrable (fun x => k x * gW.inner x (Z x.val.val) (X.val x)) μW ∧
      ⟪MW k, (compactTangentTensorEquiv gW X : TensorL2 1 0 gW)⟫_ℝ =
        ∫ x, k x * gW.inner x (Z x.val.val) (X.val x) ∂μW := by
    obtain ⟨Y, hY, hJY⟩ :=
      (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.1 X
    let f : W → ℝ := fun x => k x * gW.inner x (Z x.val.val) (X.val x)
    let d : V → ℝ := fun x => Js k x * gV.inner x (Z x.val) (Y.val x)
    have he : d =ᵐ[μV] f ∘ F := by
      filter_upwards [hJs k] with x hx
      dsimp only [d, f, Function.comp_def]
      rw [hx, hY x]
      rfl
    have hd : Integrable d μV := (hMV.1 (Js k) Y).1
    have hf : Integrable f μW :=
      (hF.integrable_comp_emb F.toHomeomorph.measurableEmbedding).mp (hd.congr he)
    refine ⟨hf, ?_⟩
    calc
      ⟪MW k, (compactTangentTensorEquiv gW X : TensorL2 1 0 gW)⟫_ℝ =
          ⟪Jv (MW k), Jv (compactTangentTensorEquiv gW X)⟫_ℝ :=
        (Jv.inner_map_map _ _).symm
      _ = ⟪MV (Js k), (compactTangentTensorEquiv gV Y : TensorL2 1 0 gV)⟫_ℝ := by
        rw [hc, hJY]
      _ = ∫ x, d x ∂μV := (hMV.1 (Js k) Y).2
      _ = ∫ x, f (F x) ∂μV := integral_congr_ae he
      _ = ∫ x, f x ∂μW := hF.integral_comp F.toHomeomorph.measurableEmbedding f
  have hbound : ‖MW‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro k
    change ‖Jv.symm (MV (Js k))‖ ≤ _
    rw [Jv.symm.norm_map, one_mul]
    exact ((MV.le_opNorm (Js k)).trans
      (mul_le_mul_of_nonneg_right hMV.2.1 (norm_nonneg _))).trans_eq
        (by rw [one_mul, Js.norm_map])
  have hdom (k : Lp ℝ 2 μW) : ∀ᵐ x ∂μW, NW (MW k) x ≤ |k x| := by
    have hp := VectorPhysicalNorm.exists_unique_physical_vector_norm gV
    have hv := (hMV.2.2 NV hp.choose_spec.1.1 hp.choose_spec.1.2.1).1 (Js k)
    rw [← hc k, hnorm] at hv
    have hv' : ∀ᵐ x ∂μV, NW (MW k) (F x) ≤ |k (F x)| := by
      filter_upwards [hv, hJs (NW (MW k)), hJs k] with x hx hn hk
      rwa [hn, hk] at hx
    have hw := hiF.quasiMeasurePreserving.ae hv'
    simpa only [F.apply_symm_apply] using hw
  have hdiff (k l : Lp ℝ 2 μW) :
      ∀ᵐ x ∂μW, NW (MW k - MW l) x ≤ |k x - l x| := by
    have hh := hdom (k - l)
    rw [map_sub] at hh
    filter_upwards [hh, Lp.coeFn_sub k l] with x hx he
    simpa only [he, Pi.sub_apply] using hx
  have hord (k l : Lp ℝ 2 μW) (hle : ∀ᵐ x ∂μW, l x ≤ k x) :
      ∀ᵐ x ∂μW, NW (MW k - MW l) x ≤ k x - l x := by
    filter_upwards [hdiff k l, hle] with x hx he
    simpa only [abs_of_nonneg (sub_nonneg.mpr he)] using hx
  exact ⟨MW, ⟨hcore, hbound, hdom, hdiff, hord⟩, hc⟩

private lemma weighted_extension
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gU := g.restrictOpen U
    let gW := gU.restrictOpen W
    let μW := riemannianVolumeMeasure I W gW
    let Js := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    let Jv := (exists_unique_native_nested_vector_transport g hVU).choose
    let MU := (exists_unique_native_source_open_extension g U Z hZ hunit).choose_spec.1.2.choose
    let MV := (exists_unique_native_source_open_extension g V Z hZ hunit).choose_spec.1.2.choose
    let LW := (exists_unique_native_vector_open_extension gU W).choose
    ∀ MW : Lp ℝ 2 μW →L[ℝ] TensorL2 1 0 gW,
      (∀ k : Lp ℝ 2 μW, Jv (MW k) = MV (Js k)) →
      ∀ k : Lp ℝ 2 μW, LW (MW k) = MU (scalarOpenL2Isometry gU W k) := by
  intro _σU _σV W _σW gU gW μW Js Jv MU MV LW MW hc k
  have sourceV := exists_unique_native_source_open_extension g V Z hZ hunit
  have sourceU := exists_unique_native_source_open_extension g U Z hZ hunit
  let LV := (exists_unique_native_vector_open_extension g V).choose
  let LU := (exists_unique_native_vector_open_extension g U).choose
  have hLV := (exists_unique_native_vector_open_extension g V).choose_spec.1.1
  have hLU := (exists_unique_native_vector_open_extension g U).choose_spec.1.1
  have hLW := (exists_unique_native_vector_open_extension gU W).choose_spec.1.1
  have ht := (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.2.2.1
    LV LU LW hLV hLU hLW (MW k)
  let AU := sourceU.choose
  let AV := sourceV.choose
  have au := sourceU.choose_spec.1.1
  have av := sourceV.choose_spec.1.1
  have hu := sourceU.choose_spec.1.2.choose_spec.1.2 LU hLU (scalarOpenL2Isometry gU W k)
  have hv := sourceV.choose_spec.1.2.choose_spec.1.2 LV hLV (Js k)
  have ha : AV = AU := by
    have pu := (exists_unique_native_weighted_source_map g Z hZ hunit).choose_spec.2 AU au
    have pv := (exists_unique_native_weighted_source_map g Z hZ hunit).choose_spec.2 AV av
    exact pv.trans pu.symm
  apply LU.injective
  calc
    LU (LW (MW k)) = LV (Jv (MW k)) := ht.symm
    _ = LV (MV (Js k)) := congrArg LV (hc k)
    _ = AV (scalarOpenL2Isometry g V (Js k)) := hv
    _ = AU (scalarOpenL2Isometry g U (scalarOpenL2Isometry gU W k)) := by
      rw [ha, (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.2.2 k]
    _ = LU (MU (scalarOpenL2Isometry gU W k)) := hu.symm

omit [I.Boundaryless] in
private lemma weighted_unique (g : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, TangentSpace I x)
    (A B : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ] TensorL2 1 0 g)
    (ha : ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
      (X : compactlySupportedSmoothTangentSections (I := I) (M := M)),
      ⟪A k, (compactTangentTensorEquiv g X : TensorL2 1 0 g)⟫_ℝ =
        ∫ x, k x * g.inner x (Z x) (X.val x) ∂riemannianVolumeMeasure I M g)
    (hb : ∀ (k : Lp ℝ 2 (riemannianVolumeMeasure I M g))
      (X : compactlySupportedSmoothTangentSections (I := I) (M := M)),
      ⟪B k, (compactTangentTensorEquiv g X : TensorL2 1 0 g)⟫_ℝ =
        ∫ x, k x * g.inner x (Z x) (X.val x) ∂riemannianVolumeMeasure I M g) : A = B := by
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_right ℝ
  intro v
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  exact (ha k X).trans (hb k X).symm

/-- The same original weighted vector test gives coherent native sources on nested opens. -/
theorem exists_unique_native_nested_weighted_source
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M g, g.inner x (Z x) (Z x) ≤ 1) :
    nativeNestedWeightedSourceContract g hVU Z hZ hunit := by
  unfold nativeNestedWeightedSourceContract
  intro _σU _σV W _σW gU gW μM μW Js Jv MU MV LW RU RV RW NW
  have hp := weighted_source_data g hVU Z hZ hunit
  let MW := hp.choose
  have hpacket := hp.choose_spec.1
  have hc := hp.choose_spec.2
  have hext := weighted_extension g hVU Z hZ hunit MW hc
  refine ⟨MW, ⟨hpacket, hc, hext, ?_⟩, ?_⟩
  · intro k
    exact (hc (RW (RU k))).trans (congrArg MV ((native_nested_source_order g hVU).1 k))
  · intro MW' hMW'
    exact weighted_unique gW (fun x => Z x.val.val) MW' MW
      (fun k X => (hMW'.1.1 k X).2) (fun k X => (hpacket.1 k X).2)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
