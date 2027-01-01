/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.NestedVectorTransport
import RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm

/-! # Native source restriction and order across nested carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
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

def nativeNestedSourceOrderContract
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gU := g.restrictOpen U
    let gV := g.restrictOpen V
    let gW := gU.restrictOpen W
    let μM := riemannianVolumeMeasure I M g
    let μV := riemannianVolumeMeasure I V gV
    let μW := riemannianVolumeMeasure I W gW
    let Js := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    let Jv := (exists_unique_native_nested_vector_transport g hVU).choose
    let RU := (exists_unique_scalar_open_L2_restriction g U).choose
    let RV := (exists_unique_scalar_open_L2_restriction g V).choose
    let RW := (exists_unique_scalar_open_L2_restriction gU W).choose
    let NV := (VectorPhysicalNorm.exists_unique_physical_vector_norm gV).choose
    let NW := (VectorPhysicalNorm.exists_unique_physical_vector_norm gW).choose
    (∀ k : Lp ℝ 2 μM, Js (RW (RU k)) = RV k) ∧
    Js.toContinuousLinearEquiv.toContinuousLinearMap.comp (RW.comp RU) = RV ∧
    (∀ f l : Lp ℝ 2 μW,
      (∀ᵐ x ∂μW, f x ≤ l x) ↔ (∀ᵐ x ∂μV, Js f x ≤ Js l x)) ∧
    (∀ f l : Lp ℝ 2 μV,
      (∀ᵐ x ∂μV, f x ≤ l x) ↔ (∀ᵐ x ∂μW, Js.symm f x ≤ Js.symm l x)) ∧
    (∀ u : TensorL2 1 0 gW, NV (Jv u) = Js (NW u)) ∧
    (∀ (u : TensorL2 1 0 gW) (k : Lp ℝ 2 μW),
      (∀ᵐ x ∂μW, NW u x ≤ k x) ↔ (∀ᵐ x ∂μV, NV (Jv u) x ≤ Js k x))

private lemma order_of_composition {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} (F : B → A) (hF : MeasurePreserving F ν μ)
    (J : Lp ℝ 2 μ → Lp ℝ 2 ν)
    (hJ : ∀ f, J f =ᵐ[ν] fun x => f (F x))
    (f l : Lp ℝ 2 μ) (h : ∀ᵐ x ∂μ, f x ≤ l x) :
    ∀ᵐ x ∂ν, J f x ≤ J l x := by
  have hp := hF.quasiMeasurePreserving.ae h
  filter_upwards [hJ f, hJ l, hp] with x hf hl hx
  rwa [hf, hl]

omit [I.Boundaryless] in
private lemma physical_norm_core (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
        (compactTangentTensorEquiv g X) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
  have he : reconstructVectorField g (compactTangentTensorEquiv g X) = X.val :=
    reconstructVectorField_vectorCoreToTensor g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support X
  simpa only [he] using
    (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose_spec.1.2.1
      (compactTangentTensorEquiv g X)

/-- Canonical direct and nested restrictions, order and physical vector length agree. -/
theorem native_nested_source_order
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedSourceOrderContract g hVU := by
  unfold nativeNestedSourceOrderContract
  intro _σU _σV W _σW gU gV gW μM μV μW Js Jv RU RV RW NV NW
  let F := flatNestedDiffeo (I := I) hVU
  have hJs : ∀ f : Lp ℝ 2 μW, Js f =ᵐ[μV] fun x => f (F x) :=
    (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.1
  have hJi : ∀ f : Lp ℝ 2 μV, Js.symm f =ᵐ[μW] fun x => f (F.symm x) :=
    (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.2.1
  have hF : MeasurePreserving F μV μW :=
    (exists_unique_native_nested_scalar_transport g hVU).2.1
  have hiF : MeasurePreserving F.symm μW μV :=
    (exists_unique_native_nested_scalar_transport g hVU).2.2.1
  have hex : ∀ f : Lp ℝ 2 μW,
      scalarOpenL2Isometry g V (Js f) =
        scalarOpenL2Isometry g U (scalarOpenL2Isometry gU W f) :=
    (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.2.2
  have hRU : RU = (scalarOpenL2Isometry g U).toContinuousLinearMap.adjoint :=
    (exists_unique_scalar_open_L2_restriction g U).choose_spec.1.2.2.1
  have hRV : RV = (scalarOpenL2Isometry g V).toContinuousLinearMap.adjoint :=
    (exists_unique_scalar_open_L2_restriction g V).choose_spec.1.2.2.1
  have hRW : RW = (scalarOpenL2Isometry gU W).toContinuousLinearMap.adjoint :=
    (exists_unique_scalar_open_L2_restriction gU W).choose_spec.1.2.2.1
  have hr (k : Lp ℝ 2 μM) : Js (RW (RU k)) = RV k := by
    apply ext_inner_right ℝ
    intro v
    rw [Js.inner_map_eq_flip, hRW, hRU, hRV]
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪k, scalarOpenL2Isometry g U
      (scalarOpenL2Isometry gU W (Js.symm v))⟫_ℝ = ⟪k, scalarOpenL2Isometry g V v⟫_ℝ
    rw [← hex, Js.apply_symm_apply]
  have hfwd (f l : Lp ℝ 2 μW) (h : ∀ᵐ x ∂μW, f x ≤ l x) :
      ∀ᵐ x ∂μV, Js f x ≤ Js l x := order_of_composition F hF Js hJs f l h
  have hinv (f l : Lp ℝ 2 μV) (h : ∀ᵐ x ∂μV, f x ≤ l x) :
      ∀ᵐ x ∂μW, Js.symm f x ≤ Js.symm l x :=
    order_of_composition F.symm hiF Js.symm hJi f l h
  have ho (f l : Lp ℝ 2 μW) :
      (∀ᵐ x ∂μW, f x ≤ l x) ↔ (∀ᵐ x ∂μV, Js f x ≤ Js l x) := by
    refine ⟨hfwd f l, ?_⟩
    intro h
    simpa only [Js.symm_apply_apply] using hinv (Js f) (Js l) h
  have hoi (f l : Lp ℝ 2 μV) :
      (∀ᵐ x ∂μV, f x ≤ l x) ↔ (∀ᵐ x ∂μW, Js.symm f x ≤ Js.symm l x) := by
    refine ⟨hinv f l, ?_⟩
    intro h
    simpa only [Js.apply_symm_apply] using hfwd (Js.symm f) (Js.symm l) h
  have hn : ∀ u : TensorL2 1 0 gW, NV (Jv u) = Js (NW u) :=
    (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.2.2.2 Js NV NW
      hJs (VectorPhysicalNorm.exists_unique_physical_vector_norm gV).choose_spec.1.1
      (VectorPhysicalNorm.exists_unique_physical_vector_norm gW).choose_spec.1.1
      (physical_norm_core gV) (physical_norm_core gW)
  refine ⟨hr, ?_, ho, hoi, hn, ?_⟩
  · exact ContinuousLinearMap.ext hr
  · intro u k
    rw [hn]
    exact ho (NW u) k

end DifferentialGeometry.Integral.L2
