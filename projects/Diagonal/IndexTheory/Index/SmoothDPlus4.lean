import IndexTheory.Index.MetricSelfDualSmoothProjection4
import DifferentialGeometry.Tensor.Exterior.Cotangent
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothDPlus4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4
open MetricSelfDualSmoothProjection4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pinned actual exterior derivative of the original smooth real covector. -/
def realExterior [BoundarylessManifold I M]
    (α : SmoothRealOneForm (I := I) (M := M)) : DifferentialForm I M 2 :=
  DifferentialForm.exteriorDerivative
    (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff)

/-- Postcomposition of genuine tangent two-forms with a fixed scalar linear map.
Smoothness is proved in the actual alternating bundle. -/
def mapRealTwoForm (L : ℝ →L[ℝ] ℂ) (θ : DifferentialForm I M 2) :
    SmoothComplexTwoForm (I := I) (M := M) where
  toFun x := L.compContinuousAlternatingMap (θ x)
  contMDiff_toFun := by
    intro x
    let er := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x
    let ec := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℂ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℂ
        (Bundle.Trivial M ℂ)) x
    rw [Bundle.Trivialization.contMDiffAt_section_iff ec
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
    have hr := (Bundle.Trivialization.contMDiffAt_section_iff er
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)).mp (θ.contMDiff x)
    let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R4 ℝ ℂ (Fin 2) L
    have h := A.contDiff.contMDiff.contMDiffAt.comp x hr
    apply h.congr_of_eventuallyEq
    filter_upwards [Filter.Eventually.of_forall (fun y : M => True.intro)] with y _
    dsimp only [er, ec, Function.comp_apply]
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    have hC : (trivializationAt ℂ (Bundle.Trivial M ℂ) x).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ ℂ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℂ y
    have hR : (trivializationAt ℝ (Bundle.Trivial M ℝ) x).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ ℝ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℝ y
    simp only [ContinuousAlternatingMap.inCoordinates,hC,hR]
    ext v
    rfl

@[simp] theorem mapRealTwoForm_apply (L : ℝ →L[ℝ] ℂ)
    (θ : DifferentialForm I M 2) (x : M) (v : Fin 2 → TangentSpace I x) :
    mapRealTwoForm L θ x v = L (θ x v) := rfl

section Exterior
variable [BoundarylessManifold I M]

theorem realExterior_add (α β : SmoothRealOneForm (I := I) (M := M)) :
    realExterior (α + β) = realExterior α + realExterior β := by
  have h : DifferentialForm.ofCotangent (fun x => (α + β) x) (α + β).contMDiff =
      DifferentialForm.ofCotangent (fun x => α x) α.contMDiff +
      DifferentialForm.ofCotangent (fun x => β x) β.contMDiff := by
    ext x v
    rfl
  exact (congrArg DifferentialForm.exteriorDerivative h).trans
    (DifferentialForm.exteriorDerivative_add _ _)

theorem realExterior_smul (r : ℝ) (α : SmoothRealOneForm (I := I) (M := M)) :
    realExterior (r • α) = r • realExterior α := by
  have h : DifferentialForm.ofCotangent (fun x => (r • α) x) (r • α).contMDiff =
      r • DifferentialForm.ofCotangent (fun x => α x) α.contMDiff := by
    ext x v
    rfl
  exact (congrArg DifferentialForm.exteriorDerivative h).trans
    (DifferentialForm.exteriorDerivative_smul _ _)

/-- Physical imaginary exterior derivative: i times d alpha, with no half factor. -/
def imaginaryExterior (α : SmoothRealOneForm (I := I) (M := M)) :
    SmoothComplexTwoForm (I := I) (M := M) :=
  mapRealTwoForm (Complex.I • Complex.ofRealCLM) (realExterior α)

theorem imaginaryExterior_apply (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    imaginaryExterior α x v = Complex.I * (realExterior α x v : ℂ) := rfl

theorem imaginaryExterior_imaginary (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    star (imaginaryExterior α x v) = -imaginaryExterior α x v := by
  rw [imaginaryExterior_apply]
  simp

theorem imaginaryExterior_add (α β : SmoothRealOneForm (I := I) (M := M)) :
    imaginaryExterior (α + β) = imaginaryExterior α + imaginaryExterior β := by
  ext x v
  simp only [imaginaryExterior_apply,realExterior_add,DifferentialForm.add_apply,
    ContinuousAlternatingMap.add_apply,Complex.ofReal_add,mul_add]
  rfl

theorem imaginaryExterior_smul (r : ℝ) (α : SmoothRealOneForm (I := I) (M := M)) :
    imaginaryExterior (r • α) = r • imaginaryExterior α := by
  ext x v
  simp only [imaginaryExterior_apply,realExterior_smul,DifferentialForm.smul_apply,
    ContinuousAlternatingMap.smul_apply]
  change Complex.I * (r * realExterior α x v : ℝ) = r • (Complex.I * (realExterior α x v : ℂ))
  simp only [Complex.ofReal_mul,Complex.real_smul]
  ring

/-- Actual chart derivative identity, with the original covector pulled into the
coordinate tangent frame before taking the ordinary exterior derivative. -/
theorem realExterior_chart (α : SmoothRealOneForm (I := I) (M := M))
    (c x : M) (hx : x ∈ (extChartAt I c).source) :
    (trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) c ⟨x, realExterior α x⟩).2 =
    extDeriv (fun y : R4 =>
      (trivializationAt (R4 [⋀^Fin 1]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 1) R4 (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) c
        ⟨(extChartAt I c).symm y,
          DifferentialForm.ofCotangent (fun z => α z) α.contMDiff
            ((extChartAt I c).symm y)⟩).2) ((extChartAt I c) x) :=
  DifferentialForm.exteriorDerivative_localRepresentation _ hx
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
end Exterior
section Metric
variable [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- Smooth d-plus on the physical imaginary covector i alpha, in the actual
metric C6 bundle and the existing positive-star convention. -/
def dPlus (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber :=
  projectSection C (fromComplexForm C g q hm hq (imaginaryExterior α))

theorem dPlus_add (α β : SmoothRealOneForm (I := I) (M := M)) :
    dPlus C g q hm hq (α + β) = dPlus C g q hm hq α + dPlus C g q hm hq β := by
  ext x
  change projection (fiberEquiv C g q x (imaginaryExterior (α + β) x)) =
    projection (fiberEquiv C g q x (imaginaryExterior α x)) +
    projection (fiberEquiv C g q x (imaginaryExterior β x))
  rw [imaginaryExterior_add]
  change projection (fiberEquiv C g q x (imaginaryExterior α x + imaginaryExterior β x)) = _
  rw [map_add,map_add]

theorem dPlus_smul (r : ℝ) (α : SmoothRealOneForm (I := I) (M := M)) :
    dPlus C g q hm hq (r • α) = r • dPlus C g q hm hq α := by
  ext x
  change projection (fiberEquiv C g q x (imaginaryExterior (r • α) x)) =
    r • projection (fiberEquiv C g q x (imaginaryExterior α x))
  rw [imaginaryExterior_smul]
  change projection (fiberEquiv C g q x (r • imaginaryExterior α x)) = _
  rw [LinearMapClass.map_smul_of_tower,map_smul]

/-- The actual smooth d-plus map is real linear on original smooth covectors. -/
def dPlusLinear : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun := dPlus C g q hm hq
  map_add' := dPlus_add C g q hm hq
  map_smul' := dPlus_smul C g q hm hq

omit hm hq in
theorem imaginaryExterior_coordinates_imaginary
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    conjugation (show C6 from fiberEquiv C g q x (imaginaryExterior α x)) =
      -(show C6 from fiberEquiv C g q x (imaginaryExterior α x)) := by
  change conjugation (tangentCoordinatesEquiv g x (q (C.indexAt x) x) (imaginaryExterior α x)) =
    -(tangentCoordinatesEquiv g x (q (C.indexAt x) x) (imaginaryExterior α x))
  rw [tangentCoordinatesEquiv_apply]
  ext p
  exact imaginaryExterior_imaginary α x _

/-- Exactly one positive-star projection; i d alpha is already imaginary. -/
theorem dPlus_value (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    (show C6 from dPlus C g q hm hq α x) =
      (1/2 : ℝ) • ((show C6 from fiberEquiv C g q x (imaginaryExterior α x)) +
        starOperator (show C6 from fiberEquiv C g q x (imaginaryExterior α x))) :=
  projection_of_imaginary _ (imaginaryExterior_coordinates_imaginary C g q α x)

/-- Every containing genuine spin frame uses the same original tangent two-form. -/
theorem dPlus_coordinates (α : SmoothRealOneForm (I := I) (M := M))
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ((complexCore C).localTriv i).linearMapAt ℂ x (dPlus C g q hm hq α x) =
      projection (tangentCoordinatesEquiv g x (q i x) (imaginaryExterior α x)) := by
  rw [show dPlus C g q hm hq α =
    projectSection C (fromComplexForm C g q hm hq (imaginaryExterior α)) from rfl,
    projectSection_coordinates C _ i x hx]
  congr 1
  rw [((complexCore C).localTriv i).coe_linearMapAt_of_mem (R := ℂ) hx]
  exact localTriv_fiberEquiv C g q hm i x hx _

section H3
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original smooth H3 embedding into the existing all-chart imaginary-self-dual range. -/
theorem dPlus_mem_allChartRange (α : SmoothRealOneForm (I := I) (M := M)) :
    HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb (dPlus C g q hm hq α) ∈
      allChartRange (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb imaginarySelfDual :=
  projectSection_mem_allChartRange C g ρ a b ha hb _
end H3
end Metric
end IndexTheory.Index.SmoothDPlus4
