import IndexTheory.Index.SmoothDPlus4
import IndexTheory.Index.SpinCBundleConnectionSmooth4
import IndexTheory.Index.SpinCDeterminantCurvatureDescent4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DeterminantCurvatureVariation4
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4 Spin4.BundleSquareTransport4
open Spin4.DeterminantConnection4 Spin4.DeterminantCurvature4 Spin4.DeterminantCurvatureDescent4
open SmoothDPlus4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

private instance : ∀ x, IsTopologicalAddGroup (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩

omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- Smooth moving-frame determinant components give smoothness of the actual
descended determinant connection, on its original line bundle. -/
theorem determinantCovariantDerivative_contMDiff
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q) :
    A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ := by
  constructor
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  apply Spin4.BundleConnectionSmooth4.contMDiff_coreChartCovariantDerivative
    C.determinantRealCore A.determinantOperatorForm A.determinantOperatorForm_overlap
    g q R.frame_smooth ?_ (by simpa using hs)
  intro i a
  exact (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)).contDiff.contMDiff.comp_contMDiffOn
    (R.determinant_smooth i a)

private theorem extDeriv_covector (b : R4 → R4 →L[ℝ] ℝ) (x X Y : R4) :
    extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1) (b y))
      x ![X,Y] = realExteriorDerivative b x X Y := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R4) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  change extDeriv (fun y => L (b y)) x ![X,Y] = _
  change (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (L ∘ b) x)) ![X,Y] = _
  rw [L.comp_fderiv]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    L, realExteriorDerivative]
  change ((fderiv ℝ b x) X) Y + -((fderiv ℝ b x) Y) X = _
  rfl

omit [BoundarylessManifold I M] in
private theorem coordinate_one_pullback
    (α : SmoothRealOneForm (I := I) (M := M)) (a : M) {z : R4}
    (hz : z ∈ (extChartAt I a).target) :
    (trivializationAt (R4 [⋀^Fin 1]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 1) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) a
      ⟨(extChartAt I a).symm z,
        DifferentialForm.ofCotangent (fun x => α x) α.contMDiff ((extChartAt I a).symm z)⟩).2 =
    ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1)
      (inverseChartPullback (fun x => α x) a z) := by
  ext v
  rw [continuousAlternatingMap_trivializationAt_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    DifferentialForm.ofCotangent_apply]
  have hy : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  rw [TangentBundle.symmL_trivializationAt hy, I.range_eq_univ, mfderivWithin_univ,
    (extChartAt I a).right_inv hz]
  rfl

/-- At its actual chart center, the pinned intrinsic exterior derivative is
the antisymmetrized derivative of the genuine inverse-chart covector. -/
theorem realExterior_center
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) (X Y : TangentSpace I x) :
    realExterior α x ![X,Y] =
      realExteriorDerivative (inverseChartPullback (fun y => α y) x) (extChartAt I x x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) := by
  have he := realExterior_chart α x x (mem_extChartAt_source x)
  have hg : (fun y : R4 =>
      (trivializationAt (R4 [⋀^Fin 1]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 1) R4 (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) x
        ⟨(extChartAt I x).symm y,
          DifferentialForm.ofCotangent (fun z => α z) α.contMDiff ((extChartAt I x).symm y)⟩).2)
      =ᶠ[𝓝 (extChartAt I x x)]
      (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1)
        (inverseChartPullback (fun z => α z) x y)) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with y hy
    exact coordinate_one_pullback α x hy
  rw [hg.extDeriv_eq] at he
  have hv := congrArg (fun L : R4 [⋀^Fin 2]→L[ℝ] ℝ =>
      L ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) X,
        (tangentSpaceModelContinuousLinearEquiv (I := I) x) Y]) he
  rw [extDeriv_covector] at hv
  rw [continuousAlternatingMap_trivializationAt_apply] at hv
  have ht (v : TangentSpace I x) :
      (trivializationAt R4 (TangentSpace I) x).symmL ℝ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x) v) = v := by
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
    exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v
  have hvectors :
      ((trivializationAt R4 (TangentSpace I) x).symmL ℝ x) ∘
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) X,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) Y] = ![X,Y] := by
    funext i
    fin_cases i <;> exact ht _
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hvectors] using hv

variable [T2Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

private instance perturbed_smooth
    (α : SmoothRealOneForm (I := I) (M := M)) :
    (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
  determinantCovariantDerivative_contMDiff _ g q
    (perturbedGeometricForms_regularity g q hm hq α)

/-- The actual perturbed determinant connection has intrinsic curvature
`F_ref + i d alpha`, acting on every vector of the same original line. -/
theorem perturbed_riemannOp
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (X Y : TangentSpace I x) (v : C.determinantCore.Fiber x) :
    riemannOp (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative x X Y v =
      (determinantCurvatureValue C x X Y + imaginaryExterior α x ![X,Y]) • v := by
  let A := perturbedGeometricForms g q hm hq α
  let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q
      (perturbedGeometricForms_regularity g q hm hq α)
  have hz : extChartAt I x x ∈ metricChartFrameDomain (I := I) x (C.baseSet (C.indexAt x)) := by
    refine ⟨mem_extChartAt_target x,?_⟩
    change (extChartAt I x).symm (extChartAt I x x) ∈ C.baseSet (C.indexAt x)
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact C.mem_baseSet_at x
  have h := chartConnectionCurvature_inverseChart_eq_riemannOp A.determinantCovariantDerivative
    (C.determinantCore.localTriv (C.indexAt x)) x (C.mem_baseSet_at x)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) (show ℂ from v)
  simp only [ContinuousLinearEquiv.symm_apply_apply,determinant_selected_triv_symm,
    determinant_selected_triv_apply] at h
  have hc := perturbedDeterminantConnection_curvature g q hm hq α (C.indexAt x) x hz
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) (show ℂ from v)
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hr := determinantChartCurvatureTwoForm_inverseChart C x X Y
  rw [determinantChartCurvatureTwoForm_apply C (C.indexAt x) hf hz.2] at hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr
  rw [hr, ← realExterior_center α x X Y] at hc
  exact h.symm.trans hc

/-- Scalar curvature evaluated on the unit of the actual determinant fiber. -/
def curvatureValue (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (X Y : TangentSpace I x) : ℂ :=
  show ℂ from riemannOp (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative
    x X Y (show C.determinantCore.Fiber x from (1 : ℂ))

omit [I.Boundaryless] in
private theorem curvatureValue_self (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (X : TangentSpace I x) : curvatureValue g q hm hq α x X X = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  exact riemannOp_swap (perturbedGeometricForms g q hm hq α).determinantCovariantDerivative
    x X X (show C.determinantCore.Fiber x from (1 : ℂ))

/-- Intrinsic alternating curvature, defined from the genuine Riemann operator. -/
def curvatureForm (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ where
  toFun v := curvatureValue g q hm hq α x (v 0) (v 1)
  map_update_add' v i a b := by
    fin_cases i <;> simp [curvatureValue,map_add,add_apply]
  map_update_smul' v i r a := by
    fin_cases i <;> simp [curvatureValue,map_smul,smul_apply] <;> rfl
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      rw [hv]
      exact curvatureValue_self g q hm hq α x _
    · change v 1 = v 0 at hv
      rw [hv]
      exact curvatureValue_self g q hm hq α x _
    · exact False.elim (hij rfl)
  cont := by
    unfold curvatureValue
    fun_prop

/-- The actual intrinsic two-form equals reference curvature plus physical `i d alpha`. -/
theorem curvatureForm_eq (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    curvatureForm g q hm hq α x = determinantCurvatureTwoForm C x + imaginaryExterior α x := by
  ext v
  have h := perturbed_riemannOp g q hm hq α x (v 0) (v 1)
    (show C.determinantCore.Fiber x from (1 : ℂ))
  have hv : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  change curvatureValue g q hm hq α x (v 0) (v 1) =
    determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior α x v
  change curvatureValue g q hm hq α x (v 0) (v 1) =
    (determinantCurvatureValue C x (v 0) (v 1) + imaginaryExterior α x ![v 0,v 1]) * 1 at h
  simpa only [mul_one,hv] using h

/-- Smoothness is proved for the intrinsic curvature of the actual connection. -/
def curvatureSection (α : SmoothRealOneForm (I := I) (M := M)) :
    MetricComplexTwoForm4.SmoothComplexTwoForm (I := I) (M := M) where
  toFun := curvatureForm g q hm hq α
  contMDiff_toFun := by
    simp_rw [curvatureForm_eq]
    exact (determinantCurvatureSection C + imaginaryExterior α).contMDiff

theorem curvatureSection_eq (α : SmoothRealOneForm (I := I) (M := M)) :
    curvatureSection g q hm hq α = determinantCurvatureSection C + imaginaryExterior α := by
  apply ContMDiffSection.ext
  intro x
  exact curvatureForm_eq g q hm hq α x

open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4 MetricSelfDualProjection4

/-- The genuine intrinsic curvature in the original metric C6 exterior bundle. -/
def curvatureC6 (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber :=
  fromComplexForm C g q hm hq (curvatureSection g q hm hq α)

/-- Positive-star part of that actual curvature, with the existing orientation. -/
def positiveCurvature (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber :=
  projectSection C (curvatureC6 g q hm hq α)

/-- Actual affine curvature law in the SAME self-dual metric C6 bundle. -/
theorem positiveCurvature_eq (α : SmoothRealOneForm (I := I) (M := M)) :
    positiveCurvature g q hm hq α =
      projectSection C (fromComplexForm C g q hm hq (determinantCurvatureSection C)) +
        dPlus C g q hm hq α := by
  apply ContMDiffSection.ext
  intro x
  change projection (fiberEquiv C g q x (curvatureForm g q hm hq α x)) =
    projection (fiberEquiv C g q x (determinantCurvatureTwoForm C x)) +
      projection (fiberEquiv C g q x (imaginaryExterior α x))
  rw [curvatureForm_eq,map_add,map_add]

/-- Every actual moving frame sees the same intrinsic connection curvature. -/
theorem positiveCurvature_coordinates
    (α : SmoothRealOneForm (I := I) (M := M)) (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ((complexCore C).localTriv i).linearMapAt ℂ x (positiveCurvature g q hm hq α x) =
      projection (tangentCoordinatesEquiv g x (q i x) (curvatureForm g q hm hq α x)) := by
  rw [show positiveCurvature g q hm hq α = projectSection C (curvatureC6 g q hm hq α) from rfl,
    projectSection_coordinates C _ i x hx]
  congr 1
  rw [((complexCore C).localTriv i).coe_linearMapAt_of_mem (R := ℂ) hx]
  exact localTriv_fiberEquiv C g q hm i x hx _

end IndexTheory.Index.DeterminantCurvatureVariation4
