import IndexTheory.Index.MetricComplexTwoFormModel4
import IndexTheory.Index.MetricComplexCotangent

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
open Bundle Set
open scoped Manifold ContDiff Matrix
namespace IndexTheory.Index.MetricComplexTwoForm4
open Spin4 Spin4.IntrinsicCurvatureAction4 TwoFormRepresentation4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Actual exterior-square spin-c tangent action in the Hermitian coefficient model. -/
def action (g : CliffordSpinC4) : C6 →L[ℂ] C6 :=
  (((exteriorSquare (realEndMatrix (spinCTangentCLM g))).map Complex.ofRealHom).toEuclideanLin).toContinuousLinearMap

@[simp] theorem action_apply (g : CliffordSpinC4) (z : C6) :
    action g z = WithLp.toLp 2 (spinCTwoFormAction g z.ofLp) := rfl

private theorem tangent_one : realEndMatrix (spinCTangentCLM 1) = 1 := by
  ext i j
  simp [realEndMatrix,spinCTangentCLM,map_one,Matrix.one_apply]

private theorem tangent_mul (g h : CliffordSpinC4) :
    realEndMatrix (spinCTangentCLM (g*h)) =
      realEndMatrix (spinCTangentCLM g) * realEndMatrix (spinCTangentCLM h) := by
  rw [← realEndMatrix_comp]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change spinCTangentIsometry (g*h) v = spinCTangentIsometry g (spinCTangentIsometry h v)
  rw [map_mul]
  rfl

@[simp] theorem action_one : action 1 = ContinuousLinearMap.id ℂ C6 := by
  ext z
  simp [action,tangent_one,exteriorSquare_one]

/-- The same actual transition order as the supplied spin-c cocycle. -/
theorem action_mul (g h : CliffordSpinC4) : action (g*h) = (action g).comp (action h) := by
  ext z
  simp only [action,tangent_mul,exteriorSquare_mul,Matrix.map_mul,
    Matrix.toLpLin_mul_same,LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply,ContinuousLinearMap.comp_apply]

/-- Actual increasing-pair coordinate covariance, with no norm replacement. -/
theorem coordinates_action {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : V [⋀^Fin 2]→L[ℝ] ℂ)
    (q r : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (g : CliffordSpinC4)
    (hg : spinCTangentIsometry g = q.symm.trans r) :
    action g (coordinates (fun i => q.symm (EuclideanSpace.single i 1)) α) =
      coordinates (fun i => r.symm (EuclideanSpace.single i 1)) α := by
  exact congrArg (WithLp.toLp 2) (complexFormCoordinates_coframe α q r g hg).symm

/-- Exterior-square transitions preserve the genuine exterior Hermitian norm. -/
theorem action_norm (g : CliffordSpinC4) (z : C6) : ‖action g z‖ = ‖z‖ := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let α := (coordinatesEquiv e.toBasis).symm z
  have he : coordinates e α = z := (coordinatesEquiv e.toBasis).apply_symm_apply z
  have ht := coordinates_action α (LinearIsometryEquiv.refl ℝ _) (spinCTangentIsometry g) g (by ext v; rfl)
  have hm : (fun i => (spinCTangentIsometry g).symm (EuclideanSpace.single i 1)) =
      (e.map (spinCTangentIsometry g).symm : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
    funext i
    simp [e,OrthonormalBasis.map_apply,EuclideanSpace.basisFun_apply]
  have hstd : (fun i => (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))).symm
      (EuclideanSpace.single i 1)) = (e : Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
    funext i
    simp only [e,EuclideanSpace.basisFun_apply]
    rfl
  rw [hstd,hm,he] at ht
  rw [ht,coordinates_norm_eq (e.map (spinCTangentIsometry g).symm) e α,he]

/-- Every induced transition is unitary on the SAME Hermitian model. -/
theorem action_inner (g : CliffordSpinC4) (z w : C6) :
    inner ℂ (action g z) (action g w) = inner ℂ z w :=
  (show C6 →ₗᵢ[ℂ] C6 from
    { toLinearMap := (action g).toLinearMap, norm_map' := action_norm g }).inner_map_map z w

private def matrixActionCLM : Matrix (Fin 6) (Fin 6) ℂ →L[ℝ] (C6 →L[ℂ] C6) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun A => A.toEuclideanLin.toContinuousLinearMap
      map_add' := by intro A B; ext z; simp
      map_smul' := by intro c A; ext z; simp } :
    Matrix (Fin 6) (Fin 6) ℂ →L[ℂ] (C6 →L[ℂ] C6)).restrictScalars ℝ

private theorem exterior_matrix_contDiff :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 4) (Fin 4) ℝ =>
      (exteriorSquare A).map Complex.ofRealHom) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  have he (i j : Fin 4) : ContDiff ℝ ∞ (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) :=
    contDiff_apply_apply ℝ ℝ i j
  exact Complex.ofRealCLM.contDiff.comp
    (((he (pairFirst p) (pairFirst q)).mul (he (pairSecond p) (pairSecond q))).sub
      ((he (pairFirst p) (pairSecond q)).mul (he (pairSecond p) (pairFirst q))))

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- Smoothness is inherited from the canonical tangent matrices of C. -/
theorem contMDiffOn_action (i j : ι) :
    ContMDiffOn I 𝓘(ℝ,C6 →L[ℂ] C6) ∞
      (fun x => action (C.transition i j x)) (C.baseSet i ∩ C.baseSet j) := by
  exact matrixActionCLM.contDiff.contMDiff.comp_contMDiffOn
    (exterior_matrix_contDiff.contMDiff.comp_contMDiffOn
      (realEndMatrixCLM.contDiff.contMDiff.comp_contMDiffOn (C.contMDiffOn_tangentAction i j)))

/-- The genuine metric complex two-form core on exactly C's cover. -/
def complexCore : VectorBundleCore ℂ M C6 ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x := action (C.transition i j x)
  coordChange_self i x hx v := by rw [C.transition_self i x hx,action_one]; rfl
  continuousOn_coordChange i j := (contMDiffOn_action C i j).continuousOn
  coordChange_comp i j k x hx v := by
    change ((action (C.transition j k x)).comp (action (C.transition i j x))) v = _
    rw [← action_mul,C.transition_comp i j k x hx]

def realCore : VectorBundleCore ℝ M C6 ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x := ((complexCore C).coordChange i j x).restrictScalars ℝ
  coordChange_self := (complexCore C).coordChange_self
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.restrictScalarsL ℂ C6 C6 ℝ ℝ).continuous.comp_continuousOn
      ((complexCore C).continuousOn_coordChange i j)
  coordChange_comp := (complexCore C).coordChange_comp

theorem realCore_sameFiberBundleCore :
    (realCore C).toFiberBundleCore = (complexCore C).toFiberBundleCore := rfl

instance realVectorBundle : VectorBundle ℝ C6 (complexCore C).Fiber :=
  (realCore C).vectorBundle
instance realCoreIsContMDiff : (realCore C).IsContMDiff I ∞ where
  contMDiffOn_coordChange i j :=
    (ContinuousLinearMap.restrictScalarsL ℂ C6 C6 ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_action C i j)
instance contMDiffVectorBundle : ContMDiffVectorBundle ∞ C6 (complexCore C).Fiber I :=
  (realCore C).instContMDiffVectorBundle
instance fiberNormedAddCommGroup (x : M) : NormedAddCommGroup ((complexCore C).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup C6)
instance fiberInnerProductSpace (x : M) : InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  inferInstanceAs (InnerProductSpace ℂ C6)
instance unitaryAtlas : HermitianSectionL2.UnitaryAtlas C6 (complexCore C).Fiber where
  inner_trivializationAt x₀ x _ v w := action_inner (C.transition (C.indexAt x) (C.indexAt x₀) x) v w

end Core

section Geometry
open DifferentialGeometry Spin4.BundleCliffordCompatibility4
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

private def frameBasis (x : M) (p : MetricTangentCoframe g x) :
    Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (p.toContinuousLinearEquiv g).symm.toLinearEquiv

private theorem frameBasis_apply (x : M) (p : MetricTangentCoframe g x) (i : Fin 4) :
    frameBasis g x p i = (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1) := by
  simp [frameBasis,EuclideanSpace.basisFun_apply]

/-- The actual original tangent alternating form, in a supplied metric coframe. -/
def tangentCoordinatesEquiv (x : M) (p : MetricTangentCoframe g x) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) ≃L[ℂ] C6 :=
  coordinatesEquiv (frameBasis g x p)

@[simp] theorem tangentCoordinatesEquiv_apply (x : M) (p : MetricTangentCoframe g x)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) :
    tangentCoordinatesEquiv g x p α =
      coordinates (fun i => (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1)) α := by
  change coordinates (frameBasis g x p) α = _
  congr 1
  funext i
  exact frameBasis_apply g x p i

/-- A faithful fiber equivalence with the original complex-valued real alternating forms. -/
def fiberEquiv (x : M) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) ≃L[ℂ] (complexCore C).Fiber x :=
  tangentCoordinatesEquiv g x (q (C.indexAt x) x)

/-- Every containing spin chart computes the original form's actual coefficients. -/
theorem localTriv_fiberEquiv (hm : MatchesMetricCoframes (C := C) g q)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) :
    ((complexCore C).localTriv i ⟨x,fiberEquiv C g q x α⟩).2 =
      tangentCoordinatesEquiv g x (q i x) α := by
  change action (C.transition (C.indexAt x) i x)
    (tangentCoordinatesEquiv g x (q (C.indexAt x) x) α) = _
  rw [tangentCoordinatesEquiv_apply,tangentCoordinatesEquiv_apply]
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact coordinates_action α (q (C.indexAt x) x) (q i x)
    (C.transition (C.indexAt x) i x) (hm _ _ x ⟨C.mem_baseSet_at x,hx⟩)

/-- The new fiber norm is computed by any containing orthonormal coframe,
without equating it to the raw continuous alternating-map operator norm. -/
theorem fiberEquiv_norm_sq (hm : MatchesMetricCoframes (C := C) g q)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) :
    ‖fiberEquiv C g q x α‖ ^ 2 = ∑ p : Fin 6,
      ‖α ![(q i x).toContinuousLinearEquiv g |>.symm (EuclideanSpace.single (pairFirst p) 1),
        (q i x).toContinuousLinearEquiv g |>.symm (EuclideanSpace.single (pairSecond p) 1)]‖ ^ 2 := by
  have hn := action_norm (C.transition (C.indexAt x) i x) (fiberEquiv C g q x α)
  change ‖((complexCore C).localTriv i ⟨x,fiberEquiv C g q x α⟩).2‖ = _ at hn
  rw [localTriv_fiberEquiv C g q hm i x hx] at hn
  exact (congrArg (fun t : ℝ => t ^ 2) hn.symm).trans (by
    rw [tangentCoordinatesEquiv_apply,coordinates_norm_sq])

/-- The original actual determinant-curvature two-form section carrier. -/
abbrev SmoothComplexTwoForm := ContMDiffSection I (R4 [⋀^Fin 2]→L[ℝ] ℂ) ∞
  (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℂ (Bundle.Trivial M ℂ))

variable (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- Original smooth alternating forms give smooth Hermitian coefficient sections. -/
def fromComplexForm (α : SmoothComplexTwoForm (I := I) (M := M)) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun x := fiberEquiv C g q x (α x)
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section]
    have ha := contMDiffAt_metricTwoFormCoordinates g q hq (fun y => α y)
      (C.indexAt x) x (C.mem_baseSet_at x) α.contMDiff.contMDiffAt
    have hc : ContMDiffAt I 𝓘(ℝ,C6) ∞ (fun y => WithLp.toLp 2
        (complexFormCoordinates (α y) (fun a => ((q (C.indexAt x) y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))) x :=
      PiLp.contDiff_toLp.contMDiff.contMDiffAt.comp x ha
    apply hc.congr_of_eventuallyEq
    filter_upwards [(C.isOpen_baseSet (C.indexAt x)).mem_nhds (C.mem_baseSet_at x)] with y hy
    change ((complexCore C).localTriv (C.indexAt x)
      ⟨y,fiberEquiv C g q y (α y)⟩).2 = coordinates _ (α y)
    rw [localTriv_fiberEquiv C g q hm _ y hy,tangentCoordinatesEquiv_apply]

private theorem evaluation_pullback (x : M) (p : MetricTangentCoframe g x)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ) :
    ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm
      (tangentCoordinatesEquiv g x p α)).compContinuousLinearMap
      (p.toContinuousLinearEquiv g).toContinuousLinearMap = α := by
  apply (tangentCoordinatesEquiv g x p).injective
  rw [tangentCoordinatesEquiv_apply]
  ext r
  change ((coordinatesEquiv _).symm (tangentCoordinatesEquiv g x p α))
    ((p.toContinuousLinearEquiv g).toContinuousLinearMap ∘
      ![(p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairFirst r) 1),
        (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond r) 1)]) = _
  have he : ((p.toContinuousLinearEquiv g).toContinuousLinearMap ∘
      ![(p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairFirst r) 1),
        (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond r) 1)]) =
      ![EuclideanSpace.single (pairFirst r) 1,EuclideanSpace.single (pairSecond r) 1] := by
    funext k
    fin_cases k <;> simp
  rw [he]
  have hh := congrArg (fun z : C6 => z r)
    ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).apply_symm_apply
      (tangentCoordinatesEquiv g x p α))
  simpa only [coordinatesEquiv_apply,coordinates,complexFormCoordinates,
    OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply] using hh

/-- Smooth inverse into the SAME original alternating-map bundle. -/
def toComplexForm (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    SmoothComplexTwoForm (I := I) (M := M) where
  toFun x := (fiberEquiv C g q x).symm (s x)
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id,?_⟩
    let i := C.indexAt x
    have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
    let e := trivializationAt R4 (TangentSpace I) x
    let T (y : M) : R4 →L[ℝ] R4 :=
      ((q i y).toContinuousLinearEquiv g).toContinuousLinearMap.comp (e.symmL ℝ y)
    have hT : ContMDiffAt I 𝓘(ℝ,R4 →L[ℝ] R4) ∞ T x := by
      apply contMDiffAt_clm_of_pointwise
      intro v
      exact contMDiffAt_metricCoframe_section g (q i) (C.isOpen_baseSet i)
        (hq i) hx ((e.contMDiffOn_symmL_section v).contMDiffAt
          (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt R4 (TangentSpace I) x)))
    let : MemTrivializationAtlas ((realCore C).localTriv i) := ⟨⟨i,rfl⟩⟩
    have hs := (((realCore C).localTriv i).contMDiffAt_section_iff hx).mp
      s.contMDiff.contMDiffAt
    have hQ := ((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.contMDiffAt.comp x hs
    have hpull : ContDiff ℝ ∞ (fun L : R4 →L[ℝ] R4 =>
        (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
          (R4 [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] (R4 [⋀^Fin 2]→L[ℝ] ℂ))) :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_real
        (F₁ := R4) (F₂ := ℂ) (ι := Fin 2)).of_le (by simp)
    have hh := (hpull.contMDiff.contMDiffAt.comp x hT).clm_apply hQ
    apply hh.congr_of_eventuallyEq
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    have hid : (trivializationAt ℂ (Bundle.Trivial M ℂ) x).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ ℂ := Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℂ y
    simp only [ContinuousAlternatingMap.inCoordinates,hid]
    have hl := localTriv_fiberEquiv C g q hm i y hy ((fiberEquiv C g q y).symm (s y))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hl
    symm
    change (((coordinatesEquiv (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).symm
      (((complexCore C).localTriv i ⟨y,s y⟩).2)).compContinuousLinearMap
      (((q i y).toContinuousLinearEquiv g).toContinuousLinearMap.comp (e.symmL ℝ y))) = _
    rw [hl]
    have he := evaluation_pullback g y (q i y) ((fiberEquiv C g q y).symm (s y))
    exact congrArg (fun α => α.compContinuousLinearMap (e.symmL ℝ y)) he

@[simp] theorem to_fromComplexForm (α : SmoothComplexTwoForm (I := I) (M := M)) :
    toComplexForm C g q hm hq (fromComplexForm C g q hm hq α) = α := by
  ext x v
  exact congrArg (fun a => a v) ((fiberEquiv C g q x).symm_apply_apply (α x))

@[simp] theorem from_toComplexForm (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    fromComplexForm C g q hm hq (toComplexForm C g q hm hq s) = s := by
  ext x
  exact (fiberEquiv C g q x).apply_symm_apply (s x)

end Geometry

end IndexTheory.Index.MetricComplexTwoForm4
