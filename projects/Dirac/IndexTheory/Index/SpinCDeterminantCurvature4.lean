import IndexTheory.Index.SpinCDeterminantConnection4
import IndexTheory.Index.ManifoldPontryagin

/-!
# Curvature of the constructed determinant connection

Extract the genuine local coefficient of the partition-constructed unitary
connection. Along any local parametrization smooth at the point, its curvature
is the exterior derivative of that coefficient. The scalar curvature is
imaginary, alternating and independent of the determinant trivialization.

These results use the actual determinant bundle and actual covariant derivative.
They do not identify a de Rham class with the integral first Chern class, nor
prove a global index or Weitzenbock formula.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace IndexTheory.Index.Spin4.DeterminantCurvature4
open Spin4

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
  [∀ x, IsTopologicalAddGroup (Z.Fiber x)] [∀ x, ContinuousSMul ℝ (Z.Fiber x)]

private instance coreTrivMemAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

theorem coreChartCovariantDerivative_connectionForm
    (B : ι → ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (hB : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ X : TangentSpace I x,
      mvfderiv I (Z.coordChange i j) x X + (B j x X).comp (Z.coordChange i j x) =
        (Z.coordChange i j x).comp (B i x X))
    (i : ι) {x : M} (hx : x ∈ Z.baseSet i) (X : TangentSpace I x) (v : F) :
    (coreChartCovariantDerivative Z B).connectionForm (Z.localTriv i) x X v = B i x X v := by
  let e := Z.localTriv i
  let σ : ∀ y, Z.Fiber y := fun y => e.symmL ℝ y v
  have hcoord : coreChartCoordinates Z i σ =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [(Z.isOpen_baseSet i).mem_nhds hx] with y hy
    change (e ⟨y, e.symmL ℝ y v⟩).2 = v
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
    exact e.continuousLinearMapAt_symmL hy v
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, σ y⟩ : TotalSpace F Z.Fiber)) x := by
    rw [e.mdifferentiableAt_section_iff I σ hx]
    exact mdifferentiableAt_const.congr_of_eventuallyEq hcoord
  rw [CovariantDerivative.connectionForm_apply _ _ hx]
  rw [(Z.localTriv i).continuousLinearMapAt_apply_of_mem ℝ hx]
  change Z.coordChange (Z.indexAt x) i x (coreChartCovariantDerivative Z B σ x X) = _
  rw [coreChartCovariantDerivative_localFormula Z B hB hσ i hx X]
  have hd : mvfderiv I (coreChartCoordinates Z i σ) x = 0 := by
    simp only [mvfderiv, hcoord.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  rw [hd, zero_apply, hcoord.self_of_nhds, zero_add]

end Core
section Scalar
open DifferentialGeometry.Geometry.Connection
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def scalarOperatorForm (a : V → V →L[ℝ] ℂ) (x : V) :
    V →L[ℝ] (ℂ →L[ℝ] ℂ) := (ContinuousLinearMap.lsmul ℝ ℂ).comp (a x)

theorem scalarOperatorForm_fderiv {a : V → V →L[ℝ] ℂ} {x : V}
    (ha : DifferentiableAt ℝ a x) (X : V) :
    fderiv ℝ (scalarOperatorForm a) x X =
      (ContinuousLinearMap.lsmul ℝ ℂ).comp (fderiv ℝ a x X) := by
  have hd := ((hasFDerivAt_const (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) x).clm_comp
    ha.hasFDerivAt).fderiv
  change fderiv ℝ (fun y =>
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).comp (a y)) x X = _
  rw [hd]
  simp

theorem connectionFormCurvature_scalar {a : V → V →L[ℝ] ℂ} {x : V}
    (ha : DifferentiableAt ℝ a x) (X Y : V) (z : ℂ) :
    connectionFormCurvature (scalarOperatorForm a) x X Y z =
      (fderiv ℝ a x X Y - fderiv ℝ a x Y X) * z := by
  rw [connectionFormCurvature, scalarOperatorForm_fderiv ha X,
    scalarOperatorForm_fderiv ha Y]
  simp only [scalarOperatorForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  ring

theorem fderiv_imaginary_oneForm {a : V → V →L[ℝ] ℂ} {x : V}
    (ha : DifferentiableAt ℝ a x)
    (him : ∀ᶠ y in 𝓝 x, ∀ Y : V, star (a y Y) = -a y Y) (X Y : V) :
    star (fderiv ℝ a x X Y) = -fderiv ℝ a x X Y := by
  have heq : (fun y => star (a y Y)) =ᶠ[𝓝 x] fun y => -(a y Y) := by
    filter_upwards [him] with y hy
    exact hy Y
  have hd := congrArg (fun L : V →L[ℝ] ℂ => L X) heq.fderiv_eq
  have hEval := (ha.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).fderiv
  rw [fderiv_star, fderiv_fun_neg, hEval] at hd
  simpa using hd

end Scalar

section Determinant
open Spin4.DeterminantConnection4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

private instance determinantTopologicalAdd :
    ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance determinantSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

private instance determinantMemAtlas (i : ι) :
    MemTrivializationAtlas (C.determinantRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩

private instance determinantComplexMemAtlas (i : ι) :
    MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i, rfl⟩⟩

theorem determinantConnection_connectionForm (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (X : TangentSpace I x) (z : ℂ) :
    (determinantConnection C).connectionForm (C.determinantCore.localTriv i) x X z =
      determinantForm C i x X * z :=
  coreChartCovariantDerivative_connectionForm C.determinantRealCore
    (partitionOperatorForm C (chosenPartition C))
    (partitionOperatorForm_overlap C (chosenPartition C) (chosenPartition_subordinate C))
    i hx X z

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Evaluate the genuine pulled-back determinant connection on the constant
complex unit. This is its scalar coefficient, not an assumed curvature field. -/
def determinantChartForm (i : ι) (f : V → M) (x : V) : V →L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℂ 1).comp
    (chartConnectionForm (determinantConnection C) (C.determinantCore.localTriv i) f x)

omit [FiniteDimensional ℝ V] in
theorem determinantChartForm_apply (i : ι) (f : V → M) {x : V}
    (hx : f x ∈ C.baseSet i) (X : V) :
    determinantChartForm C i f x X = determinantForm C i (f x)
      (mfderiv 𝓘(ℝ, V) I f x
        ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, V)) x).symm X)) := by
  change chartConnectionForm (determinantConnection C)
    (C.determinantCore.localTriv i) f x X 1 = _
  simp only [chartConnectionForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, determinantConnection_connectionForm C i hx, mul_one]

omit [FiniteDimensional ℝ V] in
theorem determinantChartForm_operator (i : ι) (f : V → M) {x : V}
    (hx : f x ∈ C.baseSet i) :
    chartConnectionForm (determinantConnection C) (C.determinantCore.localTriv i) f x =
      scalarOperatorForm (determinantChartForm C i f) x := by
  ext X z
  change (determinantConnection C).connectionForm (C.determinantCore.localTriv i)
    (f x) _ z = determinantChartForm C i f x X * z
  rw [determinantConnection_connectionForm C i hx, determinantChartForm_apply C i f hx]
  rfl

theorem contDiffAt_determinantChartForm (i : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ C.baseSet i) :
    ContDiffAt ℝ ∞ (determinantChartForm C i f) x :=
  contDiffAt_const.clm_comp
    (contDiffAt_chartConnectionForm (determinantConnection C)
      (determinantConnection_contMDiff C) (C.determinantCore.localTriv i) hf hx)

theorem determinantChartForm_curvature (i : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ C.baseSet i)
    (X Y : V) (z : ℂ) :
    DifferentialGeometry.Geometry.Connection.connectionFormCurvature
      (chartConnectionForm (determinantConnection C) (C.determinantCore.localTriv i) f)
      x X Y z =
      (fderiv ℝ (determinantChartForm C i f) x X Y -
        fderiv ℝ (determinantChartForm C i f) x Y X) * z := by
  have heq : chartConnectionForm (determinantConnection C)
      (C.determinantCore.localTriv i) f =ᶠ[𝓝 x]
      scalarOperatorForm (determinantChartForm C i f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((C.isOpen_baseSet i).mem_nhds hx)] with y hy
    exact determinantChartForm_operator C i f hy
  rw [DifferentialGeometry.Geometry.Connection.connectionFormCurvature,
    heq.fderiv_eq, heq.self_of_nhds]
  exact connectionFormCurvature_scalar
    ((contDiffAt_determinantChartForm C i hf hx).differentiableAt (by simp)) X Y z

/-- The exterior derivative of the actual pulled-back determinant coefficient. -/
def determinantChartCurvature (i : ι) (f : V → M) (x : V) (X Y : V) : ℂ :=
  fderiv ℝ (determinantChartForm C i f) x X Y -
    fderiv ℝ (determinantChartForm C i f) x Y X

theorem determinantChartCurvature_overlap (i j : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hi : f x ∈ C.baseSet i) (hj : f x ∈ C.baseSet j) (X Y : V) :
    determinantChartCurvature C j f x X Y = determinantChartCurvature C i f x X Y := by
  let e := C.determinantCore.localTriv i
  let e' := C.determinantCore.localTriv j
  let G := e'.coordChangeL ℝ e (f x)
  have h := chartConnectionCurvature_coordChange (determinantConnection C)
    (determinantConnection_contMDiff C) e e' hf hi hj X Y 1
  rw [determinantChartForm_curvature C j hf hj,
    determinantChartForm_curvature C i hf hi] at h
  change determinantChartCurvature C j f x X Y * 1 =
    G.symm (determinantChartCurvature C i f x X Y * G 1) at h
  have hG (z : ℂ) : G z = (spinCDeterminant (C.transition j i (f x)) : ℂ) * z := by
    change (C.determinantRealCore.localTriv j).coordChangeL ℝ
      (C.determinantRealCore.localTriv i) (f x) z = _
    rw [C.determinantRealCore.localTriv_coordChange_eq j i ⟨hj, hi⟩]
    rfl
  have hh := congrArg G h
  rw [G.apply_symm_apply, hG, hG] at hh
  rw [mul_one, mul_one] at hh
  apply mul_left_cancel₀ (Circle.coe_ne_zero (spinCDeterminant (C.transition j i (f x))))
  simpa only [mul_comm] using hh

theorem determinantChartCurvature_imaginary (i : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ C.baseSet i) (X Y : V) :
    star (determinantChartCurvature C i f x X Y) =
      -determinantChartCurvature C i f x X Y := by
  have him : ∀ᶠ y in 𝓝 x, ∀ Z : V,
      star (determinantChartForm C i f y Z) = -determinantChartForm C i f y Z := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((C.isOpen_baseSet i).mem_nhds hx)] with y hy
    intro Z
    rw [determinantChartForm_apply C i f hy]
    exact determinantForm_imaginary C i hy _
  have ha := (contDiffAt_determinantChartForm C i hf hx).differentiableAt (by simp)
  simp only [determinantChartCurvature, star_sub,
    fderiv_imaginary_oneForm ha him X Y, fderiv_imaginary_oneForm ha him Y X]
  abel

/-- The actual determinant curvature, as an alternating two-form along the
given parametrization, obtained from the genuine operator-valued curvature. -/
def determinantChartCurvatureTwoForm (i : ι) (f : V → M) (x : V) :
    V [⋀^Fin 2]→L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℂ 1).compContinuousAlternatingMap
    (connectionFormCurvatureTwoForm
      (chartConnectionForm (determinantConnection C) (C.determinantCore.localTriv i) f) x)

theorem determinantChartCurvatureTwoForm_apply (i : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ C.baseSet i) (v : Fin 2 → V) :
    determinantChartCurvatureTwoForm C i f x v =
      determinantChartCurvature C i f x (v 0) (v 1) := by
  change DifferentialGeometry.Geometry.Connection.connectionFormCurvature
    (chartConnectionForm (determinantConnection C) (C.determinantCore.localTriv i) f)
      x (v 0) (v 1) 1 = _
  rw [determinantChartForm_curvature C i hf hx, mul_one]
  rfl

theorem determinantChartCurvatureTwoForm_overlap (i j : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hi : f x ∈ C.baseSet i) (hj : f x ∈ C.baseSet j) :
    determinantChartCurvatureTwoForm C j f x = determinantChartCurvatureTwoForm C i f x := by
  ext v
  rw [determinantChartCurvatureTwoForm_apply C j hf hj,
    determinantChartCurvatureTwoForm_apply C i hf hi]
  exact determinantChartCurvature_overlap C i j hf hi hj (v 0) (v 1)

end Determinant
end IndexTheory.Index.Spin4.DeterminantCurvature4
