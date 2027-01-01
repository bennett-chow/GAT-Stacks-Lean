import IndexTheory.Index.SpinCDeterminantCurvature4
import IndexTheory.Index.LocalMetricFrame
import IndexTheory.Index.SpinCBundleWeitzenbock4
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs

/-!
# Intrinsic smooth curvature of the constructed determinant connection

The form is defined from the actual curvature operator on the original line.
Its scalar action, imaginary values, reparametrization law, smooth tangent
bundle packaging and moving-frame coefficients are proved. Identification
with integral c1, closedness and intrinsic spinor curvature action are separate.
-/

noncomputable section
open Bundle Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
open DeterminantConnection4 DeterminantCurvature4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i, rfl⟩⟩
private instance : (determinantConnection C).ContMDiffCovariantDerivative ∞ :=
  determinantConnection_contMDiff C

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
theorem determinantChartCurvatureTwoForm_comp (i : ι)
    {b : V → M} {f : W → V} {x : W}
    (hb : ContMDiffAt 𝓘(ℝ, V) I ∞ b (f x)) (hf : ContDiffAt ℝ 2 f x)
    (hx : b (f x) ∈ C.baseSet i) (v : Fin 2 → W) :
    determinantChartCurvatureTwoForm C i (b ∘ f) x v =
      determinantChartCurvatureTwoForm C i b (f x) (fun j => fderiv ℝ f x (v j)) := by
  exact chartConnectionCurvature_comp (determinantConnection C)
    (determinantConnection_contMDiff C) (C.determinantCore.localTriv i)
    hb hf hx (v 0) (v 1) 1

variable [I.Boundaryless]

omit [FiniteDimensional ℝ V] in
theorem determinantChartCurvatureTwoForm_eq_riemannOp (i : ι)
    {f : V → M} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ C.baseSet i) (v : Fin 2 → V) :
    determinantChartCurvatureTwoForm C i f x v =
      (C.determinantCore.localTriv i).continuousLinearMapAt ℝ (f x)
        (riemannOp (determinantConnection C) (f x)
          (mfderiv 𝓘(ℝ, V) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm (v 0)))
          (mfderiv 𝓘(ℝ, V) I f x
            ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm (v 1)))
          ((C.determinantCore.localTriv i).symmL ℝ (f x) 1)) :=
  chartConnectionCurvature_eq_riemannOp (determinantConnection C)
    (C.determinantCore.localTriv i) hf hx (v 0) (v 1) 1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] in
theorem determinant_selected_triv_apply (x : M) (z : C.determinantCore.Fiber x) :
    (C.determinantCore.localTriv (C.indexAt x)).continuousLinearMapAt ℝ x z = z := by
  change (C.determinantRealCore.localTriv (C.indexAt x)).continuousLinearMapAt ℝ x z = z
  rw [C.determinantRealCore.localTriv_continuousLinearMapAt (C.mem_baseSet_at x)]
  exact C.determinantRealCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) z

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] in
theorem determinant_selected_triv_symm (x : M) (z : ℂ) :
    (C.determinantCore.localTriv (C.indexAt x)).symmL ℝ x z = z := by
  change (C.determinantRealCore.localTriv (C.indexAt x)).symmL ℝ x z = z
  rw [C.determinantRealCore.localTriv_symmL (C.mem_baseSet_at x)]
  exact C.determinantRealCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) z

/-- Scalar coefficient of the actual intrinsic curvature on the original line. -/
def determinantCurvatureValue (x : M) (X Y : TangentSpace I x) : ℂ :=
  show ℂ from riemannOp (determinantConnection C) x X Y (show C.determinantCore.Fiber x from (1 : ℂ))

set_option backward.isDefEq.respectTransparency false in
theorem determinant_riemannOp_scalar (x : M) (X Y : TangentSpace I x)
    (z : C.determinantCore.Fiber x) :
    riemannOp (determinantConnection C) x X Y z = determinantCurvatureValue C x X Y • z := by
  let i := C.indexAt x
  let v := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have h (w : ℂ) := chartConnectionCurvature_inverseChart_eq_riemannOp
    (determinantConnection C) (C.determinantCore.localTriv i) x
    (C.mem_baseSet_at x) (v X) (v Y) w
  dsimp only [i, v] at h
  simp only [ContinuousLinearEquiv.symm_apply_apply, determinant_selected_triv_symm,
    determinant_selected_triv_apply] at h
  have hf : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x x) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hx : (extChartAt I x).symm (extChartAt I x x) ∈ C.baseSet i := by
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact C.mem_baseSet_at x
  have hh (w : ℂ) := (determinantChartForm_curvature C i hf hx (v X) (v Y) w).symm.trans (h w)
  have h1 := hh 1
  rw [mul_one] at h1
  change _ = determinantCurvatureValue C x X Y at h1
  rw [← h1]
  exact (hh (show ℂ from z)).symm

theorem determinantCurvatureValue_self (x : M) (X : TangentSpace I x) :
    determinantCurvatureValue C x X X = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  exact riemannOp_swap (determinantConnection C) x X X
    (show C.determinantCore.Fiber x from (1 : ℂ))

/-- An actual tangent alternating form, defined from the intrinsic connection curvature. -/
def determinantCurvatureTwoForm (x : M) : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ where
  toFun v := determinantCurvatureValue C x (v 0) (v 1)
  map_update_add' v i a b := by
    fin_cases i <;> simp [determinantCurvatureValue, map_add, add_apply] <;> rfl
  map_update_smul' v i r a := by
    fin_cases i <;> simp [determinantCurvatureValue, map_smul, smul_apply] <;> rfl
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change v 0 = v 1 at hv
      rw [hv]
      exact determinantCurvatureValue_self C x _
    · change v 1 = v 0 at hv
      rw [hv]
      exact determinantCurvatureValue_self C x _
    · exact False.elim (hij rfl)
  cont := by
    unfold determinantCurvatureValue
    fun_prop

omit [FiniteDimensional ℝ V] in
theorem determinantChartCurvatureTwoForm_eq_intrinsic (i : ι)
    {f : V → M} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x)
    (hx : f x ∈ C.baseSet i) (v : Fin 2 → V) :
    determinantChartCurvatureTwoForm C i f x v =
      determinantCurvatureTwoForm C (f x) (fun j => mfderiv 𝓘(ℝ, V) I f x
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, V)) x).symm (v j))) := by
  rw [determinantChartCurvatureTwoForm_eq_riemannOp C i hf hx,
    determinant_riemannOp_scalar]
  have hlin (a : ℂ) (z : C.determinantCore.Fiber (f x)) :
      (C.determinantCore.localTriv i).continuousLinearMapAt ℝ (f x) (a • z) =
        a * (C.determinantCore.localTriv i).continuousLinearMapAt ℝ (f x) z := by
    rw [(C.determinantCore.localTriv i).continuousLinearMapAt_apply_of_mem ℝ hx,
      (C.determinantCore.localTriv i).continuousLinearMapAt_apply_of_mem ℝ hx]
    change (spinCDeterminant (C.transition (C.indexAt (f x)) i (f x)) : ℂ) *
        (a * (show ℂ from z)) = a *
      ((spinCDeterminant (C.transition (C.indexAt (f x)) i (f x)) : ℂ) * (show ℂ from z))
    ring
  rw [hlin, (C.determinantCore.localTriv i).continuousLinearMapAt_symmL hx, mul_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At the center of an actual manifold chart, the scalar chart curvature
is precisely the original intrinsic curvature coefficient. -/
theorem determinantChartCurvatureTwoForm_inverseChart (x : M)
    (X Y : TangentSpace I x) :
    determinantChartCurvatureTwoForm C (C.indexAt x) (extChartAt I x).symm
      (extChartAt I x x)
      ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) X,
        (tangentSpaceModelContinuousLinearEquiv (I := I) x) Y] =
      determinantCurvatureValue C x X Y := by
  have h := chartConnectionCurvature_inverseChart_eq_riemannOp
    (determinantConnection C) (C.determinantCore.localTriv (C.indexAt x)) x
    (C.mem_baseSet_at x)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) X)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x) Y) 1
  simp only [ContinuousLinearEquiv.symm_apply_apply, determinant_selected_triv_symm,
    determinant_selected_triv_apply] at h
  exact h

/-- Unitarity of the constructed line connection makes its actual intrinsic
curvature imaginary, with no new curvature field among the hypotheses. -/
theorem determinantCurvatureValue_imaginary (x : M) (X Y : TangentSpace I x) :
    star (determinantCurvatureValue C x X Y) = -determinantCurvatureValue C x X Y := by
  have hf : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x x) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hx : (extChartAt I x).symm (extChartAt I x x) ∈ C.baseSet (C.indexAt x) := by
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact C.mem_baseSet_at x
  rw [← determinantChartCurvatureTwoForm_inverseChart C x X Y,
    determinantChartCurvatureTwoForm_apply C (C.indexAt x) hf hx]
  exact determinantChartCurvature_imaginary C (C.indexAt x) hf hx _ _

omit [I.Boundaryless] in
/-- The actual curvature pullback varies smoothly as an alternating form. -/
theorem contDiffAt_determinantChartCurvatureTwoForm (i : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ C.baseSet i) :
    ContDiffAt ℝ ∞ (determinantChartCurvatureTwoForm C i f) x := by
  apply contDiffAt_alternating_of_pointwise
  intro v
  have hA := contDiffAt_chartConnectionForm (determinantConnection C)
    (determinantConnection_contMDiff C) (C.determinantCore.localTriv i) hf hx
  exact contDiffAt_connectionFormCurvature_apply (n := ∞)
    (by simpa using hA) (v 0) (v 1) 1

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary tangent-bundle coordinates of the intrinsic form are the
actual curvature of the original line connection in that same base chart. -/
theorem determinantCurvatureTwoForm_inCoordinates (a y : M)
    (hy : y ∈ (chartAt H a).source) (i : ι) (hi : y ∈ C.baseSet i) :
    (determinantCurvatureTwoForm C y).compContinuousLinearMap
      ((trivializationAt E (TangentSpace I) a).symmL ℝ y) =
      determinantChartCurvatureTwoForm C i (extChartAt I a).symm (extChartAt I a y) := by
  have hye : y ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hy
  have hz : extChartAt I a y ∈ (extChartAt I a).target := (extChartAt I a).map_source' hye
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hiy : (extChartAt I a).symm (extChartAt I a y) ∈ C.baseSet i := by
    simpa only [(extChartAt I a).left_inv hye] using hi
  ext v
  rw [determinantChartCurvatureTwoForm_eq_intrinsic C i hf hiy]
  rw [TangentBundle.symmL_trivializationAt hy, I.range_eq_univ, mfderivWithin_univ]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change determinantCurvatureValue C y _ _ = determinantCurvatureValue C _ _ _
  unfold determinantCurvatureValue
  rw [(extChartAt I a).left_inv hye]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic imaginary curvature is a genuinely smooth complex-valued
tangent two-form on the original manifold. -/
theorem contMDiff_determinantCurvatureTwoForm :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℂ)) ∞
      (fun y => (⟨y, determinantCurvatureTwoForm C y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℂ)
          (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I)
            ℂ (Bundle.Trivial M ℂ)))) := by
  intro x
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hx : (extChartAt I x).symm (extChartAt I x x) ∈ C.baseSet (C.indexAt x) := by
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact C.mem_baseSet_at x
  have h := (contDiffAt_determinantChartCurvatureTwoForm C (C.indexAt x) hf hx).contMDiffAt.comp x
    (contMDiffAt_extChartAt (I := I) (x := x))
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
    (C.isOpen_baseSet (C.indexAt x)).mem_nhds (C.mem_baseSet_at x)] with y hy hi
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  have he := determinantCurvatureTwoForm_inCoordinates C x y hy (C.indexAt x) hi
  have hid : (ContinuousLinearMap.id ℝ ℂ).compContinuousAlternatingMap
      (determinantCurvatureTwoForm C y) = determinantCurvatureTwoForm C y := by
    ext v
    rfl
  simpa [ContinuousAlternatingMap.inCoordinates, hid] using he

/-- Bundled smooth curvature of the actual constructed determinant connection. -/
def determinantCurvatureSection :
    ContMDiffSection I (E [⋀^Fin 2]→L[ℝ] ℂ) ∞
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I)
        ℂ (Bundle.Trivial M ℂ)) :=
  ⟨determinantCurvatureTwoForm C, contMDiff_determinantCurvatureTwoForm C⟩

end IndexTheory.Index.Spin4.DeterminantCurvatureDescent4

namespace IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
open DifferentialGeometry TwoFormRepresentation4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The six coefficients in the proved bundle square are the intrinsic
line curvature on the actual orthonormal frame, independent of base chart. -/
theorem determinantCurvatureInFrame_eq_intrinsic
    (g : SmoothRiemannianMetric I M) (q : ∀ y : M, MetricTangentCoframe g y)
    (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) (p : Fin 6) :
    BundleWeitzenbock4.determinantCurvatureInFrame (C := C) g q i a z p =
      determinantCurvatureTwoForm C ((extChartAt I a).symm z)
        ![((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single (pairFirst p) 1),
          ((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single (pairSecond p) 1)] := by
  unfold BundleWeitzenbock4.determinantCurvatureInFrame
  rw [determinantChartCurvatureTwoForm_eq_intrinsic C i
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)) hz.2]
  congr 1
  funext k
  fin_cases k <;> exact mfderiv_inverseChart_metricChartFrame g q a hz.1 _

end IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
