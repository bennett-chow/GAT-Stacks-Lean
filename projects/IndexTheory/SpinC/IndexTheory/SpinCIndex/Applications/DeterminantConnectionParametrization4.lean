import IndexTheory.Index.SpinCBundleVariationWeitzenbock4
import IndexTheory.Index.SpinCDeterminantCurvatureDescent4

/-! Curvature of the supplied original determinant connection along parametrizations. Connection smoothness is an explicit genuine covariant-derivative input; the later geometric specialization constructs it from RA. No curvature value is defined by a characteristic number. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantConnectionParametrization4
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantCurvature4 DeterminantCurvatureDescent4 VariationWeitzenbock4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩
private instance : ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance : ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The actual supplied connection coefficient pulled back along a parametrization. -/
def chartCoefficient (i : ι) (f : V → M) (x : V) : V →L[ℝ] ℂ :=
  (A.determinantForm i (f x)).comp (mfderiv 𝓘(ℝ, V) I f x)

omit [IsManifold I ∞ M] in
theorem chartConnectionForm_eq_scalar (i : ι) (f : V → M) {x : V}
    (hx : f x ∈ C.baseSet i) :
    chartConnectionForm A.determinantCovariantDerivative (C.determinantCore.localTriv i) f x =
      scalarOperatorForm (chartCoefficient A i f) x := by
  ext X z
  change A.determinantCovariantDerivative.connectionForm (C.determinantCore.localTriv i)
    (f x) _ z = chartCoefficient A i f x X * z
  rw [determinantCovariantDerivative_connectionForm A i hx]
  rfl

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [T2Space M]
variable [hcov : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞]

/-- Regularity follows from the supplied connection's actual smooth covariant derivative. -/
theorem chartCoefficient_contDiffAt (i : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ C.baseSet i) :
    ContDiffAt ℝ ∞ (chartCoefficient A i f) x := by
  have h : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp
      (chartConnectionForm A.determinantCovariantDerivative (C.determinantCore.localTriv i) f y)) x :=
    contDiffAt_const.clm_comp
      (contDiffAt_chartConnectionForm A.determinantCovariantDerivative hcov
        (C.determinantCore.localTriv i) hf hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet i).mem_nhds hx)] with y hy
  ext X
  rw [chartConnectionForm_eq_scalar A i f hy]
  simp [scalarOperatorForm]

/-- The supplied line curvature is the antisymmetric derivative of its actual coefficient. -/
theorem chartConnectionForm_curvature (i : ι) {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (hx : f x ∈ C.baseSet i) (X Y : V) (z : ℂ) :
    connectionFormCurvature
      (chartConnectionForm A.determinantCovariantDerivative (C.determinantCore.localTriv i) f)
      x X Y z =
      (fderiv ℝ (chartCoefficient A i f) x X Y -
        fderiv ℝ (chartCoefficient A i f) x Y X) * z := by
  have heq : chartConnectionForm A.determinantCovariantDerivative (C.determinantCore.localTriv i) f
      =ᶠ[𝓝 x] scalarOperatorForm (chartCoefficient A i f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((C.isOpen_baseSet i).mem_nhds hx)] with y hy
    exact chartConnectionForm_eq_scalar A i f hy
  rw [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]
  exact connectionFormCurvature_scalar
    ((chartCoefficient_contDiffAt A i hf hx).differentiableAt (by simp)) X Y z

variable [I.Boundaryless]
/-- In the original selected line chart the scalar coefficient is the supplied
connection's intrinsic curvature on the original fiber, with no gauge conjugation. -/
theorem chartCoefficient_exterior_eq_riemannOp
    {f : V → M} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) I ∞ f x) (X Y : V) :
    fderiv ℝ (chartCoefficient A (C.indexAt (f x)) f) x X Y -
      fderiv ℝ (chartCoefficient A (C.indexAt (f x)) f) x Y X =
    (show ℂ from riemannOp A.determinantCovariantDerivative (f x)
      (mfderiv 𝓘(ℝ, V) I f x X) (mfderiv 𝓘(ℝ, V) I f x Y)
      (show C.determinantCore.Fiber (f x) from (1 : ℂ))) := by
  have h := chartConnectionCurvature_eq_riemannOp A.determinantCovariantDerivative
    (C.determinantCore.localTriv (C.indexAt (f x))) hf (C.mem_baseSet_at (f x)) X Y 1
  rw [chartConnectionForm_curvature A (C.indexAt (f x)) hf (C.mem_baseSet_at (f x)), mul_one] at h
  simpa only [determinant_selected_triv_apply, determinant_selected_triv_symm,
    tangentSpaceModelContinuousLinearEquiv_symm_apply] using h

end IndexTheory.SpinCIndex.DeterminantConnectionParametrization4
