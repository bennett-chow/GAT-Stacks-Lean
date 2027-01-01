import SpinCIndex.evidence.ProCocycleColumnConsumer
import IndexTheory.Index.SpinCDeterminantConnection4

/-! The original determinant-line coframe and its exact connection column.
This extends the existing local column interface to the same determinant
line; it does not introduce a new connection or a square root of the line. -/

noncomputable section
open Bundle DifferentialGeometry Filter
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProDeterminantCoframeConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

local instance : ∀ x, InnerProductSpace ℝ (C.determinantCore.Fiber x) :=
  fun x => InnerProductSpace.rclikeToReal ℂ (C.determinantCore.Fiber x)

/-- The actual determinant cocycle chart, as a complex unitary fiber map. -/
def determinantChartCoframe (i : ι) (x : M) : C.determinantCore.Fiber x ≃ₗᵢ[ℂ] ℂ where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℂ ℂ
    (spinCDeterminant (C.transition (C.indexAt x) i x) : ℂ) (Circle.coe_ne_zero _)
  norm_map' z := by
    change ‖(spinCDeterminant (C.transition (C.indexAt x) i x) : ℂ) * (show ℂ from z)‖ = ‖(show ℂ from z)‖
    rw [norm_mul, Circle.norm_coe, one_mul]

theorem determinantChartCoframe_apply (i : ι) (x : M) (v : C.determinantCore.Fiber x) :
    determinantChartCoframe C i x v = (C.determinantCore.localTriv i ⟨x, v⟩).2 := rfl

/-- Constant-coordinate sections are smooth on the actual determinant chart. -/
theorem determinantChartCoframe_inverse_smooth (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (w : ℂ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, (determinantChartCoframe C i y).symm w⟩ :
        TotalSpace ℂ C.determinantCore.Fiber)) x := by
  let e := C.determinantRealCore.localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
  apply (e.contMDiffAt_section_iff (IB := I) hx).mpr
  change ContMDiffAt I 𝓘(ℝ, ℂ) ∞
    (fun y => determinantChartCoframe C i y ((determinantChartCoframe C i y).symm w)) x
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun _ : M => w) x)

variable [IsManifold I ∞ M] [T2Space M]

/-- The real part of the original determinant Hermitian metric is smooth. -/
theorem originalDeterminantRealMetric :
    IsContMDiffRiemannianBundle I ∞ ℂ C.determinantCore.Fiber :=
  isContMDiffRiemannianBundle_of_unitary_atlas
    (fun x₀ x _ v w => DeterminantConnection4.determinantLocalTriv_inner C (C.indexAt x₀) x v w)

variable [I.Boundaryless]
open ProColumnConnectionConsumer

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- The column form of the same descended determinant connection is its
actual scalar connection coefficient acting on the complex line. -/
theorem originalDeterminantColumn_eq_cocycleForm (A : SpinCConnectionForms4 C)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    columnConnectionForm A.determinantCovariantDerivative
      (realUnitaryCoframe (determinantChartCoframe C i)) x = A.determinantOperatorForm i x := by
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro w
  rw [columnConnectionForm_apply A.determinantCovariantDerivative _
    (fun v => (determinantChartCoframe_inverse_smooth C i hx v).of_le (by simp))]
  change (C.determinantCore.localTriv i
    ⟨x, A.determinantCovariantDerivative (fun y => (determinantChartCoframe C i y).symm w) x X⟩).2 = _
  rw [A.determinantCovariantDerivative_localFormula
    ((determinantChartCoframe_inverse_smooth C i hx w).mdifferentiableAt (by simp)) i hx X]
  have hc : coreChartCoordinates C.determinantRealCore i
      (fun y => (determinantChartCoframe C i y).symm w) = fun _ : M => w := by
    funext y
    exact (determinantChartCoframe C i y).apply_symm_apply w
  rw [hc, mvfderiv_const]
  exact zero_add _

#check @determinantChartCoframe
#print axioms determinantChartCoframe
#check @determinantChartCoframe_apply
#print axioms determinantChartCoframe_apply
#check @determinantChartCoframe_inverse_smooth
#print axioms determinantChartCoframe_inverse_smooth
#check @originalDeterminantRealMetric
#print axioms originalDeterminantRealMetric
#check @originalDeterminantColumn_eq_cocycleForm
#print axioms originalDeterminantColumn_eq_cocycleForm

end IndexTheory.SpinCIndex.ProDeterminantCoframeConsumer
