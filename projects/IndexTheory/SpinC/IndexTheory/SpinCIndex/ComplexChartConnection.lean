import IndexTheory.SpinCIndex.ConnectionColumnCurvature
import IndexTheory.SpinCIndex.ComplexOperatorRegularity
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The complex target-chart column field is determined by the original
connection and inverse frame. Its construction and regularity are independent
of heat coefficients, potentials, radial gauge and a choice of scalar density. -/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)
private local instance : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
variable [IsContMDiffRiemannianBundle I 1 F V]
  (cov : CovariantDerivative I F V)
  (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
  (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
  (q : ∀ y, V y ≃ₗᵢ[ℂ] F)
  (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
    (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (Φ.target ×ˢ univ))
  (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℂ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I 1 F V] in
include hqi in
/-- Joint inverse-frame smoothness gives C2 constant-column germs on a neighborhood. -/
theorem eventually_contMDiffAt_chart_inverseFrame {x : M} (hx : x ∈ Φ.target) :
    ∀ᶠ y in 𝓝 x, ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm ξ⟩ : TotalSpace F V)) y := by
  filter_upwards [Φ.open_target.mem_nhds hx] with y hy ξ
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z, (q z).symm ξ⟩ : TotalSpace F V)) Φ.target :=
    hqi.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hz => ⟨hz, mem_univ _⟩)
  exact (hs.contMDiffAt (Φ.open_target.mem_nhds hy)).of_le (by simp)

/-- The SAME complex column connection on the actual chart target. Values
outside the target are only a zero totalization, without a smoothness claim. -/
def complexChartColumnConnectionForm (y : M) :
    TangentSpace I y →L[ℝ] (F →L[ℂ] F) := by
  classical
  exact if hy : y ∈ Φ.target then
    complexColumnConnectionForm cov hcomplex q
      (fun w => ((eventually_contMDiffAt_chart_inverseFrame Φ q hqi hy).self_of_nhds w).of_le (by norm_num))
    else 0

omit [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 F V] in
/-- Scalar restriction gives exactly the original column form on the target. -/
theorem complexChartColumnConnectionForm_restrictScalars {y : M} (hy : y ∈ Φ.target)
    (X : TangentSpace I y) :
    (complexChartColumnConnectionForm cov Φ q hqi hcomplex y X).restrictScalars ℝ =
      columnConnectionForm cov (realUnitaryCoframe q) y X := by
  rw [complexChartColumnConnectionForm, dite_eq_left hy]
  rfl

include hcov in
/-- Smooth frame germs derive C1 regularity of the actual complex column
along every C1 tangent field, locally on the same target. -/
theorem contMDiffAt_complexChartColumnConnectionForm_vectorField
    {x : M} (hx : x ∈ Φ.target) (X : ∀ y, TangentSpace I y)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% X) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℂ] F) 1
      (fun y => complexChartColumnConnectionForm cov Φ q hqi hcomplex y (X y)) x := by
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hcov
  have hr := contMDiffAt_columnConnectionForm_vectorField cov (realUnitaryCoframe q)
    (eventually_contMDiffAt_chart_inverseFrame Φ q hqi hx) X hX
  apply contMDiffAt_complex_clm_of_pointwise
  intro w
  apply (hr.clm_apply (contMDiffAt_const (c := w))).congr_of_eventuallyEq
  filter_upwards [Φ.open_target.mem_nhds hx] with y hy
  exact congrArg (fun T : F →L[ℝ] F => T w)
    (complexChartColumnConnectionForm_restrictScalars cov Φ q hqi hcomplex hy (X y))

end IndexTheory.SpinCIndex
