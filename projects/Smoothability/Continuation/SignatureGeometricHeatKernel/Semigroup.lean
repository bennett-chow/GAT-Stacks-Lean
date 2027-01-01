import Continuation.SignatureGeometricHeatKernel.Kernel
import Continuation.SignatureExteriorEnergy.Integrated

/-! Half-time adjoint columns as actual smooth two-forms; pairing with the original volume. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis

private theorem inner_eq_tsum_repr_mul {X J : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis J ℝ X) (f h : X) :
    inner ℝ f h = ∑' i, b.repr f i * b.repr h i := by
  refine (b.tsum_inner_mul_inner f h).symm.trans (tsum_congr fun i => ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm f (b i)]

private theorem heat_diagonal_symmetric {X J : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis J ℝ X) (S : X →L[ℝ] X)
    (w : J → ℝ) (hS : ∀ v i, b.repr (S v) i = w i * b.repr v i) (f h : X) :
    inner ℝ (S f) h = inner ℝ f (S h) := by
  apply (inner_eq_tsum_repr_mul b _ _).trans
  refine (tsum_congr fun i => ?_).trans (inner_eq_tsum_repr_mul b _ _).symm
  rw [hS, hS]
  ring

variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

theorem twoFormHeatSemigroup_symmetric {t : ℝ} (ht : 0 ≤ t)
    (f h : (tensorL2AlternatingProjection g 2).range) :
    inner ℝ (twoFormHeatSemigroup g o t f) h = inner ℝ f (twoFormHeatSemigroup g o t h) := by
  exact heat_diagonal_symmetric (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormHeatSemigroup g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (twoFormHeatSemigroup_repr_apply g o ht) f h

theorem smoothTwoFormHeatSemigroup_apply_add (t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup g o (t + s) (add_pos_of_pos_of_nonneg ht hs) f =
      smoothTwoFormHeatSemigroup g o t ht (twoFormHeatSemigroup g o s f) := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothFormToAlternatingL2_smoothTwoFormHeatSemigroup,
    smoothFormToAlternatingL2_smoothTwoFormHeatSemigroup]
  exact congrArg (fun L => L f) ((twoFormHeatSemigroup g o).apply_add t s ht.le hs)

theorem twoFormHeatEvaluationAdjoint_half (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    twoFormHeatEvaluationAdjoint g o t ht x w = twoFormHeatSemigroup g o (t / 2)
      (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w) := by
  apply ext_inner_right ℝ
  intro f
  rw [twoFormHeatSemigroup_symmetric g o (half_pos ht).le,
    twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluationAdjoint_inner,
    twoFormHeatEvaluation_apply, twoFormHeatEvaluation_apply]
  have h := smoothTwoFormHeatSemigroup_apply_add g o (t / 2) (t / 2)
    (half_pos ht) (half_pos ht).le f
  have he := congrArg (fun α : DifferentialForm I M 2 => (twoFormMetricData g x).inner w (α x)) h
  simpa only [add_halves] using he

/-- Applying heat to the adjoint evaluation vector at half time gives the genuine smooth
column, so the initial-mass limit against that fixed test evaluates the kernel. -/
theorem exists_smooth_heat_adjoint_column (t : ℝ) (ht : 0 < t) (x : M)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ β : DifferentialForm I M 2,
      smoothFormToAlternatingL2 g 2 β = twoFormHeatEvaluationAdjoint g o t ht x w ∧
      ∀ y, β y = twoFormHeatKernel g o t ht y x w := by
  let v := twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w
  refine ⟨smoothTwoFormHeatSemigroup g o (t / 2) (half_pos ht) v, ?_, fun y => ?_⟩
  · exact (smoothFormToAlternatingL2_smoothTwoFormHeatSemigroup g o _ _ _).trans
      (twoFormHeatEvaluationAdjoint_half g o t ht x w).symm
  · exact (twoFormHeatEvaluation_apply g o _ _ y v).symm

end IndexTheory.Analysis
