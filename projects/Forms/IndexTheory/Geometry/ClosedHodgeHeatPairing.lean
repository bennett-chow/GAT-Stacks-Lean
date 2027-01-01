import IndexTheory.Geometry.ClosedHodgeHeatColumns
import IndexTheory.Analysis.OneFormHeatTrace

/-! # Physical paired symmetry of the closed Hodge heat columns -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.A4Geom
open Analysis Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (t : ℝ) (ht : 0 < t) (x y : M)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

omit [T2Space M] [CompactSpace M] in
private theorem two_inner (x : M)
    (v w : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace (𝓡 4) x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

private theorem one_pair (A B : DifferentialForm (𝓡 4) M 1) :
    metricExteriorInnerAt g x (A x) (oneFormHeatKernelColumn g o t ht y (B y) x) =
      metricExteriorInnerAt g y (B y) (oneFormHeatKernelColumn g o t ht x (A x) y) := by
  rw [metricExteriorInnerAt_symm, ← oneFormMetricData_inner_eq_metricExteriorInnerAt,
    oneFormHeatKernelColumn_apply, oneFormHeatKernel_inner]
  rw [metricExteriorInnerAt_symm g y, ← oneFormMetricData_inner_eq_metricExteriorInnerAt,
    oneFormHeatKernelColumn_apply, oneFormHeatKernel_inner, real_inner_comm]

private theorem two_pair (A B : DifferentialForm (𝓡 4) M 2) :
    metricExteriorInnerAt g x (A x) (twoFormHeatKernelColumn g o t ht y (B y) x) =
      metricExteriorInnerAt g y (B y) (twoFormHeatKernelColumn g o t ht x (A x) y) := by
  have he : (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x y (B y)) (A x) =
      (twoFormMetricData g y).inner (twoFormHeatKernel g o t ht y x (A x)) (B y) := by
    rw [twoFormHeatKernel_inner, twoFormHeatKernel_inner, real_inner_comm]
  rw [two_inner, two_inner, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_symm g y] at he
  change metricExteriorInnerAt g x (A x) (twoFormHeatKernel g o t ht x y (B y)) =
    metricExteriorInnerAt g y (B y) (twoFormHeatKernel g o t ht y x (A x))
  linarith

include o in
private theorem zero_pair (A B : DifferentialForm (𝓡 4) M 0) :
    metricExteriorInnerAt g x (A x)
      (((B y ![]) • DifferentialForm.ofFunction (fun z => heatKernel g t z y)
        (heatKernel_left_contMDiff g ht y)) x) =
    metricExteriorInnerAt g y (B y)
      (((A x ![]) • DifferentialForm.ofFunction (fun z => heatKernel g t z x)
        (heatKernel_left_contMDiff g ht x)) y) := by
  rw [metricExteriorInnerAt_zeroForm g o (by norm_num),
    metricExteriorInnerAt_zeroForm g o (by norm_num)]
  change A x ![] * (B y ![] * heatKernel g t x y) =
    B y ![] * (A x ![] * heatKernel g t y x)
  rw [heatKernel_symm g t y x]
  ring

private theorem three_pair (A B : DifferentialForm (𝓡 4) M 3) :
    metricExteriorInnerAt g x (A x)
      (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y
        ((metricHodgeStarOneForm g o).symm B y)) x) =
    metricExteriorInnerAt g y (B y)
      (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht x
        ((metricHodgeStarOneForm g o).symm A x)) y) := by
  have hA := metricExteriorInnerAt_hodgeStarOneForm g o
    ((metricHodgeStarOneForm g o).symm A)
    (oneFormHeatKernelColumn g o t ht y ((metricHodgeStarOneForm g o).symm B y)) x
  have hB := metricExteriorInnerAt_hodgeStarOneForm g o
    ((metricHodgeStarOneForm g o).symm B)
    (oneFormHeatKernelColumn g o t ht x ((metricHodgeStarOneForm g o).symm A x)) y
  rw [LinearEquiv.apply_symm_apply] at hA hB
  rw [hA, hB]
  exact one_pair g o t ht x y _ _

private theorem four_pair (A B : DifferentialForm (𝓡 4) M 4) :
    metricExteriorInnerAt g x (A x) (metricHodgeStarZeroForm4 g o
      ((metricHodgeStarFourForm g o B y ![]) • DifferentialForm.ofFunction
        (fun z => heatKernel g t z y) (heatKernel_left_contMDiff g ht y)) x) =
    metricExteriorInnerAt g y (B y) (metricHodgeStarZeroForm4 g o
      ((metricHodgeStarFourForm g o A x ![]) • DifferentialForm.ofFunction
        (fun z => heatKernel g t z x) (heatKernel_left_contMDiff g ht x)) y) := by
  have hA := metricExteriorInnerAt_hodgeStarZeroForm4 g o (metricHodgeStarFourForm g o A)
    ((metricHodgeStarFourForm g o B y ![]) • DifferentialForm.ofFunction
      (fun z => heatKernel g t z y) (heatKernel_left_contMDiff g ht y)) x
  have hB := metricExteriorInnerAt_hodgeStarZeroForm4 g o (metricHodgeStarFourForm g o B)
    ((metricHodgeStarFourForm g o A x ![]) • DifferentialForm.ofFunction
      (fun z => heatKernel g t z x) (heatKernel_left_contMDiff g ht x)) y
  rw [metricHodgeStarZeroForm4_fourForm] at hA hB
  rw [hA, hB]
  exact zero_pair g o t ht x y _ _

/-- The actual full heat columns are adjoints for the physical exterior pairing
at their two base points. -/
theorem tupleInnerAt_closedHodgeHeatColumn_symm (A B : FormsM) :
    tupleInnerAt g x A (closedHodgeHeatColumn g o t ht y B) =
      tupleInnerAt g y B (closedHodgeHeatColumn g o t ht x A) := by
  rw [closedHodgeHeatColumn_apply, closedHodgeHeatColumn_apply]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (zero_pair g o t ht x y A.1 B.1)
      (one_pair g o t ht x y A.2.1 B.2.1))
    (two_pair g o t ht x y A.2.2.1 B.2.2.1))
    (three_pair g o t ht x y A.2.2.2.1 B.2.2.2.1))
    (four_pair g o t ht x y A.2.2.2.2 B.2.2.2.2)

end IndexTheory.A4Geom
