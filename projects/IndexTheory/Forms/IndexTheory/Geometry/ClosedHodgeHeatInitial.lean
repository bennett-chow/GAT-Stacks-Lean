import IndexTheory.Geometry.ClosedHodgeHeatColumns
import IndexTheory.Analysis.OneFormHeatWeakEquation
import IndexTheory.Analysis.TwoFormHeatWeakEquation
import DifferentialGeometry.Analysis.Heat.Kernel.Approximation

/-! # Initial values of the full closed Hodge heat kernel -/
noncomputable section
open Set Filter MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology
namespace IndexTheory.A4Geom
open Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

include o in
private theorem zero_initial (A B : DifferentialForm (𝓡 4) M 0) (y : M) :
    Tendsto (fun t => if ht : 0 < t then ∫ x, metricExteriorInnerAt g x (A x)
      (((B y ![]) • DifferentialForm.ofFunction (fun z => heatKernel g t z y)
        (heatKernel_left_contMDiff g ht y)) x) ∂μ else 0)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (B y) (A y))) := by
  have H := (tendsto_integral_heatKernel_mul_of_continuous g
    (DifferentialForm.contMDiff_toFunction A).continuous y).mul_const (B y ![])
  simp_rw [heatKernel_symm g _ y] at H
  have he : DifferentialForm.toFunction A y * B y ![] =
      metricExteriorInnerAt g y (B y) (A y) := by
    rw [metricExteriorInnerAt_zeroForm g o (by norm_num)]
    change A y 0 * B y ![] = B y ![] * A y ![]
    rw [show A y ![] = A y 0 from congrArg (A y) (Subsingleton.elim _ _), mul_comm]
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [metricExteriorInnerAt_zeroForm g o (by norm_num)]
  change heatKernel g t x y * A x 0 * B y ![] =
    A x ![] * (B y ![] * heatKernel g t x y)
  rw [show A x ![] = A x 0 from congrArg (A x) (Subsingleton.elim _ _)]
  ring

private theorem one_initial (A B : DifferentialForm (𝓡 4) M 1) (y : M) :
    Tendsto (fun t => if ht : 0 < t then ∫ x, metricExteriorInnerAt g x (A x)
      (oneFormHeatKernelColumn g o t ht y (B y) x) ∂μ else 0)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (B y) (A y))) :=
  tendsto_integral_metricExteriorInnerAt_oneFormHeatKernel g o A y (B y)

private theorem two_initial (A B : DifferentialForm (𝓡 4) M 2) (y : M) :
    Tendsto (fun t => if ht : 0 < t then ∫ x, metricExteriorInnerAt g x (A x)
      (twoFormHeatKernelColumn g o t ht y (B y) x) ∂μ else 0)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (B y) (A y))) :=
  tendsto_integral_metricExteriorInnerAt_twoFormHeatKernel g o A y (B y)

private theorem three_initial (A B : DifferentialForm (𝓡 4) M 3) (y : M) :
    Tendsto (fun t => if ht : 0 < t then ∫ x, metricExteriorInnerAt g x (A x)
      (metricHodgeStarOneForm g o (oneFormHeatKernelColumn g o t ht y
        ((metricHodgeStarOneForm g o).symm B y)) x) ∂μ else 0)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (B y) (A y))) := by
  have H := one_initial g o ((metricHodgeStarOneForm g o).symm A)
    ((metricHodgeStarOneForm g o).symm B) y
  have he := metricExteriorInnerAt_hodgeStarOneForm g o
    ((metricHodgeStarOneForm g o).symm B) ((metricHodgeStarOneForm g o).symm A) y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at he
  rw [← he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht, dite_eq_left ht]
  apply integral_congr_ae
  filter_upwards [] with x
  have hx := metricExteriorInnerAt_hodgeStarOneForm g o
    ((metricHodgeStarOneForm g o).symm A)
    (oneFormHeatKernelColumn g o t ht y ((metricHodgeStarOneForm g o).symm B y)) x
  rw [LinearEquiv.apply_symm_apply] at hx
  exact hx.symm

private theorem four_initial (A B : DifferentialForm (𝓡 4) M 4) (y : M) :
    Tendsto (fun t => if ht : 0 < t then ∫ x, metricExteriorInnerAt g x (A x)
      (metricHodgeStarZeroForm4 g o ((metricHodgeStarFourForm g o B y ![]) •
        DifferentialForm.ofFunction (fun z => heatKernel g t z y)
          (heatKernel_left_contMDiff g ht y)) x) ∂μ else 0)
      (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g y (B y) (A y))) := by
  have H := zero_initial g o (metricHodgeStarFourForm g o A)
    (metricHodgeStarFourForm g o B) y
  have he := metricExteriorInnerAt_hodgeStarZeroForm4 g o
    (metricHodgeStarFourForm g o B) (metricHodgeStarFourForm g o A) y
  rw [metricHodgeStarZeroForm4_fourForm, metricHodgeStarZeroForm4_fourForm] at he
  rw [← he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht, dite_eq_left ht]
  apply integral_congr_ae
  filter_upwards [] with x
  have hx := metricExteriorInnerAt_hodgeStarZeroForm4 g o
    (metricHodgeStarFourForm g o A) ((metricHodgeStarFourForm g o B y ![]) •
      DifferentialForm.ofFunction (fun z => heatKernel g t z y)
        (heatKernel_left_contMDiff g ht y)) x
  rw [metricHodgeStarZeroForm4_fourForm] at hx
  exact hx.symm

private theorem integral_tuple (A B : FormsM) :
    (∫ x, tupleInnerAt g x A B ∂μ) =
      (∫ x, metricExteriorInnerAt g x (A.1 x) (B.1 x) ∂μ) +
      (∫ x, metricExteriorInnerAt g x (A.2.1 x) (B.2.1 x) ∂μ) +
      (∫ x, metricExteriorInnerAt g x (A.2.2.1 x) (B.2.2.1 x) ∂μ) +
      (∫ x, metricExteriorInnerAt g x (A.2.2.2.1 x) (B.2.2.2.1 x) ∂μ) +
      (∫ x, metricExteriorInnerAt g x (A.2.2.2.2 x) (B.2.2.2.2 x) ∂μ) := by
  have h0 := integrable_metricExteriorInnerAt g A.1 B.1
  have h1 := integrable_metricExteriorInnerAt g A.2.1 B.2.1
  have h2 := integrable_metricExteriorInnerAt g A.2.2.1 B.2.2.1
  have h3 := integrable_metricExteriorInnerAt g A.2.2.2.1 B.2.2.2.1
  have h4 := integrable_metricExteriorInnerAt g A.2.2.2.2 B.2.2.2.2
  unfold tupleInnerAt
  erw [integral_add (((h0.add h1).add h2).add h3) h4,
    integral_add ((h0.add h1).add h2) h3, integral_add (h0.add h1) h2,
    integral_add h0 h1]

/-- The actual full closed Hodge heat column converges weakly to evaluation in
all five degrees, with the original source value and exterior pairing. -/
theorem tendsto_integral_tupleInnerAt_closedHodgeHeatColumn (A B : FormsM) (y : M) :
    Tendsto (fun t => if ht : 0 < t then
      ∫ x, tupleInnerAt g x A (closedHodgeHeatColumn g o t ht y B) ∂μ else 0)
      (𝓝[>] 0) (𝓝 (tupleInnerAt g y B A)) := by
  have H := ((((zero_initial g o A.1 B.1 y).add
    (one_initial g o A.2.1 B.2.1 y)).add
    (two_initial g o A.2.2.1 B.2.2.1 y)).add
    (three_initial g o A.2.2.2.1 B.2.2.2.1 y)).add
    (four_initial g o A.2.2.2.2 B.2.2.2.2 y)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [dite_eq_left ht]
  rw [integral_tuple, closedHodgeHeatColumn_apply]

end IndexTheory.A4Geom
