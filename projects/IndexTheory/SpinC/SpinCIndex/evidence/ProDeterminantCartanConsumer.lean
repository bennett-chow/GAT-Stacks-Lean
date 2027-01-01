import SpinCIndex.evidence.ProDeterminantCoframeConsumer
import SpinCIndex.evidence.ProCocycleMatrixCurvatureConsumer

/-! Cartan's formula for the actual determinant connection in its original
cocycle frame. The Lie bracket of moving fields is retained. -/

noncomputable section
open Bundle DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProDeterminantCartanConsumer
open ProDeterminantCoframeConsumer ProLocalCurvatureConsumer ProColumnConnectionConsumer
open ProCocycleMatrixCurvatureConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def scalarOperator : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ

private theorem mvfderiv_scalarOperator {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => scalarOperator (f y)) x X =
      scalarOperator (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := scalarOperator)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h

variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

local instance : ∀ x, InnerProductSpace ℝ (C.determinantCore.Fiber x) :=
  fun x => InnerProductSpace.rclikeToReal ℂ (C.determinantCore.Fiber x)
attribute [local instance] originalDeterminantRealMetric

/-- The original determinant Cartan scalar is the intrinsic curvature in
the same local line frame. Scalar multiplication makes the two connection
product terms cancel; the moving-field Lie-bracket term remains. -/
theorem originalDeterminantIntrinsicCurvature_eq_cartan
    (A : SpinCConnectionForms4 C)
    [CovariantDerivative.ContMDiffCovariantDerivative A.determinantCovariantDerivative ∞]
    (i : ι) {U : Set M} (hU : IsOpen U) (hUi : U ⊆ C.baseSet i) {x : M} (hx : x ∈ U)
    (X Y : ∀ y : M, TangentSpace I y)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X) U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% Y) U)
    (hαX : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (X y)) x)
    (hαY : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => A.determinantForm i y (Y y)) x)
    (w : ℂ) :
    determinantChartCoframe C i x
      (riemannOp A.determinantCovariantDerivative x (X x) (Y x)
        ((determinantChartCoframe C i x).symm w)) =
      originalDeterminantCartan A i X Y x * w := by
  have hZ : ContMDiffOn I (I.prod 𝓘(ℝ, ℂ)) ∞
      (fun y => (⟨y, (determinantChartCoframe C i y).symm w⟩ :
        TotalSpace ℂ C.determinantCore.Fiber)) U :=
    fun y hy => (determinantChartCoframe_inverse_smooth C i (hUi hy) w).contMDiffWithinAt
  rw [intrinsic_curvature_eq_local A.determinantCovariantDerivative hU hx hX hY hZ]
  have hq : ∀ᶠ y in 𝓝 x, ∀ v : ℂ,
      ContMDiffAt I (I.prod 𝓘(ℝ, ℂ)) 2
        (fun z => (⟨z, (realUnitaryCoframe (determinantChartCoframe C i) z).symm v⟩ :
          TotalSpace ℂ C.determinantCore.Fiber)) y := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds (hUi hx)] with y hy v
    exact (determinantChartCoframe_inverse_smooth C i hy v).of_le (by simp)
  have hfield (Z : ∀ y, TangentSpace I y) :
      (fun y => columnConnectionForm A.determinantCovariantDerivative
        (realUnitaryCoframe (determinantChartCoframe C i)) y (Z y)) =ᶠ[𝓝 x]
        (fun y => A.determinantOperatorForm i y (Z y)) := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds (hUi hx)] with y hy
    rw [originalDeterminantColumn_eq_cocycleForm C A i hy]
  have hc := column_curvature_constFrame A.determinantCovariantDerivative
    (realUnitaryCoframe (determinantChartCoframe C i)) hq X Y
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)) w
  have hd (Z : ∀ y, TangentSpace I y) :
      mvfderiv I (fun y => columnConnectionForm A.determinantCovariantDerivative
        (realUnitaryCoframe (determinantChartCoframe C i)) y (Z y)) x =
        mvfderiv I (fun y => A.determinantOperatorForm i y (Z y)) x := by
    unfold mvfderiv
    rw [(hfield Z).mfderiv_eq]
    rfl
  rw [hd X, hd Y, originalDeterminantColumn_eq_cocycleForm C A i (hUi hx)] at hc
  have hsX : mvfderiv I (fun y => A.determinantOperatorForm i y (X y)) x (Y x) =
      scalarOperator
        (mvfderiv I (fun y => A.determinantForm i y (X y)) x (Y x)) :=
    mvfderiv_scalarOperator hαX (Y x)
  have hsY : mvfderiv I (fun y => A.determinantOperatorForm i y (Y y)) x (X x) =
      scalarOperator
        (mvfderiv I (fun y => A.determinantForm i y (Y y)) x (X x)) :=
    mvfderiv_scalarOperator hαY (X x)
  rw [hsX, hsY] at hc
  calc
    _ = _ := hc
    _ = _ := by
      change _ * w - _ * w + _ * (_ * w) - _ * (_ * w) - _ * w =
        (_ - _ - _) * w
      ring_nf
      rfl

#check @originalDeterminantIntrinsicCurvature_eq_cartan
#print axioms originalDeterminantIntrinsicCurvature_eq_cartan

end IndexTheory.SpinCIndex.ProDeterminantCartanConsumer
