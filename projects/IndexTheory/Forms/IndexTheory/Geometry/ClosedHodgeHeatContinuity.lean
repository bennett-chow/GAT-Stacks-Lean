import IndexTheory.Geometry.ClosedHodgeHeatKernels
import IndexTheory.Geometry.WhitneyZeroFormTransfer
import IndexTheory.Analysis.OneFormHeatJointContinuity
import IndexTheory.Analysis.TwoFormHeatJointContinuity
import DifferentialGeometry.Analysis.Heat.Kernel.Smoothness
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Joint continuity of the actual closed Hodge heat kernel -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
open Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)

private theorem continuousOn_closed_zero :
    ContinuousOn (fun q : ℝ × M × M =>
      W.transfer 0 ((closedHodgeHeatKernels W g o).G₀ q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hc := (continuousOn_heatKernel g).smul
    (continuousOn_const : ContinuousOn (fun _ : ℝ × M × M => ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) (Ioi 0 ×ˢ univ))
  apply hc.congr
  intro q hq
  have ht : 0 < q.1 := hq.1
  have he : (closedHodgeHeatKernels W g o).G₀ q.1 =
      fun x y => heatKernel g q.1 x y • ContinuousLinearMap.id ℝ (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ) := by
    funext x y
    exact closedHodgeHeatKernels_zero W g o ht x y
  dsimp only
  rw [he, W.transfer_zero_smul_id]
  rfl

private theorem continuousOn_closed_one :
    ContinuousOn (fun q : ℝ × M × M =>
      W.transfer 1 ((closedHodgeHeatKernels W g o).G₁ q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  apply (continuousOn_transfer_oneFormHeatKernel g o W).congr
  intro q hq
  have ht : 0 < q.1 := hq.1
  dsimp only
  rw [dite_eq_left ht]
  congr 1
  funext x y
  exact closedHodgeHeatKernels_one W g o ht x y

private theorem continuousOn_closed_two :
    ContinuousOn (fun q : ℝ × M × M =>
      W.transfer 2 ((closedHodgeHeatKernels W g o).G₂ q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  apply (continuousOn_transfer_twoFormHeatKernel g o W).congr
  intro q hq
  have ht : 0 < q.1 := hq.1
  dsimp only
  rw [dite_eq_left ht]
  congr 1
  funext x y
  exact closedHodgeHeatKernels_two W g o ht x y

private theorem continuousOn_closed_three :
    ContinuousOn (fun q : ℝ × M × M =>
      W.transfer 3 ((closedHodgeHeatKernels W g o).G₃ q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hleft := ((W.continuous_opCoord (metricHodgeStarOneForm g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright := ((W.continuous_opCoord (metricHodgeStarOneForm g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  apply (hleft.clm_comp ((continuousOn_closed_one W g o).clm_comp hright)).congr
  intro q hq
  have ht : 0 < q.1 := hq.1
  have he : (closedHodgeHeatKernels W g o).G₃ q.1 = fun x y =>
      (W.opFibre (metricHodgeStarOneForm g o).toLinearMap x).comp
        (((closedHodgeHeatKernels W g o).G₁ q.1 x y).comp
          (W.opFibre (metricHodgeStarOneForm g o).symm.toLinearMap y)) := by
    funext x y
    rw [closedHodgeHeatKernels_three W g o ht, closedHodgeHeatKernels_one W g o ht]
    rfl
  dsimp only
  rw [he]
  apply W.transfer_opFibre_conj
  intro α β y hy
  change (-metricHodgeStarThreeForm g o α) y = (-metricHodgeStarThreeForm g o β) y
  rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply,
    metricHodgeStarThreeForm_pointwise g o α β y hy]

private theorem continuousOn_closed_four :
    ContinuousOn (fun q : ℝ × M × M =>
      W.transfer 4 ((closedHodgeHeatKernels W g o).G₄ q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hleft := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  apply (hleft.clm_comp ((continuousOn_closed_zero W g o).clm_comp hright)).congr
  intro q hq
  have ht : 0 < q.1 := hq.1
  have he : (closedHodgeHeatKernels W g o).G₄ q.1 = fun x y =>
      (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        (((closedHodgeHeatKernels W g o).G₀ q.1 x y).comp
          (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)) := by
    funext x y
    rw [closedHodgeHeatKernels_four W g o ht, closedHodgeHeatKernels_zero W g o ht]
  dsimp only
  rw [he]
  exact W.transfer_opFibre_conj _ _ (metricHodgeStarFourForm_pointwise g o) _ _ _

/-- The full closed de Rham heat kernel is jointly continuous at every positive time
in the common Whitney fibre, including both Hodge-star conjugate degrees. -/
theorem continuousOn_closedHodgeHeatKernels_block :
    ContinuousOn (fun q : ℝ × M × M =>
      (closedHodgeHeatKernels W g o).block W q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hc := (continuousOn_closed_zero W g o).prod_mapL ℝ
    ((continuousOn_closed_one W g o).prod_mapL ℝ ((continuousOn_closed_two W g o).prod_mapL ℝ
      ((continuousOn_closed_three W g o).prod_mapL ℝ (continuousOn_closed_four W g o))))
  apply hc.congr
  intro q _
  apply ContinuousLinearMap.ext
  intro b
  rfl

end IndexTheory.A4Geom
