import IndexTheory.Geometry.ClosedHodgeHeatKernels

/-! # Hodge-star conjugation of the actual closed Whitney heat kernel -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
open Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)

/-- Whitney coordinates preserve the actual Hodge-star conjugation in degree three. -/
theorem closedHodgeHeatKernels_transfer_three {t : ℝ} (ht : 0 < t) (x y : M) :
    W.transfer 3 ((closedHodgeHeatKernels W g o).G₃ t) x y =
      (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
        ((W.transfer 1 ((closedHodgeHeatKernels W g o).G₁ t) x y).comp
          (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)) := by
  have he : (closedHodgeHeatKernels W g o).G₃ t = fun x y =>
      (W.opFibre (metricHodgeStarOneForm g o).toLinearMap x).comp
        (((closedHodgeHeatKernels W g o).G₁ t x y).comp
          (W.opFibre (metricHodgeStarOneForm g o).symm.toLinearMap y)) := by
    funext x y
    rw [closedHodgeHeatKernels_three W g o ht, closedHodgeHeatKernels_one W g o ht]
    rfl
  rw [he]
  apply W.transfer_opFibre_conj
  intro α β y hy
  change (-metricHodgeStarThreeForm g o α) y = (-metricHodgeStarThreeForm g o β) y
  rw [DifferentialForm.neg_apply, DifferentialForm.neg_apply,
    metricHodgeStarThreeForm_pointwise g o α β y hy]

/-- Whitney coordinates preserve the actual Hodge-star conjugation in top degree. -/
theorem closedHodgeHeatKernels_transfer_four {t : ℝ} (ht : 0 < t) (x y : M) :
    W.transfer 4 ((closedHodgeHeatKernels W g o).G₄ t) x y =
      (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((W.transfer 0 ((closedHodgeHeatKernels W g o).G₀ t) x y).comp
          (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)) := by
  have he : (closedHodgeHeatKernels W g o).G₄ t = fun x y =>
      (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        (((closedHodgeHeatKernels W g o).G₀ t x y).comp
          (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)) := by
    funext x y
    rw [closedHodgeHeatKernels_four W g o ht, closedHodgeHeatKernels_zero W g o ht]
  rw [he]
  exact W.transfer_opFibre_conj _ _ (metricHodgeStarFourForm_pointwise g o) _ _ _

end IndexTheory.A4Geom
