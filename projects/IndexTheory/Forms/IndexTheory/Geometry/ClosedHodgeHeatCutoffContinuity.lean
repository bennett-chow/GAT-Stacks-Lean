import IndexTheory.Geometry.ClosedHodgeHeatCutoffBlocks
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Joint continuity of the actual full cutoff heat kernels -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
open Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
variable (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)

/-- The actual full cutoff laplacian kernel is jointly continuous at positive time. -/
theorem continuousOn_closedHodgeHeatCutoffLaplacianKernel (χ : C^∞⟮(𝓡 4), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => closedHodgeHeatCutoffLaplacianKernel W g o χ χ.contMDiff q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  have h0 := continuousOn_zeroFormHeatCutoffLaplacianKernel g W χ
  have h1 := continuousOn_oneFormHeatCutoffLaplacianKernel g o W χ
  have h2 := continuousOn_twoFormHeatCutoffLaplacianKernel g o W χ
  have hleft1 := ((W.continuous_opCoord (metricHodgeStarOneForm g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright1 := ((W.continuous_opCoord (metricHodgeStarOneForm g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hleft0 := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright0 := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  have h3 := hleft1.clm_comp (h1.clm_comp hright1)
  have h4 := hleft0.clm_comp (h0.clm_comp hright0)
  have H := h0.prod_mapL ℝ (h1.prod_mapL ℝ (h2.prod_mapL ℝ (h3.prod_mapL ℝ h4)))
  apply H.congr
  intro q hq
  dsimp only
  rw [closedHodgeHeatCutoffLaplacianKernel_eq_block W g o χ hq.1]
  apply ContinuousLinearMap.ext
  intro b
  rfl

/-- The actual full cutoff residual kernel is jointly continuous at positive time. -/
theorem continuousOn_closedHodgeHeatCutoffResidualKernel (χ : C^∞⟮(𝓡 4), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => closedHodgeHeatCutoffResidualKernel W g o χ χ.contMDiff q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  have h0 := continuousOn_zeroFormHeatCutoffResidualKernel g W χ
  have h1 := continuousOn_oneFormHeatCutoffResidualKernel g o W χ
  have h2 := continuousOn_twoFormHeatCutoffResidualKernel g o W χ
  have hleft1 := ((W.continuous_opCoord (metricHodgeStarOneForm g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright1 := ((W.continuous_opCoord (metricHodgeStarOneForm g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hleft0 := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright0 := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  have h3 := hleft1.clm_comp (h1.clm_comp hright1)
  have h4 := hleft0.clm_comp (h0.clm_comp hright0)
  have H := h0.prod_mapL ℝ (h1.prod_mapL ℝ (h2.prod_mapL ℝ (h3.prod_mapL ℝ h4)))
  apply H.congr
  intro q hq
  dsimp only
  rw [closedHodgeHeatCutoffResidualKernel_eq_block W g o χ hq.1]
  apply ContinuousLinearMap.ext
  intro b
  rfl

/-- The actual full cutoff residuallaplacian kernel is jointly continuous at positive time. -/
theorem continuousOn_closedHodgeHeatCutoffResidualLaplacianKernel (χ : C^∞⟮(𝓡 4), M; ℝ⟯) :
    ContinuousOn (fun q : ℝ × M × M => closedHodgeHeatCutoffResidualLaplacianKernel W g o χ χ.contMDiff q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ univ) := by
  have h0 := continuousOn_zeroFormHeatCutoffResidualLaplacianKernel g W χ
  have h1 := continuousOn_oneFormHeatCutoffResidualLaplacianKernel g o W χ
  have h2 := continuousOn_twoFormHeatCutoffResidualLaplacianKernel g o W χ
  have hleft1 := ((W.continuous_opCoord (metricHodgeStarOneForm g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright1 := ((W.continuous_opCoord (metricHodgeStarOneForm g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hleft0 := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap).comp
    (continuous_snd.fst : Continuous (fun q : ℝ × M × M => q.2.1))).continuousOn (s := Ioi 0 ×ˢ univ)
  have hright0 := ((W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap).comp
    (continuous_snd.snd : Continuous (fun q : ℝ × M × M => q.2.2))).continuousOn (s := Ioi 0 ×ˢ univ)
  have h3 := hleft1.clm_comp (h1.clm_comp hright1)
  have h4 := hleft0.clm_comp (h0.clm_comp hright0)
  have H := h0.prod_mapL ℝ (h1.prod_mapL ℝ (h2.prod_mapL ℝ (h3.prod_mapL ℝ h4)))
  apply H.congr
  intro q hq
  dsimp only
  rw [closedHodgeHeatCutoffResidualLaplacianKernel_eq_block W g o χ hq.1]
  apply ContinuousLinearMap.ext
  intro b
  rfl

end IndexTheory.A4Geom
