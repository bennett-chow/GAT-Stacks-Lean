import IndexTheory.Geometry.ClosedHodgeHeatTransfer
import IndexTheory.Geometry.ClosedHodgeHeatCutoffBlocks
import IndexTheory.Analysis.OneFormHeatCutoffDerivative
import IndexTheory.Analysis.TwoFormHeatCutoffDerivative
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Strong operator-norm evolution of the full cutoff Hodge heat kernel -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.A4Geom
open Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
private def cutoffHeatBlock (χ : C^∞⟮(𝓡 4), M; ℝ⟯) (s : ℝ) (x y : M) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  let Q0 := χ x • W.transfer 0 (fun z w =>
    DifferentialGeometry.Analysis.HeatEquation.heatKernel g s z w •
      ContinuousLinearMap.id ℝ (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ)) x y
  let Q1 := if hs : 0 < s then χ x • W.transfer 1 (oneFormHeatKernel g o s hs) x y else 0
  let Q2 := if hs : 0 < s then χ x • W.transfer 2 (twoFormHeatKernel g o s hs) x y else 0
  Whitney.FormFibre4.blockDiag Q0 Q1 Q2
    ((W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
      (Q1.comp (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)))
    ((W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
      (Q0.comp (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)))

private def cutoffHeatDerivativeBlock (χ : C^∞⟮(𝓡 4), M; ℝ⟯) (t : ℝ) (x y : M) :
    Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n :=
  let D0 := zeroFormHeatCutoffResidualKernel g W χ t x y - zeroFormHeatCutoffLaplacianKernel g W χ t x y
  let D1 := oneFormHeatCutoffResidualKernel g o W χ t x y - oneFormHeatCutoffLaplacianKernel g o W χ t x y
  let D2 := twoFormHeatCutoffResidualKernel g o W χ t x y - twoFormHeatCutoffLaplacianKernel g o W χ t x y
  Whitney.FormFibre4.blockDiag D0 D1 D2
    ((W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
      (D1.comp (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)))
    ((W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
      (D0.comp (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)))

private theorem cutoffHeatBlock_eq (χ : C^∞⟮(𝓡 4), M; ℝ⟯) {s : ℝ} (hs : 0 < s) (x y : M) :
    χ x • (closedHodgeHeatKernels W g o).block W s x y = cutoffHeatBlock W g o χ s x y := by
  have e0 : (closedHodgeHeatKernels W g o).G₀ s = fun x y =>
      DifferentialGeometry.Analysis.HeatEquation.heatKernel g s x y •
        ContinuousLinearMap.id ℝ (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ) :=
    funext fun x => funext fun y => closedHodgeHeatKernels_zero W g o hs x y
  have e1 : (closedHodgeHeatKernels W g o).G₁ s = oneFormHeatKernel g o s hs :=
    funext fun x => funext fun y => closedHodgeHeatKernels_one W g o hs x y
  have e2 : (closedHodgeHeatKernels W g o).G₂ s = twoFormHeatKernel g o s hs :=
    funext fun x => funext fun y => closedHodgeHeatKernels_two W g o hs x y
  rw [InteriorKernels.block, Whitney.Data.blockTransfer,
    closedHodgeHeatKernels_transfer_three W g o hs,
    closedHodgeHeatKernels_transfer_four W g o hs,e0,e1,e2]
  apply ContinuousLinearMap.ext
  intro b
  simp only [cutoffHeatBlock,hs,↓reduceDIte]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · exact (map_smul (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x) (χ x)
      (W.transfer 1 (oneFormHeatKernel g o s hs) x y
        ((W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y) b.2.2.2.1))).symm
  · exact (map_smul (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x) (χ x)
      (W.transfer 0 (fun z w => DifferentialGeometry.Analysis.HeatEquation.heatKernel g s z w •
        ContinuousLinearMap.id ℝ (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ)) x y
        ((W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y) b.2.2.2.2))).symm

private theorem cutoffHeatDerivativeBlock_eq (χ : C^∞⟮(𝓡 4), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    cutoffHeatDerivativeBlock W g o χ t x y =
      closedHodgeHeatCutoffResidualKernel W g o χ χ.contMDiff t x y -
        closedHodgeHeatCutoffLaplacianKernel W g o χ χ.contMDiff t x y := by
  rw [closedHodgeHeatCutoffResidualKernel_eq_block W g o χ ht,
    closedHodgeHeatCutoffLaplacianKernel_eq_block W g o χ ht]
  apply ContinuousLinearMap.ext
  intro b
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · rfl
  · rfl
  · rfl
  · change (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x)
        ((oneFormHeatCutoffResidualKernel g o W χ t x y - oneFormHeatCutoffLaplacianKernel g o W χ t x y)
          ((W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y) b.2.2.2.1)) = _
    rw [sub_apply,map_sub]
    rfl
  · change (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x)
        ((zeroFormHeatCutoffResidualKernel g W χ t x y - zeroFormHeatCutoffLaplacianKernel g W χ t x y)
          ((W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y) b.2.2.2.2)) = _
    rw [sub_apply,map_sub]
    rfl

private theorem hasDerivAt_clm_conjugate {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : F →L[ℝ] G) (R : H →L[ℝ] E) {f : ℝ → E →L[ℝ] F}
    {f' : E →L[ℝ] F} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => L.comp ((f s).comp R)) (L.comp (f'.comp R)) t := by
  have hd := (hasDerivAt_const t L).clm_comp (hf.clm_comp (hasDerivAt_const t R))
  simpa only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,zero_add,add_zero] using hd

private theorem blockDiag_eq_sum {n : ℕ}
    (K₀ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ))
    (K₁ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ))
    (K₂ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ))
    (K₃ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ))
    (K₄ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)) :
    Whitney.FormFibre4.blockDiag K₀ K₁ K₂ K₃ K₄ =
      Whitney.FormFibre4.inj₀.comp (K₀.comp Whitney.FormFibre4.pr₀) +
      Whitney.FormFibre4.inj₁.comp (K₁.comp Whitney.FormFibre4.pr₁) +
      Whitney.FormFibre4.inj₂.comp (K₂.comp Whitney.FormFibre4.pr₂) +
      Whitney.FormFibre4.inj₃.comp (K₃.comp Whitney.FormFibre4.pr₃) +
      Whitney.FormFibre4.inj₄.comp (K₄.comp Whitney.FormFibre4.pr₄) := by
  apply ContinuousLinearMap.ext
  intro b
  rcases b with ⟨b0,b1,b2,b3,b4⟩
  change (K₀ b0,K₁ b1,K₂ b2,K₃ b3,K₄ b4) =
    (K₀ b0,0,0,0,0) + (0,K₁ b1,0,0,0) + (0,0,K₂ b2,0,0) +
      (0,0,0,K₃ b3,0) + (0,0,0,0,K₄ b4)
  simp only [Prod.mk_add_mk,add_zero,zero_add]

private theorem hasDerivAt_blockDiag {n : ℕ}
    {K₀ : ℝ → (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)} {D₀ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)}
    {K₁ : ℝ → (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)} {D₁ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ)}
    {K₂ : ℝ → (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)} {D₂ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)}
    {K₃ : ℝ → (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)} {D₃ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ)}
    {K₄ : ℝ → (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)} {D₄ : (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)} {t : ℝ}
    (h0 : HasDerivAt K₀ D₀ t) (h1 : HasDerivAt K₁ D₁ t)
    (h2 : HasDerivAt K₂ D₂ t) (h3 : HasDerivAt K₃ D₃ t) (h4 : HasDerivAt K₄ D₄ t) :
    HasDerivAt (fun s => Whitney.FormFibre4.blockDiag (K₀ s) (K₁ s) (K₂ s) (K₃ s) (K₄ s))
      (Whitney.FormFibre4.blockDiag D₀ D₁ D₂ D₃ D₄) t := by
  have d0 := hasDerivAt_clm_conjugate Whitney.FormFibre4.inj₀ Whitney.FormFibre4.pr₀ h0
  have d1 := hasDerivAt_clm_conjugate Whitney.FormFibre4.inj₁ Whitney.FormFibre4.pr₁ h1
  have d2 := hasDerivAt_clm_conjugate Whitney.FormFibre4.inj₂ Whitney.FormFibre4.pr₂ h2
  have d3 := hasDerivAt_clm_conjugate Whitney.FormFibre4.inj₃ Whitney.FormFibre4.pr₃ h3
  have d4 := hasDerivAt_clm_conjugate Whitney.FormFibre4.inj₄ Whitney.FormFibre4.pr₄ h4
  have hd := (((d0.add d1).add d2).add d3).add d4
  simpa only [blockDiag_eq_sum, Pi.add_apply] using! hd

private theorem cutoffHeatBlock_hasDerivAt (χ : C^∞⟮(𝓡 4), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (fun s => cutoffHeatBlock W g o χ s x y)
      (cutoffHeatDerivativeBlock W g o χ t x y) t := by
  have h0 := hasDerivAt_zeroFormHeatCutoffKernel g W χ ht x y
  have h1 := hasDerivAt_oneFormHeatCutoffKernel g o W χ ht x y
  have h2 := hasDerivAt_twoFormHeatCutoffKernel g o W χ ht x y
  let S1 := W.opCoord (metricHodgeStarOneForm g o).toLinearMap x
  let T1 := W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y
  let S0 := W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x
  let T0 := W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y
  have h3 := hasDerivAt_clm_conjugate S1 T1 h1
  have h4 := hasDerivAt_clm_conjugate S0 T0 h0
  simpa only [cutoffHeatBlock, cutoffHeatDerivativeBlock, S1, T1, S0, T0] using!
    (hasDerivAt_blockDiag h0 h1 h2 h3 h4)

/-- The actual five-degree output-cutoff kernel satisfies its strong heat equation
with its canonical cutoff residual and signature-square kernel. -/
theorem hasDerivAt_closedHodgeHeatCutoffKernel (χ : C^∞⟮(𝓡 4), M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    HasDerivAt (𝕜 := ℝ) (F := Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)
      (fun s : ℝ => χ x • (closedHodgeHeatKernels W g o).block W s x y)
      (closedHodgeHeatCutoffResidualKernel W g o χ χ.contMDiff t x y -
        closedHodgeHeatCutoffLaplacianKernel W g o χ χ.contMDiff t x y) t := by
  have H := cutoffHeatBlock_hasDerivAt W g o χ ht x y
  rw [cutoffHeatDerivativeBlock_eq W g o χ ht] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact cutoffHeatBlock_eq W g o χ hs x y

end IndexTheory.A4Geom
