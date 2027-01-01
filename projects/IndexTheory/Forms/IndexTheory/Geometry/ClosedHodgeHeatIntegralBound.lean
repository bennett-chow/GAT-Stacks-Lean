import IndexTheory.Geometry.ClosedHodgeHeatContinuity
import IndexTheory.Analysis.ScalarHeatKernelIntegralBound
import IndexTheory.Analysis.OneFormHeatKernelIntegralBound
import IndexTheory.Analysis.TwoFormHeatKernelIntegralBound
import IndexTheory.Analysis.KernelIntegralBounds
import IndexTheory.Analysis.WhitneyBlockNorm

/-! # Integral bounds for the actual closed de Rham heat kernel -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
open Analysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g

private theorem closed_three_transfer {t : ℝ} (ht : 0 < t) (x y : M) :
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

private theorem closed_four_transfer {t : ℝ} (ht : 0 < t) (x y : M) :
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

private theorem continuous_closed_transfer0 {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : M × M => W.transfer 0 ((closedHodgeHeatKernels W g o).G₀ t) z.1 z.2) := by
  have hb := (continuousOn_closedHodgeHeatKernels_block W g o).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hc := (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.pr₀ (n := W.n))).clm_comp
    (hb.clm_comp (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.inj₀ (n := W.n))))
  apply hc.congr
  intro z
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem continuous_closed_transfer1 {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : M × M => W.transfer 1 ((closedHodgeHeatKernels W g o).G₁ t) z.1 z.2) := by
  have hb := (continuousOn_closedHodgeHeatKernels_block W g o).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hc := (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.pr₁ (n := W.n))).clm_comp
    (hb.clm_comp (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.inj₁ (n := W.n))))
  apply hc.congr
  intro z
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem continuous_closed_transfer2 {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : M × M => W.transfer 2 ((closedHodgeHeatKernels W g o).G₂ t) z.1 z.2) := by
  have hb := (continuousOn_closedHodgeHeatKernels_block W g o).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hc := (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.pr₂ (n := W.n))).clm_comp
    (hb.clm_comp (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.inj₂ (n := W.n))))
  apply hc.congr
  intro z
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem continuous_closed_transfer3 {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : M × M => W.transfer 3 ((closedHodgeHeatKernels W g o).G₃ t) z.1 z.2) := by
  have hb := (continuousOn_closedHodgeHeatKernels_block W g o).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hc := (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.pr₃ (n := W.n))).clm_comp
    (hb.clm_comp (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.inj₃ (n := W.n))))
  apply hc.congr
  intro z
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem continuous_closed_transfer4 {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : M × M => W.transfer 4 ((closedHodgeHeatKernels W g o).G₄ t) z.1 z.2) := by
  have hb := (continuousOn_closedHodgeHeatKernels_block W g o).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hc := (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.pr₄ (n := W.n))).clm_comp
    (hb.clm_comp (continuous_const : Continuous (fun _ : M × M => Whitney.FormFibre4.inj₄ (n := W.n))))
  apply hc.congr
  intro z
  apply ContinuousLinearMap.ext
  intro v
  rfl

variable [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev integralTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [integralTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

private theorem exists_closed_block_row_bound (hEnorm : IsMetricNorm g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ∫ y, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂μ ≤ A := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨A₁,hA₁,hrow₁,hcol₁⟩ := exists_oneFormHeatKernel_transfer_row_column_bound g hEnorm o W
  obtain ⟨A₂,hA₂,hrow₂,hcol₂⟩ := exists_twoFormHeatKernel_transfer_row_column_bound g hEnorm o W
  obtain ⟨L₁,hL₁⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarOneForm g o).toLinearMap).continuousOn
  obtain ⟨R₁,hR₁⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarOneForm g o).symm.toLinearMap).continuousOn
  obtain ⟨L₀,hL₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap).continuousOn
  obtain ⟨R₀,hR₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap).continuousOn
  let C₁ := max L₁ 0 * max R₁ 0
  let C₀ := max L₀ 0 * max R₀ 0
  have hC₁ : 0 ≤ C₁ := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨1 + A₁ + A₂ + C₁ * A₁ + C₀, by positivity, ?_⟩
  intro t ht x
  let K₀ := fun y => W.transfer 0 ((closedHodgeHeatKernels W g o).G₀ t) x y
  let K₁ := fun y => W.transfer 1 ((closedHodgeHeatKernels W g o).G₁ t) x y
  let K₂ := fun y => W.transfer 2 ((closedHodgeHeatKernels W g o).G₂ t) x y
  let K₃ := fun y => W.transfer 3 ((closedHodgeHeatKernels W g o).G₃ t) x y
  let K₄ := fun y => W.transfer 4 ((closedHodgeHeatKernels W g o).G₄ t) x y
  have hi0 : Integrable (fun y => ‖K₀ y‖) μ := by
    have hc := (continuous_closed_transfer0 W g o ht.1).comp
      (show Continuous (fun y : M => (x,y)) from continuous_const.prodMk continuous_id)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun y => ‖K₁ y‖) μ := by
    have hc := (continuous_closed_transfer1 W g o ht.1).comp
      (show Continuous (fun y : M => (x,y)) from continuous_const.prodMk continuous_id)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun y => ‖K₂ y‖) μ := by
    have hc := (continuous_closed_transfer2 W g o ht.1).comp
      (show Continuous (fun y : M => (x,y)) from continuous_const.prodMk continuous_id)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun y => ‖K₃ y‖) μ := by
    have hc := (continuous_closed_transfer3 W g o ht.1).comp
      (show Continuous (fun y : M => (x,y)) from continuous_const.prodMk continuous_id)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable (fun y => ‖K₄ y‖) μ := by
    have hc := (continuous_closed_transfer4 W g o ht.1).comp
      (show Continuous (fun y : M => (x,y)) from continuous_const.prodMk continuous_id)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb0 : (∫ y, ‖K₀ y‖ ∂μ) ≤ 1 := by
    have H := (scalarHeatKernel_transfer_row_column_bound g W ht.1).1 x
    have he : (closedHodgeHeatKernels W g o).G₀ t = fun x y =>
        DifferentialGeometry.Analysis.HeatEquation.heatKernel g t x y •
          ContinuousLinearMap.id ℝ (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ) := by
      funext x y
      exact closedHodgeHeatKernels_zero W g o ht.1 x y
    simpa only [K₀, he] using H
  have hb1 : (∫ y, ‖K₁ y‖ ∂μ) ≤ A₁ := by
    have he : (closedHodgeHeatKernels W g o).G₁ t = oneFormHeatKernel g o t ht.1 := by
      funext x y
      exact closedHodgeHeatKernels_one W g o ht.1 x y
    simpa only [K₁,he] using hrow₁ t ht.1 ht.2 x
  have hb2 : (∫ y, ‖K₂ y‖ ∂μ) ≤ A₂ := by
    have he : (closedHodgeHeatKernels W g o).G₂ t = twoFormHeatKernel g o t ht.1 := by
      funext x y
      exact closedHodgeHeatKernels_two W g o ht.1 x y
    simpa only [K₂,he] using hrow₂ t ht.1 ht.2 x
  have hb3 : (∫ y, ‖K₃ y‖ ∂μ) ≤ C₁ * A₁ := by
    have H := integral_norm_composed_kernel_le
      (fun y => W.opCoord (metricHodgeStarOneForm g o).toLinearMap x) K₁
      (fun y => W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)
      (fun y => (hL₁ x (mem_univ x)).trans (le_max_left _ 0))
      (fun y => (hR₁ y (mem_univ y)).trans (le_max_left _ 0)) hi1
    have he : ∀ y, K₃ y =
        (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
          ((K₁ y).comp (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)) := by
      intro y
      exact closed_three_transfer W g o ht.1 x y
    change (∫ y, ‖K₃ y‖ ∂μ) ≤ _
    simp_rw [he]
    exact H.trans (mul_le_mul_of_nonneg_left hb1 hC₁)
  have hb4 : (∫ y, ‖K₄ y‖ ∂μ) ≤ C₀ * (1 : ℝ) := by
    have H := integral_norm_composed_kernel_le
      (fun y => W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x) K₀
      (fun y => W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)
      (fun y => (hL₀ x (mem_univ x)).trans (le_max_left _ 0))
      (fun y => (hR₀ y (mem_univ y)).trans (le_max_left _ 0)) hi0
    have he : ∀ y, K₄ y =
        (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
          ((K₀ y).comp (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)) := by
      intro y
      exact closed_four_transfer W g o ht.1 x y
    change (∫ y, ‖K₄ y‖ ∂μ) ≤ _
    simp_rw [he]
    exact H.trans (mul_le_mul_of_nonneg_left hb0 hC₀)
  calc
    (∫ y, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂μ) ≤
        ∫ y, (‖K₀ y‖ + ‖K₁ y‖ + ‖K₂ y‖ + ‖K₃ y‖ + ‖K₄ y‖) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((((hi0.add hi1).add hi2).add hi3).add hi4)
        (ae_of_all _ fun y => Whitney.FormFibre4.norm_blockDiag_le (K₀ y) (K₁ y) (K₂ y) (K₃ y) (K₄ y))
    _ = (∫ y, ‖K₀ y‖ ∂μ) + (∫ y, ‖K₁ y‖ ∂μ) + (∫ y, ‖K₂ y‖ ∂μ) +
        (∫ y, ‖K₃ y‖ ∂μ) + ∫ y, ‖K₄ y‖ ∂μ := by
      erw [integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
        integral_add ((hi0.add hi1).add hi2) hi3, integral_add (hi0.add hi1) hi2, integral_add hi0 hi1]
    _ ≤ 1 + A₁ + A₂ + C₁ * A₁ + C₀ := by linarith

private theorem exists_closed_block_column_bound (hEnorm : IsMetricNorm g) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y, ∫ x, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂μ ≤ A := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨A₁,hA₁,hrow₁,hcol₁⟩ := exists_oneFormHeatKernel_transfer_row_column_bound g hEnorm o W
  obtain ⟨A₂,hA₂,hrow₂,hcol₂⟩ := exists_twoFormHeatKernel_transfer_row_column_bound g hEnorm o W
  obtain ⟨L₁,hL₁⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarOneForm g o).toLinearMap).continuousOn
  obtain ⟨R₁,hR₁⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarOneForm g o).symm.toLinearMap).continuousOn
  obtain ⟨L₀,hL₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap).continuousOn
  obtain ⟨R₀,hR₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) isCompact_univ
    (W.continuous_opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap).continuousOn
  let C₁ := max L₁ 0 * max R₁ 0
  let C₀ := max L₀ 0 * max R₀ 0
  have hC₁ : 0 ≤ C₁ := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨1 + A₁ + A₂ + C₁ * A₁ + C₀, by positivity, ?_⟩
  intro t ht y
  let K₀ := fun x => W.transfer 0 ((closedHodgeHeatKernels W g o).G₀ t) x y
  let K₁ := fun x => W.transfer 1 ((closedHodgeHeatKernels W g o).G₁ t) x y
  let K₂ := fun x => W.transfer 2 ((closedHodgeHeatKernels W g o).G₂ t) x y
  let K₃ := fun x => W.transfer 3 ((closedHodgeHeatKernels W g o).G₃ t) x y
  let K₄ := fun x => W.transfer 4 ((closedHodgeHeatKernels W g o).G₄ t) x y
  have hi0 : Integrable (fun x => ‖K₀ x‖) μ := by
    have hc := (continuous_closed_transfer0 W g o ht.1).comp
      (show Continuous (fun x : M => (x,y)) from continuous_id.prodMk continuous_const)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun x => ‖K₁ x‖) μ := by
    have hc := (continuous_closed_transfer1 W g o ht.1).comp
      (show Continuous (fun x : M => (x,y)) from continuous_id.prodMk continuous_const)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x => ‖K₂ x‖) μ := by
    have hc := (continuous_closed_transfer2 W g o ht.1).comp
      (show Continuous (fun x : M => (x,y)) from continuous_id.prodMk continuous_const)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun x => ‖K₃ x‖) μ := by
    have hc := (continuous_closed_transfer3 W g o ht.1).comp
      (show Continuous (fun x : M => (x,y)) from continuous_id.prodMk continuous_const)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 3]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable (fun x => ‖K₄ x‖) μ := by
    have hc := (continuous_closed_transfer4 W g o ht.1).comp
      (show Continuous (fun x : M => (x,y)) from continuous_id.prodMk continuous_const)
    exact (Continuous.norm (E := (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 4]→L[ℝ] ℝ)) hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb0 : (∫ x, ‖K₀ x‖ ∂μ) ≤ 1 := by
    have H := (scalarHeatKernel_transfer_row_column_bound g W ht.1).2 y
    have he : (closedHodgeHeatKernels W g o).G₀ t = fun x y =>
        DifferentialGeometry.Analysis.HeatEquation.heatKernel g t x y •
          ContinuousLinearMap.id ℝ (Euclidean4 [⋀^Fin 0]→L[ℝ] ℝ) := by
      funext x y
      exact closedHodgeHeatKernels_zero W g o ht.1 x y
    simpa only [K₀, he] using H
  have hb1 : (∫ x, ‖K₁ x‖ ∂μ) ≤ A₁ := by
    have he : (closedHodgeHeatKernels W g o).G₁ t = oneFormHeatKernel g o t ht.1 := by
      funext x y
      exact closedHodgeHeatKernels_one W g o ht.1 x y
    simpa only [K₁,he] using hcol₁ t ht.1 ht.2 y
  have hb2 : (∫ x, ‖K₂ x‖ ∂μ) ≤ A₂ := by
    have he : (closedHodgeHeatKernels W g o).G₂ t = twoFormHeatKernel g o t ht.1 := by
      funext x y
      exact closedHodgeHeatKernels_two W g o ht.1 x y
    simpa only [K₂,he] using hcol₂ t ht.1 ht.2 y
  have hb3 : (∫ x, ‖K₃ x‖ ∂μ) ≤ C₁ * A₁ := by
    have H := integral_norm_composed_kernel_le
      (fun x => W.opCoord (metricHodgeStarOneForm g o).toLinearMap x) K₁
      (fun x => W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)
      (fun x => (hL₁ x (mem_univ x)).trans (le_max_left _ 0))
      (fun x => (hR₁ y (mem_univ y)).trans (le_max_left _ 0)) hi1
    have he : ∀ x, K₃ x =
        (W.opCoord (metricHodgeStarOneForm g o).toLinearMap x).comp
          ((K₁ x).comp (W.opCoord (metricHodgeStarOneForm g o).symm.toLinearMap y)) := by
      intro x
      exact closed_three_transfer W g o ht.1 x y
    change (∫ x, ‖K₃ x‖ ∂μ) ≤ _
    simp_rw [he]
    exact H.trans (mul_le_mul_of_nonneg_left hb1 hC₁)
  have hb4 : (∫ x, ‖K₄ x‖ ∂μ) ≤ C₀ * (1 : ℝ) := by
    have H := integral_norm_composed_kernel_le
      (fun x => W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x) K₀
      (fun x => W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)
      (fun x => (hL₀ x (mem_univ x)).trans (le_max_left _ 0))
      (fun x => (hR₀ y (mem_univ y)).trans (le_max_left _ 0)) hi0
    have he : ∀ x, K₄ x =
        (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
          ((K₀ x).comp (W.opCoord (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)) := by
      intro x
      exact closed_four_transfer W g o ht.1 x y
    change (∫ x, ‖K₄ x‖ ∂μ) ≤ _
    simp_rw [he]
    exact H.trans (mul_le_mul_of_nonneg_left hb0 hC₀)
  calc
    (∫ x, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂μ) ≤
        ∫ x, (‖K₀ x‖ + ‖K₁ x‖ + ‖K₂ x‖ + ‖K₃ x‖ + ‖K₄ x‖) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((((hi0.add hi1).add hi2).add hi3).add hi4)
        (ae_of_all _ fun x => Whitney.FormFibre4.norm_blockDiag_le (K₀ x) (K₁ x) (K₂ x) (K₃ x) (K₄ x))
    _ = (∫ x, ‖K₀ x‖ ∂μ) + (∫ x, ‖K₁ x‖ ∂μ) + (∫ x, ‖K₂ x‖ ∂μ) +
        (∫ x, ‖K₃ x‖ ∂μ) + ∫ x, ‖K₄ x‖ ∂μ := by
      erw [integral_add (((hi0.add hi1).add hi2).add hi3) hi4,
        integral_add ((hi0.add hi1).add hi2) hi3, integral_add (hi0.add hi1) hi2, integral_add hi0 hi1]
    _ ≤ 1 + A₁ + A₂ + C₁ * A₁ + C₀ := by linarith

/-- The full, actual closed de Rham heat kernel has a uniform row and column
integral bound for small positive times, including both complementary degrees. -/
theorem exists_closedHodgeHeatKernels_block_row_column_bound (hEnorm : IsMetricNorm g) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ∫ y, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂μ ≤ A) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ y, ∫ x, ‖(closedHodgeHeatKernels W g o).block W t x y‖ ∂μ ≤ A) := by
  obtain ⟨A,hA,hrow⟩ := exists_closed_block_row_bound W g o hEnorm
  obtain ⟨B,hB,hcol⟩ := exists_closed_block_column_bound W g o hEnorm
  exact ⟨max A B,hA.trans (le_max_left _ _),
    fun t ht x => (hrow t ht x).trans (le_max_left _ _),
    fun t ht y => (hcol t ht y).trans (le_max_right _ _)⟩

end IndexTheory.A4Geom
