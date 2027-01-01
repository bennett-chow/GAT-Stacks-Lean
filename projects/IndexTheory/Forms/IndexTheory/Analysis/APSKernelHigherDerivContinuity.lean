import IndexTheory.Analysis.APSAdjointHigherDeriv
import IndexTheory.Geometry.CollarKernelTimeMinus

/-! # Joint smoothness of the spatial derivatives of both half-line APS kernels -/
noncomputable section
open Set
open scoped ContDiff
namespace IndexTheory.SpectralEta

private theorem contDiffOn_uDerivative {f f' : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2) {z | 0 < z.1})
    (hd : ∀ t, 0 < t → ∀ u v, HasDerivAt (fun w => f t w v) (f' t u v) u) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => f' z.1 z.2.1 z.2.2) {z | 0 < z.1} := by
  have ho : IsOpen {z : ℝ × ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ =>
      fderiv ℝ (fun z : ℝ × ℝ × ℝ => f z.1 z.2.1 z.2.2) z (0, 1, 0)) {z | 0 < z.1} :=
    (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  refine hc.congr fun z hz => ?_
  have hdf : DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2) z :=
    (hf.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hz)
  have hp : HasDerivAt (fun w : ℝ => ((z.1, w, z.2.2) : ℝ × ℝ × ℝ))
      ((0, 1, 0) : ℝ × ℝ × ℝ) z.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have h2 := hdf.hasFDerivAt.comp_hasDerivAt z.2.1 hp
  exact (hd z.1 hz z.2.1 z.2.2).unique h2

/-- Joint smoothness of the first spatial derivative of the positive APS kernel. -/
theorem contDiffOn_apsK1_tuv (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => apsK1 lam z.1 z.2.1 z.2.2) {z | 0 < z.1} :=
  contDiffOn_uDerivative (contDiffOn_apsHeatKernel_tuv lam)
    (fun _ ht u v => hasDerivAt_apsHeatKernel_K1 lam ht u v)

/-- Joint smoothness of the second spatial derivative of the positive APS kernel. -/
theorem contDiffOn_apsK2_tuv (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => apsK2 lam z.1 z.2.1 z.2.2) {z | 0 < z.1} :=
  contDiffOn_uDerivative (contDiffOn_apsK1_tuv lam)
    (fun _ ht u v => hasDerivAt_apsK1 lam ht u v)

/-- Joint smoothness of the third spatial derivative of the positive APS kernel. -/
theorem contDiffOn_apsK3_tuv (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => apsK3 lam z.1 z.2.1 z.2.2) {z | 0 < z.1} :=
  contDiffOn_uDerivative (contDiffOn_apsK2_tuv lam)
    (fun _ ht u v => hasDerivAt_apsK2 lam ht u v)

/-- Joint smoothness of the first spatial derivative of the adjoint APS kernel. -/
theorem contDiffOn_apsHeatKernelAdjDu_tuv (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdjDu lam z.1 z.2.1 z.2.2)
      {z | 0 < z.1} :=
  contDiffOn_uDerivative (contDiffOn_apsHeatKernelAdj_tuv lam)
    (fun _ ht u v => hasDerivAt_apsHeatKernelAdj lam ht u v)

/-- Joint smoothness of the second spatial derivative of the adjoint APS kernel. -/
theorem contDiffOn_apsHeatKernelAdjD2_tuv (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdjD2 lam z.1 z.2.1 z.2.2)
      {z | 0 < z.1} :=
  contDiffOn_uDerivative (contDiffOn_apsHeatKernelAdjDu_tuv lam)
    (fun _ ht u v => hasDerivAt_apsHeatKernelAdjDu lam ht u v)

/-- Joint smoothness of the third spatial derivative of the adjoint APS kernel. -/
theorem contDiffOn_apsHeatKernelAdjD3_tuv (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => apsHeatKernelAdjD3 lam z.1 z.2.1 z.2.2)
      {z | 0 < z.1} :=
  contDiffOn_uDerivative (contDiffOn_apsHeatKernelAdjD2_tuv lam)
    (fun _ ht u v => hasDerivAt_apsHeatKernelAdjD2 lam ht u v)

end IndexTheory.SpectralEta
