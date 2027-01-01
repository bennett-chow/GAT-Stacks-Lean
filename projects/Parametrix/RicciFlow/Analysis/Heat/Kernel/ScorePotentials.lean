/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.FiniteMeasure
import RicciFlow.Analysis.Parabolic.AdjointScorePotentials

/-!
# Score potentials of the constructed stationary kernel

The initial datum is the actual logarithmic score of the spectral heat kernel.
Its evolution is the actual spectral heat semigroup. The terminal covariance
and integrated Gram identities below have no assumed kernel, forward solution,
weak endpoint, representation, or score-identity laws.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Laplacian (SmoothScalar smoothToLp)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem kernel_slice_smooth (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M => heatKernel g τ z.1 z.2) := by
  have h := (contMDiffOn_heatKernel g).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (s := univ) (fun _ _ => ⟨hτ, mem_univ _⟩)
  exact contMDiffOn_univ.mp h

private theorem reversed_kernel_smooth (g : SmoothRiemannianMetric I M) (τ : ℝ) (z : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => heatKernel g (τ-p.1) z p.2) (Ioo 0 τ ×ˢ univ) := by
  exact (contMDiffOn_heatKernel g).comp
    ((contMDiff_const.sub contMDiff_fst).prodMk
      (contMDiff_const.prodMk contMDiff_snd)).contMDiffOn
    (fun _ hp => ⟨sub_pos.mpr hp.1.2, mem_univ _⟩)

private theorem reversed_kernel_equation (g : SmoothRiemannianMetric I M)
    {τ r : ℝ} (hr : r < τ) (z y : M) :
    HasDerivAt (fun t => heatKernel g (τ-t) z y)
      (-laplacian (LeviCivita g) g (fun x => heatKernel g (τ-r) z x) y -
        (1 / 2) * traceTimeDerivMetric I (fun _ => g) r y * heatKernel g (τ-r) z y) r := by
  have htrace : traceTimeDerivMetric I (fun _ => g) r y = 0 := by
    simp only [traceTimeDerivMetric, deriv_const]
    change ((chartGramMatrix g y y)⁻¹ * (0 : Matrix _ _ ℝ)).trace = 0
    simp
  have hd := (heatKernel_hasDerivAt g (sub_pos.mpr hr) y z).comp r
    ((hasDerivAt_id r).const_sub τ)
  simpa only [Function.comp_def, heatKernel_symm g _ z, htrace,
    mul_zero, zero_mul, sub_zero, mul_neg_one] using hd

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem stationary_metric_smooth (g : SmoothRiemannianMetric I M)
    (τ : ℝ) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix g x p.2 i j)
      (Ioo 0 τ ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) :=
  (chartGramMatrix_entry_contMDiffOn g x i j).comp contMDiffOn_snd (fun _ hp => hp.2)

variable [ConnectedSpace M]

/-- Smooth frozen score datum of the constructed kernel, with an arbitrary real multiplier. -/
def heatKernelScoreInitial (g : SmoothRiemannianMetric I M) {τ : ℝ} (hτ : 0 < τ)
    (x : M) (v : TangentSpace I x) (c : ℝ) : SmoothScalar g :=
  ⟨fun y => c * manifoldDensityScore I (fun z y => heatKernel g τ z y) x v y,
    contMDiff_const.mul (contMDiff_manifoldDensityScore _ (kernel_slice_smooth g hτ)
      (heatKernel_pos g hτ) x v)⟩

/-- The actual stationary heat evolution of a frozen heat-kernel score. -/
def heatKernelScorePotential (g : SmoothRiemannianMetric I M) {τ : ℝ} (hτ : 0 < τ)
    (x : M) (v : TangentSpace I x) (c : ℝ) : ℝ → M → ℝ :=
  scalarHeatFlow g (smoothToLp g (heatKernelScoreInitial g hτ x v c))

private theorem score_forward_equation (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v : TangentSpace I x) (c : ℝ)
    (r : ℝ) (hr : r ∈ Ioo 0 τ) (y : M) :
    HasDerivAt (fun t => heatKernelScorePotential g hτ x v c t y)
      (laplacian (LeviCivita g) g (heatKernelScorePotential g hτ x v c r) y) r := by
  have h := (scalarHeatFlow_isHeatOnStationary_smoothInitial g
    (heatKernelScoreInitial g hτ x v c) hτ.le).equation r hr y
  simpa only [laplacianAt, stationaryMetricFamily,
    ← LeviCivita_eq_leviCivitaConnectionOfMetric, heatKernelScorePotential,
    zero_mul, add_zero] using h

/-- Terminal centering and the exact covariance gradient for a constructed score potential. -/
theorem heatKernelScorePotential_terminal (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v : TangentSpace I x) (c : ℝ) :
    let q (η : TangentSpace I x) :=
      manifoldDensityScore I (fun z y => heatKernel g τ z y) x η
    let w := heatKernelScorePotential g hτ x v c
    let ν := (heatKernelFiniteMeasure g τ x : Measure M)
    (∫ y, q v y ∂ν) = 0 ∧ w τ x = 0 ∧ MDifferentiable I 𝓘(ℝ, ℝ) (w τ) ∧
    (∀ η : TangentSpace I x, g.inner x η (gradientFun g (w τ) x) =
      c * ∫ y, q η y * q v y ∂ν) ∧
    (∫ y, (w 0 y)^2 ∂ν) = c^2 * ∫ y, (q v y)^2 ∂ν := by
  have hw := scalarHeatFlow_isHeatOnStationary_smoothInitial g
    (heatKernelScoreInitial g hτ x v c) hτ.le
  have h := adjoint_family_frozen_score_terminal hτ x v c (fun _ => g)
    (stationary_metric_smooth g τ) (fun z r y => heatKernel g (τ-r) z y)
    (heatKernelScorePotential g hτ x v c) (reversed_kernel_smooth g τ)
    hw.jointSmooth hw.jointCont (fun z _ hr y => heatKernel_nonneg g (sub_pos.mpr hr.2) z y)
    (fun z _ hr y => reversed_kernel_equation g hr.2 z y)
    (fun z r => heatKernelFiniteMeasure g (τ-r) z)
    (fun z _ hr => coe_heatKernelFiniteMeasure g (sub_pos.mpr hr.2) z)
    (fun z => tendsto_heatKernelFiniteMeasure_left g hτ z)
    (tendsto_heatKernelFiniteMeasure_right g τ)
    (fun z => coe_heatKernelFiniteMeasure g (by simpa using hτ) z)
    (by simpa only [sub_zero] using (kernel_slice_smooth g hτ).of_le (by simp))
    (by simpa only [sub_zero] using heatKernel_pos g hτ)
    (by
      funext y
      simpa only [sub_zero, heatKernelScorePotential, heatKernelScoreInitial] using
        scalarHeatFlow_smoothInitial_zero_apply g (heatKernelScoreInitial g hτ x v c) y)
    (score_forward_equation g hτ x v c)
  simpa only [sub_zero] using h.2

/-- Exact time-integrated Gram identity for two constructed normalized score potentials. -/
theorem heatKernelScorePotential_gram (g : SmoothRiemannianMetric I M)
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v₁ v₂ : TangentSpace I x) :
    let q (η : TangentSpace I x) :=
      manifoldDensityScore I (fun z y => heatKernel g τ z y) x η
    let w (η : TangentSpace I x) := heatKernelScorePotential g hτ x η (2*τ)
    let C (r : ℝ) := ∫ y, g.inner y (gradientFun g (w v₁ r) y)
      (gradientFun g (w v₂ r) y) ∂(heatKernelFiniteMeasure g (τ-r) x : Measure M)
    IntervalIntegrable C volume 0 τ ∧
    (∫ r in (0 : ℝ)..τ, C r) =
      τ * (2 * τ * ∫ y, q v₁ y * q v₂ y ∂(heatKernelFiniteMeasure g τ x : Measure M)) := by
  have hw (v : TangentSpace I x) := scalarHeatFlow_isHeatOnStationary_smoothInitial g
    (heatKernelScoreInitial g hτ x v (2*τ)) hτ.le
  have h := adjoint_family_normalized_score_gram hτ x v₁ v₂ (fun _ => g)
    (stationary_metric_smooth g τ) (fun z r y => heatKernel g (τ-r) z y)
    (heatKernelScorePotential g hτ x v₁ (2*τ))
    (heatKernelScorePotential g hτ x v₂ (2*τ)) (reversed_kernel_smooth g τ)
    (hw v₁).jointSmooth (hw v₂).jointSmooth (hw v₂).jointCont (hw v₁).jointCont
    (fun z _ hr y => heatKernel_nonneg g (sub_pos.mpr hr.2) z y)
    (fun z _ hr y => reversed_kernel_equation g hr.2 z y)
    (fun z r => heatKernelFiniteMeasure g (τ-r) z)
    (fun z _ hr => coe_heatKernelFiniteMeasure g (sub_pos.mpr hr.2) z)
    (fun z => tendsto_heatKernelFiniteMeasure_left g hτ z)
    (tendsto_heatKernelFiniteMeasure_right g τ)
    (fun z => coe_heatKernelFiniteMeasure g (by simpa using hτ) z)
    (by simpa only [sub_zero] using (kernel_slice_smooth g hτ).of_le (by simp))
    (by simpa only [sub_zero] using heatKernel_pos g hτ)
    (by
      funext y
      simpa only [sub_zero, heatKernelScorePotential, heatKernelScoreInitial] using
        scalarHeatFlow_smoothInitial_zero_apply g (heatKernelScoreInitial g hτ x v₁ (2*τ)) y)
    (by
      funext y
      simpa only [sub_zero, heatKernelScorePotential, heatKernelScoreInitial] using
        scalarHeatFlow_smoothInitial_zero_apply g (heatKernelScoreInitial g hτ x v₂ (2*τ)) y)
    (score_forward_equation g hτ x v₁ (2*τ)) (score_forward_equation g hτ x v₂ (2*τ))
  simpa only [sub_zero] using h

/-- Constructed stationary score potentials obey the Fisher bound and weighted defect
when the actual metric has nonnegative Ricci curvature. -/
theorem heatKernelScorePotential_fisher_defect (g : SmoothRiemannianMetric I M)
    (hRic : ∀ (y : M) (V : TangentSpace I y), 0 ≤ metricRicciAt g y (vec2 V V))
    {τ : ℝ} (hτ : 0 < τ) (x : M) (v : TangentSpace I x) :
    let q := manifoldDensityScore I (fun z y => heatKernel g τ z y) x v
    let w := heatKernelScorePotential g hτ x v (2*τ)
    let F := 2*τ * ∫ y, (q y)^2 ∂(heatKernelFiniteMeasure g τ x : Measure M)
    let G := g.inner x (gradientFun g (w τ) x) (gradientFun g (w τ) x)
    let D (r : ℝ) := ∫ y, 2 * normSq0S g y 2 (hessTensorAt g (w r) y) +
      2 * metricRicciAt g y (vec2 (gradientFun g (w r) y) (gradientFun g (w r) y))
        ∂(heatKernelFiniteMeasure g (τ-r) x : Measure M)
    w τ x = 0 ∧ g.inner x v (gradientFun g (w τ) x) = F ∧
    0 ≤ F ∧ G ≤ F ∧ F ≤ g.inner x v v ∧
    IntervalIntegrable (fun r => r * D r) volume 0 τ ∧
    (∫ r in (0 : ℝ)..τ, r * D r) = τ * (F-G) := by
  have hw := scalarHeatFlow_isHeatOnStationary_smoothInitial g
    (heatKernelScoreInitial g hτ x v (2*τ)) hτ.le
  have hwext := scalarHeatFlow_isHeatOnStationary_smoothInitial g
    (heatKernelScoreInitial g hτ x v (2*τ)) (T := τ+1) (by linarith)
  have hGc : ContinuousOn (fun p : ℝ × M =>
      g.inner p.2 (gradientFun g (heatKernelScorePotential g hτ x v (2*τ) p.1) p.2)
        (gradientFun g (heatKernelScorePotential g hτ x v (2*τ) p.1) p.2))
      (Ioc 0 τ ×ˢ univ) := by
    have h := (gradSq_joint (fun _ => g) isOpen_Ioo (stationary_metric_smooth g (τ+1))
      (heatKernelScorePotential g hτ x v (2*τ)) hwext.jointSmooth).continuousOn
    exact h.mono (fun p hp => ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩)
  have h := adjoint_family_normalized_score_defect hτ x v (fun _ => g)
    (stationary_metric_smooth g τ) (fun z r y => heatKernel g (τ-r) z y)
    (heatKernelScorePotential g hτ x v (2*τ)) (reversed_kernel_smooth g τ)
    hw.jointSmooth hw.jointCont (fun z _ hr y => heatKernel_nonneg g (sub_pos.mpr hr.2) z y)
    (fun z _ hr y => reversed_kernel_equation g hr.2 z y)
    (fun z r => heatKernelFiniteMeasure g (τ-r) z)
    (fun z _ hr => coe_heatKernelFiniteMeasure g (sub_pos.mpr hr.2) z)
    (fun z => tendsto_heatKernelFiniteMeasure_left g hτ z)
    (tendsto_heatKernelFiniteMeasure_right g τ)
    (fun z => coe_heatKernelFiniteMeasure g (by simpa using hτ) z)
    (by simpa only [sub_zero] using (kernel_slice_smooth g hτ).of_le (by simp))
    (by simpa only [sub_zero] using heatKernel_pos g hτ)
    (by
      funext y
      simpa only [sub_zero, heatKernelScorePotential, heatKernelScoreInitial] using
        scalarHeatFlow_smoothInitial_zero_apply g (heatKernelScoreInitial g hτ x v (2*τ)) y)
    (score_forward_equation g hτ x v (2*τ)) hGc (fun _ _ => 0)
    (by intro r _ y X Y; simpa using hasDerivAt_const r (g.inner y X Y))
    (by intro _ _ y V; simpa using hRic y V)
  simpa only [sub_zero, zero_apply] using h

end DifferentialGeometry.Analysis.HeatEquation
