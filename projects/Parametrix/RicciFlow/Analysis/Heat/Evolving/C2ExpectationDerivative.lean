/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.C2AdjointPairing
import RicciFlow.Analysis.Heat.Evolving.ClosedTransitionKernel
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.KernelMetricRegularity
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-! # Expectation differentiation at exactly C2,1 regularity -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [CompactSpace M] in
private theorem continuousOn_time_derivative {J : Set ℝ} (hJ : IsOpen J)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M => deriv (fun r => u r q.2) q.1) (J ×ˢ univ) := by
  intro q hq
  have h := ((hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hq)).fderiv_fst
    (m := ∞) (by simp)).clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  exact h.continuousAt.continuousWithinAt

/-- The actual forward heat operator applied to a finite-regularity test,
with its specified genuine first time derivative. -/
def heatTestResidual (g : ℝ → SmoothRiemannianMetric I M)
    (w dw : ℝ → M → ℝ) (r : ℝ) (y : M) : ℝ :=
  dw r y - sliceLaplacian g r (w r) y

/-- The actual signed density pairing differentiates at every strict interior
time for exactly C2 spatial slices and continuous first time derivatives. -/
theorem IsEvolvingHeatKernel.expectation_density_hasDerivAt_C2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {w dw : ℝ → M → ℝ} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hw : ContinuousOn (Function.uncurry w) (Ioo s t ×ˢ univ))
    (hdw : ContinuousOn (Function.uncurry dw) (Ioo s t ×ˢ univ))
    (hw' : ∀ q ∈ Ioo s t, ∀ y, HasDerivAt (fun v => w v y) (dw q y) q)
    (hsp : ∀ q ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w q))
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t) (x : M) :
    HasDerivAt (fun q => ∫ y, K x t y q * w q y ∂sliceVolume g q)
      (∫ y, K x t y r * heatTestResidual g w dw r y ∂sliceVolume g r) r := by
  let v := fun q y => K x t y q
  let dv := fun q y => deriv (fun z => v z y) q
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo s t ×ˢ univ) :=
    (hK.smooth.contMDiffOn_fixed_pole htb x).mono
      (fun q hq => ⟨⟨has.trans hq.1.1.le, hq.1.2⟩, hq.2⟩)
  have hv' (q : ℝ) (hq : q ∈ Ioo s t) (y : M) :
      HasDerivAt (fun z => v z y) (dv q y) q :=
    (((hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hq, mem_univ y⟩)).comp q
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hvsp : ContMDiff I 𝓘(ℝ, ℝ) 2 (v r) := by
    intro y
    exact ((hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hr, mem_univ y⟩)).curry_right).of_le (by simp)
  have hp := heat_adjoint_pairing_hasDerivAt_C2 g isOpen_Ioo
    (hg.contMDiffOn_interior.mono
      (fun q hq => ⟨⟨has.trans_lt hq.1.1, hq.1.2.trans_le htb⟩, hq.2⟩))
    w v dw dv hw hv.continuousOn hdw (continuousOn_time_derivative isOpen_Ioo hv)
    hw' hv' hr (hsp r hr) hvsp
  have hadj (y : M) : dv r y = -sliceLaplacian g r (v r) y -
      (1 / 2 : ℝ) * traceTimeDerivMetric I g r y * v r y := by
    have hd := (hK.adjoint r t (has.trans hr.1.le) hr.2 htb x y).hasDerivAt
      (Icc_mem_nhds (has.trans_lt hr.1) hr.2)
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g
      ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩ y] at hd
    exact hd.deriv
  have he : (fun q => ∫ y, w q y * v q y ∂sliceVolume g q) =
      (fun q => ∫ y, K x t y q * w q y ∂sliceVolume g q) := by
    funext q
    apply integral_congr_ae
    exact ae_of_all _ (fun y => mul_comm _ _)
  change HasDerivAt (fun q => ∫ y, w q y * v q y ∂sliceVolume g q) _ r at hp
  rw [he] at hp
  apply hp.congr_deriv
  apply integral_congr_ae
  filter_upwards with y
  rw [hadj y]
  dsimp only [heatTestResidual, sliceLaplacian, v]
  ring

/-- The original probability expectation has the exact interior derivative
for C2 spatial tests with continuous actual first time derivative. No mixed
time-space derivative or smooth diagonal density is assumed. -/
theorem IsEvolvingHeatKernel.expectation_hasDerivAt_C2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {w dw : ℝ → M → ℝ} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hw : ContinuousOn (Function.uncurry w) (Ioo s t ×ˢ univ))
    (hdw : ContinuousOn (Function.uncurry dw) (Ioo s t ×ˢ univ))
    (hw' : ∀ q ∈ Ioo s t, ∀ y, HasDerivAt (fun v => w v y) (dw q y) q)
    (hsp : ∀ q ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (w q))
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t) (x : M) :
    HasDerivAt (fun q => ∫ y, w q y ∂closedTransitionMeasure g K q t x)
      (∫ y, heatTestResidual g w dw r y ∂closedTransitionMeasure g K r t x) r := by
  have hd := hK.expectation_density_hasDerivAt_C2 hg hw hdw hw' hsp has htb hr x
  have he (q : ℝ) (hq : q ∈ Ioo s t) (φ : M → ℝ) :
      (∫ y, φ y ∂closedTransitionMeasure g K q t x) =
        ∫ y, K x t y q * φ y ∂sliceVolume g q := by
    rw [hK.classicalCore.integral_closedTransitionMeasure (has.trans hq.1.le) hq.2.le htb,
      kernelEvolution, ite_eq_right hq.2.ne']
  rw [he r hr]
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
  exact he q hq (w q)

end RicciFlow.Analysis.Heat.Evolving
