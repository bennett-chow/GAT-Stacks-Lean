/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Analysis.Parabolic.AdjointFisher
import RicciFlow.Bamler.Score.Calculus
import DifferentialGeometry.Tensor.RSTensor.Evaluation
/-!
# The actual evolving kernel Fisher upper bound

For a supplied evolving kernel on a closed smooth super Ricci flow, its actual
normalized Fisher form lies between zero and the later metric. This is Bamler's
directional p=2 score estimate, with the exact factor 2(t-s).

All adjoint densities, weak endpoints and forward frozen-score data are derived
from the same canonical hK. The canonical theorem uses the actual super-Ricci
metric derivative inequality; its proof constructs -1/2 times the metric tensor
derivative. Kernel existence remains a separate workstream. Outer slab endpoints
are allowed, and zero information is handled in the underlying checked engine.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual kernel Fisher form is bounded above under the actual super-Ricci
metric variation. All adjoint, forward, and endpoint inputs are derived from hK. -/
theorem kernelFisherForm_le_metric_of_metric_variation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (Q : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hgdot : ∀ r ∈ Ioo s t, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun u => (g u).inner x X Y) (-2 * Q r x (vec2 X Y)) r)
    (hQ : ∀ r ∈ Ioo s t, ∀ (x : M) (V : TangentSpace I x),
      Q r x (vec2 V V) ≤ metricRicciAt (g r) x (vec2 V V))
    (x : M) (v : TangentSpace I x) :
    kernelFisherForm hK has hst htb x v v ≤ (g t).inner x v v := by
  classical
  let q := kernelScore K t s x v
  have hq := (kernelScore_contMDiff hK has hst htb x v).continuous
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  let ν : M → ℝ → FiniteMeasure M := fun z r =>
    if hr : r ∈ Icc s t then
      (conjugateKernelProbability g K hK (has.trans hr.1) hr.2 htb z).toFiniteMeasure
    else (diracProba z).toFiniteMeasure
  have hνeq (z : M) (r : ℝ) (hr : r ∈ Icc s t) :
      (ν z r : Measure M) = conjugateKernelMeasure g K t z r := by
    dsimp only [ν]
    rw [dite_eq_left hr]
    rfl
  have hleft (z : M) : Tendsto (ν z) (𝓝[>] s) (𝓝 (ν z s)) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    have hc := hK.continuousOn_conjugate_integral hg (has.trans_lt hst) htb z φ φ.continuous
    have H : ContinuousWithinAt
        (fun r => ∫ y, φ y ∂conjugateKernelMeasure g K t z r) (Ioi s) s :=
      (hc s ⟨has, hst.le⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [Ioc_mem_nhdsGT hst] with r hr
        exact ⟨has.trans hr.1.le, hr.2⟩)
    rw [hνeq z s ⟨le_rfl, hst.le⟩]
    apply H.congr'
    filter_upwards [Ioc_mem_nhdsGT hst] with r hr
    rw [hνeq z r ⟨hr.1.le, hr.2⟩]
  have hright (z : M) : Tendsto (ν z) (𝓝[<] t) (𝓝 (diracProba z).toFiniteMeasure) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    have hc := hK.continuousOn_conjugate_integral hg (has.trans_lt hst) htb z φ φ.continuous
    have H : ContinuousWithinAt
        (fun r => ∫ y, φ y ∂conjugateKernelMeasure g K t z r) (Iio t) t :=
      (hc t ⟨has.trans hst.le, le_rfl⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [Ico_mem_nhdsLT hst] with r hr
        exact ⟨has.trans hr.1, hr.2.le⟩)
    have H' : Tendsto (fun r => ∫ y, φ y ∂conjugateKernelMeasure g K t z r)
        (𝓝[<] t) (𝓝 (φ z)) := by
      simpa only [ContinuousWithinAt, conjugateKernelMeasure_self, integral_dirac] using H
    have Hν : Tendsto (fun r => ∫ y, φ y ∂(ν z r : Measure M))
        (𝓝[<] t) (𝓝 (φ z)) := H'.congr' (by
      filter_upwards [Ico_mem_nhdsLT hst] with r hr
      rw [hνeq z r ⟨hr.1, hr.2.le⟩])
    change Tendsto (fun r => ∫ y, φ y ∂(ν z r : Measure M))
      (𝓝[<] t) (𝓝 (∫ y, φ y ∂Measure.dirac z))
    simpa only [integral_dirac] using Hν
  have h := adjoint_family_fisher_bound hst x v g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
    (fun z r y => K z t y r) (kernelEvolution g K s q)
    (fun z => (hK.smooth.contMDiff_earlier htb z).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2⟩, hp.2⟩))
    ((hK.smoothPositiveTimeData s hs q hq).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.le.trans htb⟩, hp.2⟩))
    ((hK.solvesContinuousData s hs q hq).continuous.mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    (fun z r hr y => (hK.positive r t (has.trans hr.1.le) hr.2 htb z y).le)
    (fun z r hr y => hK.adjoint_hasDerivAt ⟨has.trans_lt hr.1, hr.2⟩ htb z y)
    ν (fun z r hr => by rw [hνeq z r ⟨hr.1.le, hr.2.le⟩,
      conjugateKernelMeasure_of_lt g K hr.2]; rfl) hleft hright
    (fun z => by rw [hνeq z s ⟨le_rfl, hst.le⟩,
      conjugateKernelMeasure_of_lt g K hst]; rfl)
    ((hK.smooth.contMDiff_spatial has hst htb).of_le (by simp))
    (hK.positive s t has hst htb)
    (by funext y; exact kernelEvolution_self g K s q y)
    (fun r hr y => (hK.solvesContinuousData s hs q hq).equation r
      ⟨hr.1, hr.2.trans_le htb⟩ y)
    ((hK.kernelEvolution_gradient_energy_continuousOn hg hs q hq).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩)) Q hgdot hQ
  rw [hνeq x s ⟨le_rfl, hst.le⟩] at h
  rw [kernelFisherForm_apply]
  simpa only [pow_two, kernelScore] using h

/-- The Fisher upper bound for the actual kernel on a smooth super Ricci flow.
Only the actual metric derivative inequality is supplied, with no auxiliary Q. -/
theorem kernelFisherForm_le_metric
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    kernelFisherForm hK has hst htb x v v ≤ (g t).inner x v v := by
  let Q : ℝ → (y : M) → Tensor0SSpace 2 I y := fun r y =>
    (-1/2 : ℝ) • deriv (fun u => metricTensorField (g u) y) r
  have hd (r : ℝ) (hr : r ∈ Ioo s t) (y : M) (X Y : TangentSpace I y) :
      HasDerivAt (fun u => (g u).inner y X Y)
        ((deriv (fun u => metricTensorField (g u) y) r) (vec2 X Y)) r := by
    have hm := ((metricTensorField_contDiffOn_time g (Icc a b) hg.contMDiffOn y).contDiffAt
      (Icc_mem_nhds (has.trans_lt hr.1) (hr.2.trans_le htb))).differentiableAt (by simp)
    have he := (tensor0SEvalCLM (vec2 X Y)).hasFDerivAt.comp_hasDerivAt r hm.hasDerivAt
    change HasDerivAt (fun u => (metricTensorField (g u) y) (vec2 X Y))
      ((deriv (fun u => metricTensorField (g u) y) r) (vec2 X Y)) r at he
    simpa only [metricTensorField_apply,
      vec2, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] using he
  apply kernelFisherForm_le_metric_of_metric_variation hK hg has hst htb Q
  · intro r hr y X Y
    have he : -2 * Q r y (vec2 X Y) =
        (deriv (fun u => metricTensorField (g u) y) r) (vec2 X Y) := by
      dsimp only [Q]
      rw [smul_apply]
      simp only [smul_eq_mul]
      ring
    rw [he]
    exact hd r hr y X Y
  · intro r hr y V
    have hs := hSR r hr y V
    rw [(hd r hr y V V).deriv] at hs
    rw [metricRicciAt_apply_eq_ricciTensor]
    dsimp only [Q]
    rw [smul_apply]
    simp only [smul_eq_mul]
    linarith
/-- The full quadratic-form statement 0 <= F <= g for the same actual kernel. -/
theorem kernelFisherForm_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    0 ≤ kernelFisherForm hK has hst htb x v v ∧
      kernelFisherForm hK has hst htb x v v ≤ (g t).inner x v v :=
  ⟨kernelFisherForm_nonneg hK has hst htb x v,
    kernelFisherForm_le_metric hK hg has hst htb hSR x v⟩

/-- The actual directional score second moment has the sharp constant 1/(2 tau). -/
theorem kernelScore_second_moment_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    (∫ y, (kernelScore K t s x v y)^2 ∂conjugateKernelMeasure g K t x s) ≤
      (g t).inner x v v / (2 * (t-s)) := by
  have h := kernelFisherForm_le_metric hK hg has hst htb hSR x v
  rw [kernelFisherForm_apply] at h
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hst))).2
  rw [mul_comm]
  simpa only [pow_two] using h
end RicciFlow.Bamler.Score
