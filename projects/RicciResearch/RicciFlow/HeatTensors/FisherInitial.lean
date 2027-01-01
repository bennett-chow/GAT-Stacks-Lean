/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.FisherBound
import RicciFlow.Analysis.Heat.Evolving.KernelDirectionalInitial
import RicciFlow.Analysis.Heat.Evolving.KernelVarianceInitial
import RicciFlow.Analysis.Manifold.PrescribedDifferential
import RicciFlow.Geometry.Flow.RicciFlow.KernelDensity

/-! # Short-time normalization of the actual Fisher tensor -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped Manifold ContDiff Topology

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (hat : a < t) (htb : t ≤ b)
  (hSR : ∀ q ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
include hK hg hat htb hSR

/-- The normalized Fisher quadratic form converges to the source metric.
The limit uses the actual source score and conjugate heat measure. -/
theorem kernelFisher_diagonal_tendsto (x : M) (v : TangentSpace I x) :
    Tendsto (fun s => 2 * (t-s) * ∫ y, (kernelScore K t s x v y)^2
      ∂conjugateKernelMeasure g K t x s) (𝓝[Ico a t] t) (𝓝 ((g t).inner x v v)) := by
  by_cases hv : v = 0
  · subst v
    have hq (s : ℝ) (y : M) : kernelScore K t s x (0 : TangentSpace I x) y = 0 := by
      exact (mfderiv I 𝓘(ℝ, ℝ) (fun z => Real.log (K z t y s)) x).map_zero
    simp only [hq, zero_pow (by decide : 2 ≠ 0), integral_zero, mul_zero, map_zero]
    exact tendsto_const_nhds
  obtain ⟨φ, hφ, _, hdφ⟩ := exists_contMDiff_mfderiv_eq x ((g t).inner x v)
  have hgrad : gradientFun (g t) φ x = v := by
    apply (metricFlatEquiv (g t) x).injective
    ext w
    rw [metricFlatEquiv_apply, metricFlatEquiv_apply, inner_gradientFun]
    exact congrArg (fun A => A w) hdφ
  let e := (g t).inner x v v
  have he : 0 < e := (g t).pos x v hv
  let A : ℝ → ℝ := fun s => mvfderiv (I := I) (kernelEvolution g K s φ t) x v
  let B : ℝ → ℝ := fun s => ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) /
    (2 * (t-s))
  have hA : Tendsto A (𝓝[Ico a t] t) (𝓝 e) := by
    have h := hK.tendsto_directional_earlier hg ⟨hat, htb⟩ φ (hφ.of_le (by simp)) x v
    have hd : mvfderiv (I := I) φ x v = e := congrArg (fun L => L v) hdφ
    simpa only [hd] using h
  have hB : Tendsto B (𝓝[Ico a t] t) (𝓝 e) := by
    simpa only [hgrad] using hK.tendsto_variance_div_time hg hat htb φ hφ x
  have hAB : Tendsto (fun s => (A s)^2 / B s) (𝓝[Ico a t] t) (𝓝 e) := by
    have hh := (hA.pow 2).div hB he.ne'
    change Tendsto (fun s => (A s)^2 / B s) (𝓝[Ico a t] t) (𝓝 (e^2/e)) at hh
    simpa only [pow_two, mul_div_cancel_right₀ e he.ne'] using hh
  have hl : ∀ᶠ s in 𝓝[Ico a t] t,
      (A s)^2 / B s ≤ 2 * (t-s) * ∫ y, (kernelScore K t s x v y)^2
        ∂conjugateKernelMeasure g K t x s := by
    filter_upwards [self_mem_nhdsWithin, hB.eventually (eventually_gt_nhds he)] with s hs hb
    apply (div_le_iff₀ hb).mpr
    have h := kernelEvolution_directional_sq_le_variance_fisher hK hs.1 hs.2 htb
      φ hφ.continuous x v
    rw [kernelFisherForm_apply] at h
    simpa only [A, B, pow_two, mul_comm] using h
  have hu : ∀ᶠ s in 𝓝[Ico a t] t,
      2 * (t-s) * ∫ y, (kernelScore K t s x v y)^2 ∂conjugateKernelMeasure g K t x s ≤ e := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := kernelFisherForm_le_metric hK hs.1 hs.2 htb hg
      (fun q hq => hSR q ⟨hs.1.trans_lt hq.1, hq.2⟩) x v
    rw [kernelFisherForm_apply] at h
    simpa only [pow_two] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hAB tendsto_const_nhds hl hu

/-- All pairings of the normalized Fisher tensor converge to those of the
source metric, by polarization of the quadratic convergence. -/
theorem kernelFisher_pairing_tendsto (x : M) (v w : TangentSpace I x) :
    Tendsto (fun s => 2 * (t-s) * ∫ y, kernelScore K t s x v y * kernelScore K t s x w y
      ∂conjugateKernelMeasure g K t x s) (𝓝[Ico a t] t) (𝓝 ((g t).inner x v w)) := by
  have h := (((kernelFisher_diagonal_tendsto hK hg hat htb hSR x (v+w)).sub
    (kernelFisher_diagonal_tendsto hK hg hat htb hSR x v)).sub
    (kernelFisher_diagonal_tendsto hK hg hat htb hSR x w)).div_const 2
  have hlim : ((g t).inner x (v+w) (v+w) - (g t).inner x v v - (g t).inner x w w) / 2 =
      (g t).inner x v w := by
    simp only [map_add, add_apply, (g t).symm x w v]
    ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [pow_two]
  rw [← kernelFisherForm_apply hK hs.1 hs.2 htb,
    ← kernelFisherForm_apply hK hs.1 hs.2 htb,
    ← kernelFisherForm_apply hK hs.1 hs.2 htb,
    ← kernelFisherForm_apply hK hs.1 hs.2 htb]
  simp only [map_add, LinearMap.add_apply, kernelFisherForm_symm hK hs.1 hs.2 htb x w v]
  ring

/-- The short-time normalization in the backward scale tau used for the heat
measure, with the source point and terminal time fixed. -/
theorem kernelFisher_scale_tendsto (x : M) (v w : TangentSpace I x) :
    Tendsto (fun τ => 2 * τ * ∫ y, kernelScore K t (t-τ) x v y * kernelScore K t (t-τ) x w y
      ∂conjugateKernelMeasure g K t x (t-τ)) (𝓝[Ioc (0 : ℝ) (t-a)] 0)
      (𝓝 ((g t).inner x v w)) := by
  have htime : Tendsto (fun τ : ℝ => t-τ) (𝓝[Ioc (0 : ℝ) (t-a)] 0) (𝓝[Ico a t] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun τ : ℝ => t-τ) (𝓝 0) (𝓝 (t-0)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa only [sub_zero] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  simpa only [Function.comp_def, sub_sub_cancel] using
    (kernelFisher_pairing_tendsto hK hg hat htb hSR x v w).comp htime

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle

omit hK hg hat htb hSR in
/-- The manuscript's normalization for an actual Ricci-flow solution. The
super-Ricci inequality is derived from the metric evolution equation. -/
theorem ricci_kernelFisher_scale_tendsto
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hat : a < t) (htb : t ≤ b) (hreg : Ioo a t ⊆ D.regular)
    (x : M) (v w : TangentSpace I x) :
    Tendsto (fun τ => 2 * τ * ∫ y, kernelScore K t (t-τ) x v y * kernelScore K t (t-τ) x w y
      ∂conjugateKernelMeasure S.base.metric K t x (t-τ)) (𝓝[Ioc (0 : ℝ) (t-a)] 0)
      (𝓝 ((S.base.metric t).inner x v w)) := by
  apply kernelFisher_scale_tendsto hK hg hat htb _ x v w
  intro q hq y V
  have hd := metricDerivAt S hS ⟨q, hreg hq⟩ y V V
  change HasDerivAt (fun r => (S.base.metric r).inner y V V)
    (-2 * S.ricciAt q y (vec2 V V)) q at hd
  have he : deriv (fun r => (S.base.metric r).inner y V V) q =
      -2 * ricciTensor (S.base.metric q) y V V := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hd.deriv
  exact he.symm.le

omit hK hg hat htb hSR in
/-- In any fixed source-metric orthonormal basis, the actual normalized Fisher
matrix converges to the identity matrix. -/
theorem ricci_kernelFisher_matrix_tendsto
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hat : a < t) (htb : t ≤ b) (hreg : Ioo a t ⊆ D.regular)
    (x : M) {ι : Type*} [DecidableEq ι] (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, (S.base.metric t).inner x (e i) (e j) = if i = j then 1 else 0) :
    Tendsto (fun τ => (fun i j => 2 * τ * ∫ y,
      kernelScore K t (t-τ) x (e i) y * kernelScore K t (t-τ) x (e j) y
        ∂conjugateKernelMeasure S.base.metric K t x (t-τ) : Matrix ι ι ℝ))
      (𝓝[Ioc (0 : ℝ) (t-a)] 0) (𝓝 (1 : Matrix ι ι ℝ)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [he, Matrix.one_apply] using
    ricci_kernelFisher_scale_tendsto S hS hK hg hat htb hreg x (e i) (e j)

end RicciFlow.HeatTensors
