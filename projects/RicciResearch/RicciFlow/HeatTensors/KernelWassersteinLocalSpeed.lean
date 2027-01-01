/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelWassersteinSpeed
import RicciFlow.Analysis.Manifold.CurveExtension

/-! The heat-kernel transport speed is local in the source-curve parameter. -/

noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The actual metric-speed identity only requires smoothness on a
neighborhood of the parameter, including curves given on open intervals. -/
theorem tendsto_kernelWasserstein_div_abs_of_contMDiffOn (γ : ℝ → M)
    {U : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U) (ε : ℝ) (hU : U ∈ 𝓝 ε) :
    Tendsto (fun h => (riemannianWassersteinTwo (g s)
      (conjugateKernelProbability g K hK has hst.le htb (γ (ε + h)))
      (conjugateKernelProbability g K hK has hst.le htb (γ ε))).toReal / |h|)
      (𝓝[≠] 0) (𝓝 (Real.sqrt (kernelWassersteinForm hK has hst htb hg hSR (γ ε)
        (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) (mfderiv 𝓘(ℝ, ℝ) I γ ε 1)))) := by
  obtain ⟨Γ, hΓ, he⟩ :=
    RicciFlow.Analysis.Manifold.exists_contMDiff_curve_eventuallyEq γ hU hγ
  have he₀ : Γ ε = γ ε := he.eq_of_nhds
  have hd : mfderiv 𝓘(ℝ, ℝ) I Γ ε 1 = mfderiv 𝓘(ℝ, ℝ) I γ ε 1 := by
    exact congrArg (fun L => L (1 : ℝ)) (he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I))
  have hh := tendsto_kernelWasserstein_div_abs hK has hst htb hg hSR Γ hΓ ε
  simp only [hd] at hh
  rw [he₀] at hh
  apply hh.congr'
  have hs : Tendsto (fun h : ℝ => ε + h) (𝓝[≠] 0) (𝓝 ε) := by
    have hc : Continuous (fun h : ℝ => ε + h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [hs.eventually he] with h hr
  simp only [hr]

/-- The local version of the squared-speed pullback formula holds at each
interior parameter of a smooth source curve. -/
theorem tendsto_kernelWasserstein_sq_div_sq_of_contMDiffOn (γ : ℝ → M)
    {U : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U) (ε : ℝ) (hU : U ∈ 𝓝 ε) :
    Tendsto (fun h => (riemannianWassersteinTwo (g s)
      (conjugateKernelProbability g K hK has hst.le htb (γ (ε + h)))
      (conjugateKernelProbability g K hK has hst.le htb (γ ε))).toReal ^ 2 / h ^ 2)
      (𝓝[≠] 0) (𝓝 (kernelWassersteinForm hK has hst htb hg hSR (γ ε)
        (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) (mfderiv 𝓘(ℝ, ℝ) I γ ε 1))) := by
  have hh := (tendsto_kernelWasserstein_div_abs_of_contMDiffOn
    hK has hst htb hg hSR γ hγ ε hU).pow 2
  simpa only [div_pow, sq_abs, Real.sq_sqrt
    (kernelWassersteinForm_nonneg hK has hst htb hg hSR (γ ε) _)] using hh

end RicciFlow.HeatTensors
