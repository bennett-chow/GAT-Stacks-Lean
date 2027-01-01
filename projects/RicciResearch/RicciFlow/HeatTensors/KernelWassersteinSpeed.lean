/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelCurveRegularity
import RicciFlow.HeatTensors.WassersteinForm
import RicciFlow.Geometry.Operator.GradientParameter
import RicciFlow.Geometry.Metric.GradientDensitySpeed

/-! The actual quadratic Wasserstein speed of the heat-kernel embedding,
with the earlier metric and both heat times fixed along the source curve. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry RicciFlow.Geometry.Operator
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

/-- The two-sided metric speed of the actual heat probability along a smooth
source curve is the square root of its Wasserstein tensor energy, at every
curve parameter. No metric-speed or continuity-equation hypothesis is assumed. -/
theorem tendsto_kernelWasserstein_div_abs (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (ε : ℝ) :
    Tendsto (fun h => (riemannianWassersteinTwo (g s)
      (conjugateKernelProbability g K hK has hst.le htb (γ (ε + h)))
      (conjugateKernelProbability g K hK has hst.le htb (γ ε))).toReal / |h|)
      (𝓝[≠] 0) (𝓝 (Real.sqrt (kernelWassersteinForm hK has hst htb hg hSR (γ ε)
        (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) (mfderiv 𝓘(ℝ, ℝ) I γ ε 1)))) := by
  let ρ (r : ℝ) := kernelDensity hK has hst htb (γ r)
  let P (r : ℝ) := kernelPotential hK has hst htb hg hSR (γ r)
    (mfderiv 𝓘(ℝ, ℝ) I γ r 1)
  let X (r : ℝ) := gradG (g s) (P r)
  let ν (r : ℝ) := conjugateKernelProbability g K hK has hst.le htb (γ r)
  have hP : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => P p.1 p.2) :=
    kernelPotential_source_curve_contMDiff hK has hst htb hg hSR γ hγ
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)) := by
    simpa only [X, grad_g_apply] using
      contMDiff_gradient_real_parameter (g s) (fun p : ℝ × M => P p.1 p.2) hP
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => ρ p.1 p.2) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      ((hγ.comp contMDiff_fst).prodMk contMDiff_snd)
  have hh := tendsto_riemannianWassersteinTwo_div_abs_of_gradient_continuity
    (g s) ρ X ν ε 1 (by norm_num) hX hρ.contMDiffOn
    (fun r _ y => (hK.positive s t has hst htb (γ r) y).le)
    (fun r _ => conjugateKernelMeasure_of_lt g K hst (γ r))
    (fun r _ y => kernelPotential_source_curve_continuity hK has hst htb hg hSR
      γ r (hγ.mdifferentiableAt (by simp)) y) (P ε) (fun y => grad_g_apply (g s) (P ε) y)
  have hswap (h : ℝ) : riemannianWassersteinTwo (g s) (ν ε) (ν (ε + h)) =
      riemannianWassersteinTwo (g s) (ν (ε + h)) (ν ε) := by
    let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
    exact riemannianWassersteinTwo_comm (g s) _ _
  simpa only [hswap, ν, P, coe_conjugateKernelProbability,
    ← kernelWassersteinForm_apply] using hh

/-- Squared heat-curve transport speed is exactly the diagonal Wasserstein
form. This pointwise limit implies the almost-everywhere speed identity. -/
theorem tendsto_kernelWasserstein_sq_div_sq (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (ε : ℝ) :
    Tendsto (fun h => (riemannianWassersteinTwo (g s)
      (conjugateKernelProbability g K hK has hst.le htb (γ (ε + h)))
      (conjugateKernelProbability g K hK has hst.le htb (γ ε))).toReal ^ 2 / h ^ 2)
      (𝓝[≠] 0) (𝓝 (kernelWassersteinForm hK has hst htb hg hSR (γ ε)
        (mfderiv 𝓘(ℝ, ℝ) I γ ε 1) (mfderiv 𝓘(ℝ, ℝ) I γ ε 1))) := by
  have hh := (tendsto_kernelWasserstein_div_abs hK has hst htb hg hSR γ hγ ε).pow 2
  simpa only [div_pow, sq_abs, Real.sq_sqrt
    (kernelWassersteinForm_nonneg hK has hst htb hg hSR (γ ε) _)] using hh

end RicciFlow.HeatTensors
