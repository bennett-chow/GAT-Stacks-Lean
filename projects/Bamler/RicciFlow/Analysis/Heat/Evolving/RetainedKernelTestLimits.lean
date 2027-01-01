/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelLimitMass
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable
import RicciFlow.Analysis.Integration.Measure.UniformTestIntegralLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Compact test pairings of the same original kernel limit -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Earlier-variable compact continuous test pairings converge for the same
retained kernels and scalar limit, using uniform convergence only on the fixed
original test support and the actual original earlier-volume measure. -/
theorem retained_kernel_earlier_test_integral_tendsto
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (K : KernelFunction M)
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun i => ∫ y, (A i).pullbackKernel x t y s * f y
      ∂riemannianVolumeMeasure I M (g s)) atTop
      (𝓝 (∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s))) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hk := (kernel_limit_earlier_integrable_mass_le_one L A has hst htb x
    (fun y => K x t y s) (fun y => hlim.tendsto_at (a := ((t, x), (s, y)))
      ⟨has, hst, htb⟩)).2.2.1
  have hunif : TendstoUniformlyOn (fun i y => (A i).pullbackKernel x t y s)
      (fun y => K x t y s) atTop (tsupport f) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
      (hlim.comp (fun y => ((t, x), (s, y))) (fun _ _ => ⟨has, hst, htb⟩)
        (by fun_prop))
  exact RicciFlow.Analysis.Integration.Measure.tendsto_integral_mul_of_uniformOn_support
    (fun i y => (A i).pullbackKernel x t y s) (fun y => K x t y s) f
    (hf.integrable_of_hasCompactSupport hc) (subset_tsupport f)
    (Eventually.of_forall fun i =>
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
        ((A i).integrable_pullbackKernel_earlier has hst htb x).locallyIntegrable hf hc)
    (hk.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc) hunif

/-- Later-variable compact continuous test pairings converge with the actual
original later-volume measure; the same retained sequence is used. -/
theorem retained_kernel_later_test_integral_tendsto
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (K : KernelFunction M)
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun i => ∫ x, (A i).pullbackKernel x t y s * f x
      ∂riemannianVolumeMeasure I M (g t)) atTop
      (𝓝 (∫ x, K x t y s * f x ∂riemannianVolumeMeasure I M (g t))) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hk := (kernel_limit_later_integrable_mass_le_exp L A has hst htb y
    (fun x => K x t y s) (fun x => hlim.tendsto_at (a := ((t, x), (s, y)))
      ⟨has, hst, htb⟩)).2.2.1
  have hunif : TendstoUniformlyOn (fun i x => (A i).pullbackKernel x t y s)
      (fun x => K x t y s) atTop (tsupport f) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
      (hlim.comp (fun x => ((t, x), (s, y))) (fun _ _ => ⟨has, hst, htb⟩)
        (by fun_prop))
  exact RicciFlow.Analysis.Integration.Measure.tendsto_integral_mul_of_uniformOn_support
    (fun i x => (A i).pullbackKernel x t y s) (fun x => K x t y s) f
    (hf.integrable_of_hasCompactSupport hc) (subset_tsupport f)
    (Eventually.of_forall fun i =>
      LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
        ((A i).integrable_pullbackKernel_later has hst htb y).locallyIntegrable hf hc)
    (hk.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc) hunif

end RicciFlow.Analysis.Heat.Evolving
