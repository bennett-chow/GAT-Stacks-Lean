/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelLimitMass
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelIntegrable
import RicciFlow.Analysis.Integration.Measure.UniformTestIntegralLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.Algebra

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

/-- The actual original composition integrand is integrable when its second
factor has the global bound inherited from the entire cap. -/
theorem kernel_composition_integrable_of_later_bound
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (K : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {s r t : ℝ} (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (x y : M) {D : ℝ} (hbound : ∀ z, |K z r y s| ≤ D) :
    Integrable (fun z => K x t z r * K z r y s) (riemannianVolumeMeasure I M (g r)) := by
  have hi := (kernel_limit_earlier_integrable_mass_le_one L A (has.trans hsr.le) hrt htb x
    (fun z => K x t z r) (fun z => hlim.tendsto_at (a := ((t, x), (r, z)))
      ⟨has.trans hsr.le, hrt, htb⟩)).2.2.1
  have hc : Continuous (fun z => K z r y s) :=
    hK.comp_continuous (show Continuous (fun z : M => ((r, z), (s, y))) by fun_prop)
      (fun _ => ⟨has, hsr, hrt.le.trans htb⟩)
  exact hi.mul_bdd hc.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbound z)

/-- Both factors of the actual retained composition integral converge on the
same fixed original compact test support. The intermediate measure is the original
canonical slice volume. A whole-space second-factor bound supplies integrability. -/
theorem retained_kernel_composition_test_tendsto
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (K : KernelFunction M)
    (hK : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hlim : TendstoLocallyUniformlyOn (fun i => kernelUncurry (A i).pullbackKernel)
      (kernelUncurry K) atTop (kernelDomain M a b))
    {s r t : ℝ} (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (x y : M) {D : ℝ} (hbound : ∀ z, |K z r y s| ≤ D)
    (hAbound : ∀ᶠ i in atTop, ∀ z, |(A i).pullbackKernel z r y s| ≤ D)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun i => ∫ z, (A i).pullbackKernel x t z r * (A i).pullbackKernel z r y s * f z
      ∂riemannianVolumeMeasure I M (g r)) atTop
      (𝓝 (∫ z, K x t z r * K z r y s * f z ∂riemannianVolumeMeasure I M (g r))) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g r)
  have hfirst : Continuous (fun z => K x t z r) :=
    hK.comp_continuous (show Continuous (fun z : M => ((t, x), (r, z))) by fun_prop)
      (fun _ => ⟨has.trans hsr.le, hrt, htb⟩)
  have hsecond : Continuous (fun z => K z r y s) :=
    hK.comp_continuous (show Continuous (fun z : M => ((r, z), (s, y))) by fun_prop)
      (fun _ => ⟨has, hsr, hrt.le.trans htb⟩)
  have hl1 : TendstoLocallyUniformlyOn (fun i z => (A i).pullbackKernel x t z r)
      (fun z => K x t z r) atTop (tsupport f) :=
    hlim.comp (fun z : M => ((t, x), (r, z)))
      (fun _ _ => ⟨has.trans hsr.le, hrt, htb⟩) (by fun_prop)
  have hl2 : TendstoLocallyUniformlyOn (fun i z => (A i).pullbackKernel z r y s)
      (fun z => K z r y s) atTop (tsupport f) :=
    hlim.comp (fun z : M => ((r, z), (s, y)))
      (fun _ _ => ⟨has, hsr, hrt.le.trans htb⟩) (by fun_prop)
  have hprod : TendstoUniformlyOn
      (fun i z => (A i).pullbackKernel x t z r * (A i).pullbackKernel z r y s)
      (fun z => K x t z r * K z r y s) atTop (tsupport f) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
      (hl1.mul₀ hl2 hfirst.continuousOn hsecond.continuousOn)
  have hvi := (kernel_composition_integrable_of_later_bound L A K hK hlim
    has hsr hrt htb x y hbound).locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc
  have hfi : ∀ᶠ i in atTop,
      Integrable (fun z => (A i).pullbackKernel x t z r * (A i).pullbackKernel z r y s * f z)
        (riemannianVolumeMeasure I M (g r)) := by
    filter_upwards [hAbound] with i hi
    have hv : AEStronglyMeasurable (fun z => (A i).pullbackKernel z r y s)
        (riemannianVolumeMeasure I M (g r)) :=
      ((A i).measurable_pullbackKernel_later has hsr (hrt.le.trans htb) y).aestronglyMeasurable
    have hpi := ((A i).integrable_pullbackKernel_earlier (has.trans hsr.le) hrt htb x).mul_bdd hv
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hi z)
    exact hpi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hf hc
  exact RicciFlow.Analysis.Integration.Measure.tendsto_integral_mul_of_uniformOn_support
    (fun i z => (A i).pullbackKernel x t z r * (A i).pullbackKernel z r y s)
    (fun z => K x t z r * K z r y s) f (hf.integrable_of_hasCompactSupport hc)
    (subset_tsupport f) hfi hvi hprod

end RicciFlow.Analysis.Heat.Evolving
