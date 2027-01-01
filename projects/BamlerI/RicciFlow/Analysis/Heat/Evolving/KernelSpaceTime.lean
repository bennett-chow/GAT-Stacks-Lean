/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily
import RicciFlow.MeasureTheory.Integral.DensityProduct
/-! # Actual conjugate kernel space-time measure

The fixed-reference density is the same supplied evolving kernel times the
actual Riemannian volume ratio. Product L1 and Fubini hold for jointly
continuous tests through the physical endpoints. Existence remains separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual conjugate-kernel density relative to one fixed Riemannian volume. -/
def conjugateKernelReferenceDensity (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (q : SmoothRiemannianMetric I M)
    (t : ℝ) (x : M) (r : ℝ) (y : M) : ℝ :=
  K x t y r * riemannianVolumeDensity q (g r) y

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb
omit [I.Boundaryless] in
/-- The reference density represents the actual measure at every strictly earlier time. -/
theorem conjugateKernelMeasure_eq_referenceDensity (q : SmoothRiemannianMetric I M) (x : M) :
    conjugateKernelMeasure g K t x s =
      (riemannianVolumeMeasure I M q).withDensity
        (fun y => ENNReal.ofReal (conjugateKernelReferenceDensity g K q t x s y)) := by
  have hJ := (riemannianVolumeDensity_contMDiff q (g s)).continuous.measurable.ennreal_ofReal
  have hKm : Measurable (fun y => ENNReal.ofReal (K x t y s)) :=
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
    (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  rw [conjugateKernelMeasure_of_lt g K hst, sliceVolume,
    riemannianVolumeMeasure_eq_withDensity q (g s), ← withDensity_mul _ hJ hKm]
  congr 1
  funext y
  dsimp only [Pi.mul_apply, conjugateKernelReferenceDensity]
  rw [ENNReal.ofReal_mul (hK.positive s t has hst htb x y).le, mul_comm]

omit [I.Boundaryless] hst in
/-- Joint continuity of the actual reference density on the open physical slab. -/
theorem conjugateKernelReferenceDensity_continuousOn
    (hg : MetricFamilyLocallySmoothOn g a b) (q : SmoothRiemannianMetric I M) (x : M) :
    ContinuousOn (Function.uncurry (conjugateKernelReferenceDensity g K q t x))
      (Ioo s t ×ˢ univ) := by
  have hg' := hg.contMDiffOn.mono (t := Ioo s t ×ˢ univ)
    (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩)
  have hq : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, q.inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    q.contMDiff.comp contMDiff_snd
  have hJ : ContinuousOn (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2)
      (Ioo s t ×ˢ univ) := by
    intro p hp
    exact (contMDiffAt_riemannianVolumeDensity_family
      (fun _ : ℝ × M => q) (fun p : ℝ × M => g p.1) Prod.snd p hq.contMDiffAt
      (hg'.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp))).continuousAt.continuousWithinAt
  exact ((hK.smooth.contMDiff_earlier htb x).continuousOn.mono
    (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2⟩, hp.2⟩)).mul hJ

omit [I.Boundaryless] in
/-- A continuous actual test is genuinely L1 on fixed-reference space-time,
including control of the singular terminal kernel by its probability law. -/
theorem conjugateKernel_spaceTime_integrable
    (hg : MetricFamilyLocallySmoothOn g a b) (q : SmoothRiemannianMetric I M) (x : M)
    (f : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc s t ×ˢ univ)) :
    Integrable (fun p : ℝ × M => conjugateKernelReferenceDensity g K q t x p.1 p.2 * f p.1 p.2)
      ((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M q)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  apply integrable_density_prod_of_absolute_time_integrable
    (riemannianVolumeMeasure I M q) (fun r => conjugateKernelMeasure g K t x r)
    (conjugateKernelReferenceDensity g K q t x) f
    (conjugateKernelReferenceDensity_continuousOn hK has htb hg q x)
    (hf.mono (fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩))
  · intro r hr y
    exact mul_nonneg (hK.positive r t (has.trans hr.1.le) hr.2 htb x y).le
      (riemannianVolumeDensity_pos q (g r) y).le
  · intro r hr
    exact conjugateKernelMeasure_eq_referenceDensity hK (has.trans hr.1.le) hr.2 htb q x
  · intro r hr
    let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
    exact (hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨⟨hr.1.le, hr.2.le⟩, mem_univ y⟩)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · exact (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (fun r hr => ⟨has.trans hr.1, hr.2⟩)
      (fun r y => |f r y|) hf.abs).intervalIntegrable_of_Icc hst.le

omit [I.Boundaryless] in
/-- Fubini identifies the actual fixed-reference product integral with the
actual conjugate expectation, using the same kernel at every time. -/
theorem conjugateKernel_spaceTime_integral
    (hg : MetricFamilyLocallySmoothOn g a b) (q : SmoothRiemannianMetric I M) (x : M)
    (f : ℝ → M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc s t ×ˢ univ)) :
    (∫ p : ℝ × M, conjugateKernelReferenceDensity g K q t x p.1 p.2 * f p.1 p.2
      ∂((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M q))) =
      ∫ r in s..t, ∫ y, f r y ∂conjugateKernelMeasure g K t x r := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  apply integral_density_prod_eq_interval_integral
    (riemannianVolumeMeasure I M q) (fun r => conjugateKernelMeasure g K t x r)
    (conjugateKernelReferenceDensity g K q t x) f hst.le
  · intro r hr
    exact ((conjugateKernelReferenceDensity_continuousOn hK has htb hg q x).comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)).measurable.ennreal_ofReal
  · intro r hr y
    exact mul_nonneg (hK.positive r t (has.trans hr.1.le) hr.2 htb x y).le
      (riemannianVolumeDensity_pos q (g r) y).le
  · intro r hr
    exact conjugateKernelMeasure_eq_referenceDensity hK (has.trans hr.1.le) hr.2 htb q x
  · exact conjugateKernel_spaceTime_integrable hK has hst htb hg q x f hf
end RicciFlow.Analysis.Heat.Evolving
