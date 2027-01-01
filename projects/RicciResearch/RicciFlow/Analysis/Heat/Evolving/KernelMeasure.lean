/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Probability and expectation for a supplied evolving heat kernel

These conclusions are conditional on an explicit canonical kernel contract.
No heat-kernel existence construction is imported. Spatial regularity follows
from its actual local smooth extensions even at the outer time endpoints.
The same K supplies the earlier density, probability and heat evolution;
equal-time evolution is represented by the actual Dirac measure.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every fixed positive-gap spatial slice of the actual kernel is jointly smooth,
including the two outer time endpoints. -/
theorem KernelSmoothOn.contMDiff_spatial {K : KernelFunction M} {a b s t : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun p : M × M => K p.1 t p.2 s) := by
  intro p
  obtain ⟨U, hU, F, hF, heq⟩ := hK ((t,p.1),(s,p.2)) ⟨has,hst,htb⟩
  let f : M × M → (ℝ × M) × (ℝ × M) := fun q => ((t,q.1),(s,q.2))
  have hf : ContMDiff (I.prod I) ((𝓘(ℝ,ℝ).prod I).prod (𝓘(ℝ,ℝ).prod I)) ∞ f :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk
      (contMDiff_const.prodMk contMDiff_snd)
  have hcomp := (hF.contMDiffAt hU).comp p hf.contMDiffAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds hU] with q hq
  exact (heq ⟨hq,has,hst,htb⟩).symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- The earlier conjugate measure of the supplied kernel; at equal time it is Dirac.
Only a<=s<=t<=b is meaningful under the kernel contract. -/
def conjugateKernelMeasure (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (t : ℝ) (x : M) (s : ℝ) : Measure M :=
  if s = t then Measure.dirac x else
    (sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K x t y s))

/-- The equal-time conjugate measure is the actual Dirac measure. -/
@[simp] theorem conjugateKernelMeasure_self (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (t : ℝ) (x : M) :
    conjugateKernelMeasure g K t x t = Measure.dirac x := by
  simp [conjugateKernelMeasure]

/-- At positive gap the measure uses exactly the supplied kernel and earlier volume. -/
theorem conjugateKernelMeasure_of_lt (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {s t : ℝ} (hst : s < t) (x : M) :
    conjugateKernelMeasure g K t x s =
      (sliceVolume g s).withDensity (fun y => ENNReal.ofReal (K x t y s)) := by
  simp only [conjugateKernelMeasure, ite_eq_right hst.ne]

/-- Conditional on the actual kernel contract, its earlier measure is a probability,
including equal time. -/
theorem IsEvolvingHeatKernel.isProbabilityMeasure_conjugate
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    IsProbabilityMeasure (conjugateKernelMeasure g K t x s) := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    rw [conjugateKernelMeasure_self]
    infer_instance
  · rw [conjugateKernelMeasure_of_lt g K hlt]
    have hc : Continuous (fun y => K x t y s) :=
      (hK.smooth.contMDiff_spatial has hlt htb).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hi : Integrable (fun y => K x t y s) (sliceVolume g s) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun y => (hK.positive s t has hlt htb x y).le)),
      hK.mass s t has hlt htb x, ENNReal.ofReal_one]

/-- The canonical probability object retains the exact conjugate measure of K. -/
def conjugateKernelProbability (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b : ℝ} (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) : ProbabilityMeasure M :=
  ⟨conjugateKernelMeasure g K t x s, hK.isProbabilityMeasure_conjugate has hst htb x⟩

/-- The probability object has exactly the supplied kernel's earlier measure. -/
@[simp] theorem coe_conjugateKernelProbability
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a b : ℝ} (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    (conjugateKernelProbability g K hK has hst htb x : Measure M) =
      conjugateKernelMeasure g K t x s := rfl

/-- Kernel evolution is exactly expectation under the same conjugate measure. -/
theorem IsEvolvingHeatKernel.kernelEvolution_eq_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) (φ : M → ℝ) :
    kernelEvolution g K s φ t x = ∫ y, φ y ∂conjugateKernelMeasure g K t x s := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    rw [kernelEvolution_self, conjugateKernelMeasure_self, integral_dirac]
  · rw [conjugateKernelMeasure_of_lt g K hlt]
    have hc : Continuous (fun y => K x t y s) :=
      (hK.smooth.contMDiff_spatial has hlt htb).continuous.comp
        (continuous_const.prodMk continuous_id)
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
    simp only [kernelEvolution, ite_eq_right hlt.ne',
      ENNReal.toReal_ofReal (hK.positive s t has hlt htb x _).le, smul_eq_mul]

end RicciFlow.Analysis.Heat.Evolving
