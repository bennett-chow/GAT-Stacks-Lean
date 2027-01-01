/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.MeasureTheory.Integral.WeakConvergence
/-!
# KernelWeakContinuity

Actual weak continuity and moving tests for a supplied evolving kernel.
The finite family is the exact conjugate measure on its physical interval;
its harmless off-domain completion does not change K or assert a PDE there.
Kernel existence remains separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite-measure realization of the same kernel on [a,t]. Off-domain values
are Dirac only to make a total family; no kernel assertion is made there. -/
def conjugateKernelFiniteFamily (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {a b t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (htb : t ≤ b) (x : M) (r : ℝ) : FiniteMeasure M :=
  if hr : r ∈ Icc a t then
    (conjugateKernelProbability g K hK hr.1 hr.2 htb x).toFiniteMeasure
  else (diracProba x).toFiniteMeasure

/-- The finite family is exactly the given conjugate measure on its physical domain. -/
theorem coe_conjugateKernelFiniteFamily
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (htb : t ≤ b) (x : M) (hr : r ∈ Icc a t) :
    (conjugateKernelFiniteFamily g K hK htb x r : Measure M) =
      conjugateKernelMeasure g K t x r := by
  dsimp only [conjugateKernelFiniteFamily]
  rw [dite_eq_left hr]
  rfl

/-- The terminal value is the genuine Dirac finite measure. -/
theorem conjugateKernelFiniteFamily_self
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelFiniteFamily g K hK htb x t = (diracProba x).toFiniteMeasure := by
  apply Subtype.ext
  change (conjugateKernelFiniteFamily g K hK htb x t : Measure M) = Measure.dirac x
  rw [coe_conjugateKernelFiniteFamily hK htb x ⟨hat,le_rfl⟩,
    conjugateKernelMeasure_self]

/-- Actual weak continuity of the conjugate finite measures through both endpoints. -/
theorem IsEvolvingHeatKernel.continuousOn_conjugateKernelFiniteFamily
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b) (x : M) :
    ContinuousOn (conjugateKernelFiniteFamily g K hK htb x) (Icc a t) := by
  intro r hr
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  rw [coe_conjugateKernelFiniteFamily hK htb x hr]
  apply (hK.continuousOn_conjugate_integral hg hat htb x φ φ.continuous r hr).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [coe_conjugateKernelFiniteFamily hK htb x hq]

/-- The right-hand weak limit at any earlier time is its actual conjugate measure. -/
theorem IsEvolvingHeatKernel.tendsto_conjugateKernelFiniteFamily_left
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    Tendsto (conjugateKernelFiniteFamily g K hK htb x) (𝓝[>] s)
      (𝓝 (conjugateKernelFiniteFamily g K hK htb x s)) := by
  apply (hK.continuousOn_conjugateKernelFiniteFamily hg (has.trans_lt hst) htb x
    s ⟨has,hst.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [Ioc_mem_nhdsGT hst] with r hr
  exact ⟨has.trans hr.1.le,hr.2⟩

/-- The left-hand terminal weak limit is Dirac at the actual pole. -/
theorem IsEvolvingHeatKernel.tendsto_conjugateKernelFiniteFamily_right
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b) (x : M) :
    Tendsto (conjugateKernelFiniteFamily g K hK htb x) (𝓝[<] t)
      (𝓝 (diracProba x).toFiniteMeasure) := by
  rw [← conjugateKernelFiniteFamily_self hK hat.le htb x]
  apply (hK.continuousOn_conjugateKernelFiniteFamily hg hat htb x
    t ⟨hat.le,le_rfl⟩).mono_of_mem_nhdsWithin
  filter_upwards [Ico_mem_nhdsLT hat] with r hr
  exact ⟨hr.1,hr.2.le⟩

/-- Jointly continuous moving tests have continuous actual kernel expectations
on any physical time set. No extension of tests outside that set is required. -/
theorem IsEvolvingHeatKernel.continuousOn_conjugate_moving_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (htb : t ≤ b) (x : M) {J : Set ℝ} (hJ : J ⊆ Icc a t)
    (f : ℝ → M → ℝ) (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ)) :
    ContinuousOn (fun r => ∫ y, f r y ∂conjugateKernelMeasure g K t x r) J := by
  intro r hr
  have h := FiniteMeasure.tendsto_integral_of_continuousOn
    ((hK.continuousOn_conjugateKernelFiniteFamily hg hat htb x).mono hJ r hr)
    (tendsto_id : Tendsto (fun q : ℝ => q) (𝓝[J] r) (𝓝[J] r)) hr hf
  rw [coe_conjugateKernelFiniteFamily hK htb x (hJ hr)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [coe_conjugateKernelFiniteFamily hK htb x (hJ hq)]
  rfl
end RicciFlow.Analysis.Heat.Evolving
