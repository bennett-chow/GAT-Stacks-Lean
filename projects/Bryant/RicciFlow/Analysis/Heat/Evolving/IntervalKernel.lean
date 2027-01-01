/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Analysis.Heat.Evolving.KernelDensityCongr
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-!
# One actual heat kernel on an arbitrary time interval

The canonical kernel on each admitted positive time pair is selected on
that pair's closed interval. Uniqueness makes all selections agree on
every closed restriction. The full local contract is then transferred by
positive-gap congruence, including the physical boundary and trace laws.
No single closed slab or extension beyond an excluded endpoint is required.

This is an analytic interface for the general-interval obligations in
Bamler I, arXiv:2008.07093v3, particularly Section 9. Transport and source
headline transfer are separate consumers of this kernel construction.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped ContDiff Manifold

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The positive-gap domain with both actual times in the given time set. -/
def kernelDomainOn (M : Type*) (J : Set ℝ) : Set ((ℝ × M) × (ℝ × M)) :=
  {p | p.2.1 ∈ J ∧ p.1.1 ∈ J ∧ p.2.1 < p.1.1}

/-- The full actual kernel contract on every admitted nondegenerate closed
restriction. The same function K serves all restrictions. -/
def IsEvolvingHeatKernelOn (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) (K : KernelFunction M) : Prop :=
  ∀ a b, a < b → Icc a b ⊆ J → IsEvolvingHeatKernel g a b K

/-- Restriction of the time set retains the identical actual kernel. -/
theorem IsEvolvingHeatKernelOn.mono
    {g : ℝ → SmoothRiemannianMetric I M} {J V : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hV : V ⊆ J) :
    IsEvolvingHeatKernelOn g V K :=
  fun a b hab hsub => hK a b hab (hsub.trans hV)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The existing local extension hypothesis on a time set supplies exactly
the closed-slab smoothness required by the canonical kernel construction. -/
theorem metricFamilyLocallySmoothOn_of_locallySmoothOn
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    {a b : ℝ} (hsub : Icc a b ⊆ J) : MetricFamilyLocallySmoothOn g a b :=
  hg.mono hsub


/-- Any two full interval kernels agree on all actual positive time pairs.
No equality of artificial diagonal values is asserted or required. -/
theorem IsEvolvingHeatKernelOn.unique
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K L : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hL : IsEvolvingHeatKernelOn g J L)
    (hJ : OrdConnected J) :
    EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomainOn M J) := by
  intro p hp
  have hsub : Icc p.2.1 p.1.1 ⊆ J := hJ.out hp.1 hp.2.1
  exact ((hK p.2.1 p.1.1 hp.2.2 hsub).unique
    (hL p.2.1 p.1.1 hp.2.2 hsub)) ⟨le_rfl, hp.2.2, le_rfl⟩

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M]

/-- A single actual canonical kernel on an arbitrary interval. Off-domain
values are zero and have no role in its heat-kernel contract. -/
def intervalHeatKernel (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J) : KernelFunction M := by
  classical
  exact fun x t y s => if h : s ∈ J ∧ t ∈ J ∧ s < t then
    compactHeatKernel g h.2.2
      (metricFamilyLocallySmoothOn_of_locallySmoothOn hg (hJ.out h.1 h.2.1)) x t y s
    else 0

/-- The interval kernel equals the canonical closed-slab kernel at every
valid pair, including either outer time endpoint. -/
theorem intervalHeatKernel_eq_on_closed
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ J) :
    EqOn (kernelUncurry (intervalHeatKernel g hJ hg))
      (kernelUncurry (compactHeatKernel g hab
        (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub))) (kernelDomain M a b) := by
  intro p hp
  have hs : p.2.1 ∈ J := hsub ⟨hp.1, hp.2.1.le.trans hp.2.2⟩
  have ht : p.1.1 ∈ J := hsub ⟨hp.1.trans hp.2.1.le, hp.2.2⟩
  have h := compactHeatKernel_eq_on_restrict g hab
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub) hp.1 hp.2.1 hp.2.2
  have he := h (x := p) ⟨le_rfl, hp.2.1, le_rfl⟩
  have hpJ : p.2.1 ∈ J ∧ p.1.1 ∈ J ∧ p.2.1 < p.1.1 := ⟨hs, ht, hp.2.1⟩
  simpa only [kernelUncurry, intervalHeatKernel, dite_eq_left hpJ] using he.symm

/-- Actual metric smoothness constructs the full interval kernel contract.
No convergence, kernel compatibility or analytic estimate is an input. -/
theorem isEvolvingHeatKernelOn_intervalHeatKernel
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J) :
    IsEvolvingHeatKernelOn g J (intervalHeatKernel g hJ hg) := by
  intro a b hab hsub
  exact (isEvolvingHeatKernel_compactHeatKernel g hab
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub)).congr_kernel
      (intervalHeatKernel_eq_on_closed g hJ hg hab hsub)

/-- The canonical choice is compatible with restriction to any subinterval,
including open and half-open intervals. Equality is on genuine time pairs. -/
theorem intervalHeatKernel_eq_on_restrict
    (g : ℝ → SmoothRiemannianMetric I M) {J V : Set ℝ}
    (hJ : OrdConnected J) (hV : OrdConnected V)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J) (hsub : V ⊆ J) :
    EqOn (kernelUncurry (intervalHeatKernel g hJ hg))
      (kernelUncurry (intervalHeatKernel g hV (hg.mono hsub))) (kernelDomainOn M V) :=
  (isEvolvingHeatKernelOn_intervalHeatKernel g hV (hg.mono hsub)).unique
    ((isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg).mono hsub) hV

end RicciFlow.Analysis.Heat.Evolving
