/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-!
# Actual conjugate probabilities on a time interval

The interval kernel supplies the original conjugate measure at every
admitted ordered pair. Equal time is Dirac and needs no nondegenerate
time restriction. The probability object has the identical underlying
measure on every closed restriction of the same kernel.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same actual conjugate measure is a probability at every admitted
ordered pair, including the Dirac endpoint and singleton time intervals. -/
theorem IsEvolvingHeatKernelOn.isProbabilityMeasure_conjugate
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x : M) :
    IsProbabilityMeasure (conjugateKernelMeasure g K t x s) := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    rw [conjugateKernelMeasure_self]
    infer_instance
  · exact (hK s t hlt (hJ.out hs ht)).isProbabilityMeasure_conjugate
      le_rfl hlt.le le_rfl x

/-- The interval probability retains the actual conjugate measure of K
and the Riemannian volume of its source time. -/
def conjugateKernelProbabilityOn
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {J : Set ℝ}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x : M) :
    ProbabilityMeasure M :=
  ⟨conjugateKernelMeasure g K t x s, hK.isProbabilityMeasure_conjugate hJ hs ht hst x⟩

/-- Passing to the probability object changes no underlying measure. -/
@[simp] theorem coe_conjugateKernelProbabilityOn
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {J : Set ℝ}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x : M) :
    (conjugateKernelProbabilityOn g K hK hJ hs ht hst x : Measure M) =
      conjugateKernelMeasure g K t x s := rfl

/-- Equal time is exactly the Dirac probability, independently of the
arbitrary total-function value of K on the diagonal. -/
theorem conjugateKernelProbabilityOn_self
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {J : Set ℝ}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {t : ℝ} (ht : t ∈ J) (x : M) :
    conjugateKernelProbabilityOn g K hK hJ ht ht le_rfl x =
      (Measure.dirac x).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_conjugateKernelProbabilityOn, conjugateKernelMeasure_self,
    Measure.coe_toProbabilityMeasure]

/-- Any closed-slab realization of the same K yields the identical
probability. The original endpoints and equal-time case are retained. -/
theorem conjugateKernelProbabilityOn_eq_closed
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) {J : Set ℝ}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {a b s t : ℝ} (hKclosed : IsEvolvingHeatKernel g a b K)
    (hs : s ∈ J) (ht : t ∈ J) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelProbabilityOn g K hK hJ hs ht hst x =
      conjugateKernelProbability g K hKclosed has hst htb x := rfl

end RicciFlow.Analysis.Heat.Evolving
