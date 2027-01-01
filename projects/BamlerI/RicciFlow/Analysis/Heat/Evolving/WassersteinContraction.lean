/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMixture
import RicciFlow.Analysis.Heat.Evolving.Lipschitz
import RicciFlow.Analysis.Heat.Evolving.ConjugateProbability
import RicciFlow.Geometry.Metric.WassersteinOne

/-!
# Backward Wasserstein contraction on a closed super-Ricci flow

The actual sameK mixtures of arbitrary probabilities contract. Dirac inputs
recover the pointed kernel estimate, including equal time. Actual adjoint
transport identifies smooth conjugate probabilities with their terminal mixtures.
Source: Bamler arXiv:2008.07093v3, Lem_monotonicity_W1;
integrated prop:w1-contraction, iteration136.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry

open DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual conjugate kernel mixtures contract dual Wasserstein one for arbitrary
terminal probability measures, including equal time. -/
theorem IsEvolvingHeatKernel.wassersteinOne_mixture_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (μ ν : ProbabilityMeasure M) :
    riemannianWassersteinOne (g s) (conjugateKernelMixture g K hK has hst htb μ)
      (conjugateKernelMixture g K hK has hst htb ν) ≤ riemannianWassersteinOne (g t) μ ν := by
  apply (riemannianWassersteinOne_le_iff_lipschitz _ _ _ _).mpr
  intro f hf
  have hL : ∀ x y, edist (f x) (f y) ≤ (1 : ℝ≥0∞) * riemannianEDistOf (g s) x y := by
    simpa only [one_mul] using hf
  have hc := continuous_of_riemannianEDistOf_lipschitz (g s) (L := 1) hL
  rw [hK.integral_conjugateKernelMixture_eq_heat has hst htb μ f hc,
    hK.integral_conjugateKernelMixture_eq_heat has hst htb ν f hc]
  apply (riemannianWassersteinOne_le_iff_lipschitz (g t) μ ν _).mp le_rfl
  intro x y
  simpa only [ENNReal.coe_one,one_mul] using
    kernelEvolution_lipschitz hK hg has hst htb f (L := 1) hL hSR x y

/-- The actual pointed-kernel dual distance is bounded by terminal point distance. -/
theorem IsEvolvingHeatKernel.wassersteinOne_conjugate_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x y : M) :
    riemannianWassersteinOne (g s) (conjugateKernelProbability g K hK has hst htb x)
      (conjugateKernelProbability g K hK has hst htb y) ≤ riemannianEDistOf (g t) x y := by
  simpa only [conjugateKernelMixture_dirac,riemannianWassersteinOne_dirac_dirac] using
    hK.wassersteinOne_mixture_le hg has hst htb hSR
      (Measure.dirac x).toProbabilityMeasure (Measure.dirac y).toProbabilityMeasure

/-- Actual smooth conjugate probabilities are exactly the canonical kernel mixture
of their terminal measure; this equality is derived from adjoint transport. -/
theorem IsConjugateHeatProbability.eq_conjugateKernelMixture
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    {k : ℝ → M → ℝ} {ν : ℝ → ProbabilityMeasure M}
    (hν : IsConjugateHeatProbability g a b k ν)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a ≤ b) : ν a = conjugateKernelMixture g K hK le_rfl hab le_rfl (ν b) := by
  rcases hab.eq_or_lt with he | hab
  · subst b
    exact (conjugateKernelMixture_self g K hK le_rfl le_rfl (ν a)).symm
  apply ProbabilityMeasure.toMeasure_injective
  let : PseudoMetricSpace M := (g a).toPseudoMetricSpace
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [hK.integral_conjugateKernelMixture_eq_heat le_rfl hab.le le_rfl (ν b) f f.continuous]
  exact hν.kernelEvolution_transport hg hK hab f f.continuous

/-- Smooth nonnegative actual conjugate probability families have nondecreasing
metric Wasserstein distance. The endpoint-only case is equality. -/
theorem IsConjugateHeatProbability.wassersteinOne_mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    {k₁ k₂ : ℝ → M → ℝ} {ν₁ ν₂ : ℝ → ProbabilityMeasure M}
    (hν₁ : IsConjugateHeatProbability g a b k₁ ν₁)
    (hν₂ : IsConjugateHeatProbability g a b k₂ ν₂)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a ≤ b)
    (hSR : ∀ q ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) :
    riemannianWassersteinOne (g a) (ν₁ a) (ν₂ a) ≤
      riemannianWassersteinOne (g b) (ν₁ b) (ν₂ b) := by
  rw [hν₁.eq_conjugateKernelMixture hK hg hab,hν₂.eq_conjugateKernelMixture hK hg hab]
  exact hK.wassersteinOne_mixture_le hg le_rfl hab le_rfl hSR (ν₁ b) (ν₂ b)
end RicciFlow.Analysis.Heat.Evolving
