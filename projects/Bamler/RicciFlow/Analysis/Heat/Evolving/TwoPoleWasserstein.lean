/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.WassersteinContraction
import RicciFlow.Analysis.Heat.Evolving.KernelMixtureComposition

/-! # Backward contraction for two distinct terminal poles -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual conjugate kernels at two different terminal poles contract
backward in time. Equal comparison times and terminal Dirac endpoints
are retained through the actual mixture composition law. -/
theorem IsEvolvingHeatKernel.wassersteinOne_two_poles_mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T₀ T₁ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (ht₀ : t ≤ T₀) (h₀b : T₀ ≤ b)
    (ht₁ : t ≤ T₁) (h₁b : T₁ ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (x : M) (ξ : TangentSpace I x),
      -2 * ricciTensor (g q) x ξ ξ ≤ deriv (fun u => (g u).inner x ξ ξ) q) (p q : M) :
    riemannianWassersteinOne (g s)
      (conjugateKernelProbability g K hK has (hst.trans ht₀) h₀b p)
      (conjugateKernelProbability g K hK has (hst.trans ht₁) h₁b q) ≤
    riemannianWassersteinOne (g t)
      (conjugateKernelProbability g K hK (has.trans hst) ht₀ h₀b p)
      (conjugateKernelProbability g K hK (has.trans hst) ht₁ h₁b q) := by
  have hh := hK.wassersteinOne_mixture_le hg has hst (ht₀.trans h₀b) hSR
    (conjugateKernelProbability g K hK (has.trans hst) ht₀ h₀b p)
    (conjugateKernelProbability g K hK (has.trans hst) ht₁ h₁b q)
  simpa only [hK.conjugateKernelMixture_conjugate] using hh

/-- Real-valued form of two-pole contraction, with finiteness supplied by
compact Riemannian geometry. -/
theorem IsEvolvingHeatKernel.wassersteinOne_two_poles_toReal_mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T₀ T₁ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (ht₀ : t ≤ T₀) (h₀b : T₀ ≤ b)
    (ht₁ : t ≤ T₁) (h₁b : T₁ ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (x : M) (ξ : TangentSpace I x),
      -2 * ricciTensor (g q) x ξ ξ ≤ deriv (fun u => (g u).inner x ξ ξ) q) (p q : M) :
    (riemannianWassersteinOne (g s)
      (conjugateKernelProbability g K hK has (hst.trans ht₀) h₀b p)
      (conjugateKernelProbability g K hK has (hst.trans ht₁) h₁b q)).toReal ≤
    (riemannianWassersteinOne (g t)
      (conjugateKernelProbability g K hK (has.trans hst) ht₀ h₀b p)
      (conjugateKernelProbability g K hK (has.trans hst) ht₁ h₁b q)).toReal :=
  ENNReal.toReal_mono (riemannianWassersteinOne_ne_top _ _ _)
    (hK.wassersteinOne_two_poles_mono hg has hst ht₀ h₀b ht₁ h₁b hSR p q)

end RicciFlow.Analysis.Heat.Evolving
