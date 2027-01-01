/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashGaussianEarlier

/-!
# One coefficient for both Gaussian entropy references

The four inequalities in Bamler I, arXiv:2008.07093v3,
`Thm_HK_pointwise_Gaussian`, use one coefficient: the maximum of the
original-reference and earlier-pole coefficients. Both constituent
coefficients are continuous in the signed scalar-time parameter and
positive slack, so their maximum has the same dependence.

Only the earlier-pole conclusions require extra past. The ordinary
conclusions hold on the original slab, including its oldest face.
The explicit compact preconnected boundaryless positive-dimensional
ambient remains separate from literal source-convention reconciliation.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- Both original Gaussian bounds and every admissible earlier-reference
replacement hold with one common coefficient. The printed scalar bound is
required only on `[s,t]`. Extra past is quantified solely in the replacement
conclusions; it is not a premise of the original two bounds. -/
theorem kernel_gaussian_bounds_and_earlier_references
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t ε : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ r ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric r) y)
    (hε : 0 < ε) (x : M) :
    let C := max (gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
      (earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
    (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ y : M,
      K x t y s ≤ C * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    (∀ y y' : M, K x t y s * K x t y' s ≤
      C * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 /
          ((8 + ε) * (t - s)))) ∧
    ∀ τ : ℝ, a ≤ s - τ → ε * (t - s) ≤ τ →
      (∀ z : M, IsHnCenter S.family.metric K x t s z → ∀ y : M,
        K x t y s ≤ C * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy S.family.metric K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) z y).toReal ^ 2 /
            ((8 + ε) * (t - s)))) ∧
      (∀ y y' : M, K x t y s * K x t y' s ≤
        C * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
          Real.exp (-2 * pointedNashEntropy S.family.metric K (s - τ) s y) *
          Real.exp (-(riemannianEDistOf (S.family.metric s) y y').toReal ^ 2 /
            ((8 + ε) * (t - s)))) := by
  have hΔ : 0 < t - s := sub_pos.mpr hst
  have hleft := le_max_left
    (gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
    (earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
  have hright := le_max_right
    (gaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
    (earlierGaussianKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) ε)
  obtain ⟨hpoint, hpair⟩ := kernel_gaussian_bounds_of_scalar_lower_slab
    S hS hK hg hflow hcarrier has hst htb hn Rmin hR hε x
  refine ⟨?_, ?_, ?_⟩
  · intro z hz y
    exact (hpoint z hz y).trans (by gcongr)
  · intro y y'
    exact (hpair y y').trans (by gcongr)
  · intro τ hpast hscale
    obtain ⟨hepoint, hepair⟩ := kernel_gaussian_bounds_earlier_entropy_of_scalar_lower_slab
      S hS hK hg hflow hcarrier hpast hst htb hn Rmin hR hε hscale x
    constructor
    · intro z hz y
      exact (hepoint z hz y).trans (by gcongr)
    · intro y y'
      exact (hepair y y').trans (by gcongr)

end RicciFlow.Bamler.Entropy
