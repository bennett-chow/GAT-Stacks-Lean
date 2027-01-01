/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.ClosedBackwardUniqueness
import RicciFlow.Analysis.Heat.Evolving.PotentialSolution

/-! # Terminal equality determines the original signed classical solution -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Two original classical solutions with possibly different signed continuous
initial data agree everywhere if their terminal values agree. Smoothness is needed
only in the open slab; the initial values are not assumed equal. -/
theorem IsPotentialHeatSolution.backward_unique
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (Icc a b ×ˢ univ))
    {φ ψ : M → ℝ} {u v : ℝ → M → ℝ}
    (hu : IsPotentialHeatSolution g Q a b φ u)
    (hv : IsPotentialHeatSolution g Q a b ψ v)
    (hus : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hvs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hterminal : ∀ x, u b x = v b x) : ∀ t ∈ Icc a b, ∀ x, u t x = v t x := by
  have hw := hu.sub hv
  have hz := RicciFlow.Analysis.Parabolic.eq_zero_of_terminal_zero_of_locallySmooth_metric
    g hg hw.continuous (hus.sub hvs) hQ.continuousOn
    (fun t ht => hQ.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩)) hw.equation
    (fun x => sub_eq_zero.mpr (hterminal x))
  exact fun t ht x => sub_eq_zero.mp (hz t ht x)

end RicciFlow.Analysis.Heat.Evolving
