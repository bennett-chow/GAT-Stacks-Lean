/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingBackwardUniqueness
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Geometry.Metric.Family.ClosedSlabLocalExtension

/-! # Original signed backward-uniqueness contract on a closed smooth slab -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Closed-slab backward uniqueness from the original local metric smoothness
contract, with signed potential and signed solution. Only the metric is extended;
the solution remains on its original slab, and no evolution is extended. -/
theorem eq_zero_of_terminal_zero_of_locallySmooth_metric
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b))
    {Q u : ℝ → M → ℝ}
    (huc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (hQc : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (hQ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q t))
    (hpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x - Q t x * u t x) t)
    (hterminal : ∀ x, u b x = 0) : ∀ t ∈ Icc a b, ∀ x, u t x = 0 := by
  by_cases hab : a < b
  · obtain ⟨ε, hε, G, hG, hGg⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_extension
        a b hab.le g hg
    apply heat_potential_eq_zero_of_terminal_zero G hab isOpen_Ioo
      (J := Ioo (a - ε) (b + ε)) (by intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hG huc hu (V := fun t x => -Q t x) hQc.neg (fun t ht => (hQ t ht).neg) ?_ hterminal
    intro t ht x
    rw [hGg t (Ioo_subset_Icc_self ht)]
    simpa only [neg_mul, sub_eq_add_neg] using hpde t ht x
  · intro t ht x
    have htb : t = b := by linarith [ht.1, ht.2]
    exact htb ▸ hterminal x

/-- The exact original smooth compact-slab theorem: terminal zero forces a
smooth real heat-potential solution to vanish everywhere on the whole slab.
The original model is any finite-dimensional normed real space. -/
theorem signed_backward_uniqueness
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc a b ×ˢ univ))
    {Q u : ℝ → M → ℝ}
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry Q) (Icc a b ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hpde : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x - Q t x * u t x) t)
    (hterminal : ∀ x, u b x = 0) : ∀ t ∈ Icc a b, ∀ x, u t x = 0 := by
  by_cases hab : a < b
  · apply eq_zero_of_terminal_zero_of_locallySmooth_metric g
      (RicciFlow.Geometry.Metric.Family.locallySmoothOn_of_jointContMDiffOn_closed g hab hg)
      hu.continuousOn (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hQ.continuousOn
      ?_ hpde hterminal
    intro t ht
    exact hQ.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨Ioo_subset_Icc_self ht, mem_univ x⟩)
  · intro t ht x
    have htb : t = b := by linarith [ht.1, ht.2]
    exact htb ▸ hterminal x

end RicciFlow.Analysis.Parabolic
