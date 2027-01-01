/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Geometry
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChowLuYang
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import Mathlib.Topology.Order.Compact

/-! # Scalar positivity and the compact core

Source: `VolumeDichotomy02.tex`, Appendix A, proof of `prop:radius`.
Scalar-zero Gaussian rigidity gives strict positivity on a nonflat shrinker.
Properness of the potential then extends an exterior positive lower bound
across the compact core. The exterior estimate and the exclusion of flatness
remain geometric inputs; neither is inferred from zero AVR in this module.
-/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

/-- A positive continuous function has a uniform positive lower bound if it
has one above a level of a potential tending to infinity off compact sets. -/
theorem uniform_positive_lower_bound_of_exterior
    {X : Type*} [TopologicalSpace X] {potential scalar : X → ℝ}
    (hproper : Tendsto potential (cocompact X) atTop)
    (hcont : Continuous scalar) (hpos : ∀ x, 0 < scalar x)
    (hext : ∃ A m : ℝ, 0 < m ∧ ∀ x, A ≤ potential x → m ≤ scalar x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ scalar x := by
  obtain ⟨A, m, hm, hext⟩ := hext
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp (hproper.eventually_gt_atTop A)
  obtain ⟨c, hc, hcore⟩ := hK.exists_forall_le' hcont.continuousOn
    (fun x _ => hpos x)
  refine ⟨min c m, lt_min hc hm, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (min_le_left _ _).trans (hcore x hx)
  · exact (min_le_right _ _).trans (hext x (hout hx).le)

section Shrinker

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- A scalar zero on a normalized complete shrinker forces the entire
Riemann tensor to vanish. This uses the pinned Gaussian rigidity theorem. -/
theorem flat_of_shrinker_scalar_eq_zero
    (h : normalizedGradientRicciSoliton g f) {x : M}
    (hx : metricScalarAt g x = 0) : ∀ y, metricRm04At g y = 0 :=
  (normalizedGradientRicciSoliton_isGaussian_iff_metricRm04At_eq_zero h).mp
    (normalizedGradientRicciSoliton_isGaussian_of_scalar_eq_zero h hx)

/-- Strict scalar positivity follows from nonflatness, without a bounded
scalar-curvature assumption. -/
theorem shrinker_scalar_pos_of_nonflat
    (h : normalizedGradientRicciSoliton g f)
    (hnonflat : ¬ (∀ x, metricRm04At g x = 0)) (x : M) :
    0 < metricScalarAt g x := by
  refine lt_of_le_of_ne (normalizedGradientRicciSoliton_scalar_nonneg h x) ?_
  intro hx
  exact hnonflat (flat_of_shrinker_scalar_eq_zero h hx.symm)

/-- The final compact-core step in Appendix A. Nonflatness and a positive
exterior scalar bound suffice; no global upper curvature bound is assumed. -/
theorem shrinker_scalar_uniform_lower_bound_of_exterior
    (h : normalizedGradientRicciSoliton g f)
    (hnonflat : ¬ (∀ x, metricRm04At g x = 0))
    (hext : ∃ A m : ℝ, 0 < m ∧ ∀ x, A ≤ f x → m ≤ metricScalarAt g x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x :=
  uniform_positive_lower_bound_of_exterior
    (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop h)
    (metricScalar_smooth g).continuous (shrinker_scalar_pos_of_nonflat h hnonflat) hext

/-- Package the compact-core conclusion in the existing scalar-sign stage. -/
theorem scalarSignStage_of_nonflat_exterior
    (h : normalizedGradientRicciSoliton g f)
    (hnonflat : ¬ (∀ x, metricRm04At g x = 0))
    (hext : ∃ A m : ℝ, 0 < m ∧ ∀ x, A ≤ f x → m ≤ metricScalarAt g x) :
    ScalarSignStage g :=
  ⟨normalizedGradientRicciSoliton_scalar_nonneg h,
    shrinker_scalar_uniform_lower_bound_of_exterior h hnonflat hext⟩

end Shrinker
end RicciFlow.VolumeDichotomy
