/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Geometry.RicciFlow

/-!
# The conjugate heat equation along a Ricci flow

The repository's classical conjugate heat equation `IsConjugateHeatOn g c d v` (journal (3.10) of
Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023) is
`-∂_t v = Δ_{g_t} v + (1/2) tr_{g_t}(∂_t g_t) v` at the open times of `[c, d]`; it is the
equation of the conjugate heat flows of journal Theorem 3.36 along a super Ricci flow. Along a
Ricci flow `(1/2) tr_{g_t}(∂_t g_t) = -R_{g_t}` (`IsRicciFlowOn.traceTimeDerivMetric_eq`), so it is
Bamler's `□* v = (-∂_t - Δ_{g_t} + R_{g_t}) v = 0`, i.e. `-∂_t v = Δ_{g_t} v - R_{g_t} v`.

- `IsRicciFlowOn.conjugateHeatRate_eq`: the pointwise rewriting of the rate;
- `IsRicciFlowOn.isConjugateHeatOn_iff`: for `(c, d) ⊆ J`, `IsConjugateHeatOn g c d v` holds iff
  `v` has the same regularity and solves `-∂_t v = Δ_{g_t} v - R_{g_t} v` at the open times.

The scalar curvature is DifferentialGeometry's `metricScalarAt`; the Laplacian is the contract's
`sliceLaplacian g t = laplacian (LeviCivita (g t)) (g t)`.
-/

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure (traceTimeDerivMetric)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}

/-- **The conjugate heat rate along a Ricci flow.** At a time `t` in the interior of `J`, the
right side `-Δ u - (1/2) tr(∂_t g) u` of the conjugate heat equation is `-(Δ u - R u)`. -/
theorem IsRicciFlowOn.conjugateHeatRate_eq (h : IsRicciFlowOn g J) {t : ℝ} (ht : t ∈ interior J)
    (u : M → ℝ) (x : M) :
    -sliceLaplacian g t u x - (1 / 2) * traceTimeDerivMetric I g t x * u x =
      -(sliceLaplacian g t u x - metricScalarAt (g t) x * u x) := by
  rw [h.traceTimeDerivMetric_eq ht x]
  ring

/-- **Along a Ricci flow the conjugate heat equation is Bamler's `□* v = 0`.** If `g` is a smooth
Ricci flow on `J ⊇ (c, d)`, then `v` is a classical solution of the conjugate heat equation on
`[c, d]` iff it has the same regularity (joint smoothness at open times, joint continuity on the
closed slab, smooth slices) and `-∂_t v = Δ_{g_t} v - R_{g_t} v` at every open time. -/
theorem IsRicciFlowOn.isConjugateHeatOn_iff (h : IsRicciFlowOn g J) {c d : ℝ}
    (hcd : Ioo c d ⊆ J) {v : ℝ → M → ℝ} :
    IsConjugateHeatOn g c d v ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => v q.1 q.2) (Ioo c d ×ˢ univ) ∧
        ContinuousOn (fun q : ℝ × M => v q.1 q.2) (Icc c d ×ˢ univ) ∧
        (∀ t ∈ Icc c d, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v t)) ∧
        ∀ t ∈ Ioo c d, ∀ x, HasDerivAt (fun r => v r x)
          (-(sliceLaplacian g t (v t) x - metricScalarAt (g t) x * v t x)) t := by
  have hint : ∀ t ∈ Ioo c d, t ∈ interior J := fun t ht => interior_maximal hcd isOpen_Ioo ht
  constructor
  · rintro ⟨hjs, hjc, hss, heq⟩
    exact ⟨hjs, hjc, hss, fun t ht x =>
      h.conjugateHeatRate_eq (hint t ht) (v t) x ▸ heq t ht x⟩
  · rintro ⟨hjs, hjc, hss, heq⟩
    exact ⟨hjs, hjc, hss, fun t ht x =>
      (h.conjugateHeatRate_eq (hint t ht) (v t) x).symm ▸ heq t ht x⟩

end RicciFlow.Geometry
