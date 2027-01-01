/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic

/-!
# Super Ricci flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7:
a family `(g_t)_{t ∈ I}` is a *super Ricci flow* if `∂_t g_t ≥ -2 Ric_{g_t}`.

`IsSuperRicciFlowOn g J` states this as an inequality of quadratic forms: for every time
`t ∈ J`, point `x` and tangent vector `v`, the function `r ↦ g_r(v, v)` has a derivative within
`J` at `t`, and that derivative is at least `-2 Ric_{g_t}(v, v)`, where `Ric` is the pinned
DifferentialGeometry `ricciTensor`. The existence of the derivative is part of the predicate,
so no junk value of `derivWithin` is ever compared. Smoothness of the family is a separate
hypothesis wherever it is needed.

Main results:
- `isSuperRicciFlowOn_of_hasDerivWithinAt_eq`: Ricci flows `∂_t g = -2 Ric` are super Ricci
  flows;
- `isSuperRicciFlowOn_const_iff`: a constant family on a set with unique derivatives
  (for instance a nontrivial interval) is a super Ricci flow exactly when `Ric ≥ 0`;
- `IsSuperRicciFlowOn.mono`: restriction to smaller time sets.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Nonnegative Ricci curvature: `Ric_g(v, v) ≥ 0` for every tangent vector. -/
def RicciNonneg (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), 0 ≤ ricciTensor (I := I) g x v v

/-- **Super Ricci flow** on a set of times `J`: `∂_t g_t ≥ -2 Ric_{g_t}` as quadratic forms,
with the time derivative of `r ↦ g_r(v, v)` taken within `J` and required to exist. -/
def IsSuperRicciFlowOn (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∀ (x : M) (v : TangentSpace I x), ∃ q : ℝ,
    HasDerivWithinAt (fun r => (g r).inner x v v) q J t ∧
      -2 * ricciTensor (I := I) (g t) x v v ≤ q

/-- A super Ricci flow restricts to any smaller set of times. -/
theorem IsSuperRicciFlowOn.mono {g : ℝ → SmoothRiemannianMetric I M} {J J' : Set ℝ}
    (h : IsSuperRicciFlowOn g J) (hJ : J' ⊆ J) : IsSuperRicciFlowOn g J' := by
  intro t ht x v
  obtain ⟨q, hq, hle⟩ := h t (hJ ht) x v
  exact ⟨q, hq.mono hJ, hle⟩

/-- A solution of the Ricci flow equation `∂_t g = -2 Ric` (as quadratic forms, within `J`) is a
super Ricci flow. -/
theorem isSuperRicciFlowOn_of_hasDerivWithinAt_eq {g : ℝ → SmoothRiemannianMetric I M}
    {J : Set ℝ}
    (h : ∀ t ∈ J, ∀ (x : M) (v : TangentSpace I x),
      HasDerivWithinAt (fun r => (g r).inner x v v) (-2 * ricciTensor (I := I) (g t) x v v) J t) :
    IsSuperRicciFlowOn g J :=
  fun t ht x v => ⟨_, h t ht x v, le_rfl⟩

/-- A metric with nonnegative Ricci curvature is a static super Ricci flow on any set of times. -/
theorem isSuperRicciFlowOn_const_of_ricciNonneg {g : SmoothRiemannianMetric I M}
    (hg : RicciNonneg g) (J : Set ℝ) : IsSuperRicciFlowOn (fun _ => g) J := by
  intro t _ x v
  refine ⟨0, hasDerivWithinAt_const _ _ _, ?_⟩
  linarith [hg x v]

/-- A static super Ricci flow at a time where derivatives within `J` are unique has nonnegative
Ricci curvature. -/
theorem ricciNonneg_of_isSuperRicciFlowOn_const {g : SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : IsSuperRicciFlowOn (fun _ => g) J) {t : ℝ} (ht : t ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J t) : RicciNonneg g := by
  intro x v
  obtain ⟨q, hq, hle⟩ := h t ht x v
  have hq0 : q = 0 := hJ.eq_deriv _ hq (hasDerivWithinAt_const _ _ _)
  linarith

/-- **Static super Ricci flows.** On a set of times with unique derivatives at some member (for
instance any interval with nonempty interior), a constant family is a super Ricci flow exactly
when its metric has nonnegative Ricci curvature. -/
theorem isSuperRicciFlowOn_const_iff {g : SmoothRiemannianMetric I M} {J : Set ℝ} {t : ℝ}
    (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t) :
    IsSuperRicciFlowOn (fun _ => g) J ↔ RicciNonneg g :=
  ⟨fun h => ricciNonneg_of_isSuperRicciFlowOn_const h ht hJ,
    fun hg => isSuperRicciFlowOn_const_of_ricciNonneg hg J⟩

end RicciFlow.Geometry

end
