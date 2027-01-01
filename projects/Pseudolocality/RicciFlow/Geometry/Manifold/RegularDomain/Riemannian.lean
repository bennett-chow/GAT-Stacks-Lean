/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.RegularDomain.CompactSublevel
import DifferentialGeometry.Topology.Manifold.RegularDomain
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

/-! # Actual compact Riemannian domains containing a prescribed test support -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A compact test support has an actual compact smooth domain with boundary
inside the open region. The returned metric is the ambient pullback by the same
inclusion, whose differential is bijective even at boundary points. -/
theorem exists_compact_riemannian_domain
    (g : SmoothRiemannianMetric I M) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ m : ℕ, Module.finrank ℝ E = m + 1 ∧ ∃ D : Set M, IsCompact D ∧ D ⊆ U ∧ K ⊆ interior D ∧
      ∃ charts : ChartedSpace (EuclideanHalfSpace (m + 1)) D,
      letI := charts
      ∃ smooth : IsManifold (modelWithCornersEuclideanHalfSpace (m + 1)) ∞ D,
      letI := smooth
      ContMDiff (modelWithCornersEuclideanHalfSpace (m + 1)) I ∞ (Subtype.val : D → M) ∧
      (∀ x : D, Function.Bijective
        (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I (Subtype.val : D → M) x)) ∧
      (∀ x : D, (modelWithCornersEuclideanHalfSpace (m + 1)).IsInteriorPoint x ↔
        x.val ∈ interior D) ∧
      ∃ gD : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace (m + 1)) D,
      ∀ (x : D) (v w : TangentSpace (modelWithCornersEuclideanHalfSpace (m + 1)) x),
        gD.inner x v w = g.inner x.val
          (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I (Subtype.val : D → M) x v)
          (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I (Subtype.val : D → M) x w) := by
  obtain ⟨f, a, hf, _, _, hKf, hc, hDU, hreg⟩ :=
    exists_compact_regular_sublevel (I := I) hK hU hKU
  have hr : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x := hreg
  have hKi : K ⊆ interior ({x : M | f x ≤ a}) := hKf.trans
    (interior_maximal (fun x hx => (show f x ≤ a from le_of_lt hx))
      (isOpen_lt hf.continuous continuous_const))
  obtain ⟨m, hdim, charts, smooth, hi, hb, hboundary⟩ :=
    exists_isManifold_sublevel f a hf hr
  let : ChartedSpace (EuclideanHalfSpace (m + 1)) ({x : M | f x ≤ a}) := charts
  let : IsManifold (modelWithCornersEuclideanHalfSpace (m + 1)) ∞ ({x : M | f x ≤ a}) := smooth
  refine ⟨m, hdim, ({x : M | f x ≤ a}), hc, hDU, hKi, charts, smooth, hi, hb, ?_,
    g.pullback (Subtype.val : ({x : M | f x ≤ a}) → M) hi (fun x => (hb x).1), ?_⟩
  · intro x
    have hp : (modelWithCornersEuclideanHalfSpace (m + 1)).IsInteriorPoint
        (x : SublevelSpace f a) ↔ f x.val < a := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact (not_congr (hboundary x)).trans
        ⟨fun hx => lt_of_le_of_ne x.property hx, ne_of_lt⟩
    exact hp.trans (by rw [interior_sublevel_eq_lt_sublevel f a hf hr]; rfl)
  · intro x v w
    rfl
end RicciFlow.Geometry.Manifold
