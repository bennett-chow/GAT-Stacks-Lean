import IndexTheory.Index.S03C0MaxPoint
import IndexTheory.Index.MaxPointCore

/-!
# The maximum-point input (N1, A2a), proved

`maxPointInput` discharges Pro's named input `S03C0.MaxPointInput C g q` on every manifold
without boundary, and `allMaxPointInput` discharges `S03C0.AllMaxPointInput` (closed simply
connected smooth 4-manifolds). The analysis is `MaxPointCore.maxPoint_re_inner_nonneg`.
Boundarylessness is necessary: at a boundary maximum the inequality can fail.
-/

noncomputable section

namespace IndexTheory.Analysis.MaxPoint
open IndexTheory.Index IndexTheory.Index.Spin4
open scoped Manifold ContDiff

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- **The maximum-point input** `S03C0.MaxPointInput` holds on every manifold without boundary. -/
theorem maxPointInput {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {ι : Type*} (C : SpinCCocycle4 I M ι)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x) : S03C0.MaxPointInput C g q :=
  fun A R s x₀ hmax => maxPoint_re_inner_nonneg A g q R s x₀ hmax

/-- **`S03C0.AllMaxPointInput`**: the maximum-point input on every closed simply connected smooth
4-manifold, for every metric, spin-c cocycle and coframe. -/
theorem allMaxPointInput : S03C0.AllMaxPointInput := by
  intro X _ _ _ _ _ _ g ι C q
  exact maxPointInput C g q

end IndexTheory.Analysis.MaxPoint
