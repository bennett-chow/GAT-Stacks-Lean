import IndexTheory.Index.PositiveMetricCoframe
import IndexTheory.Index.NormalMetricCoframe

/-!
# Positive normal metric coframes for the same supplied orientation

Normality at a point and positivity on a neighborhood can be achieved together.
Start with the prescribed positive metric coframe, extend normally, then shrink
using continuity of its orientation. This supplies the oriented moving frame
needed by the chiral local heat calculation without changing the supplied
manifold orientation or assuming a global frame.
-/

namespace IndexTheory.Index
noncomputable section
open Bundle Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- A prescribed positive coframe extends to a positive smooth local metric
coframe normal for the actual Levi-Civita connection at the chosen point. -/
theorem exists_local_positive_normal_metricCoframe_prescribed
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : SmoothRiemannianMetric I M) (o : SmoothOrientation I M)
    (x : M) (q₀ : MetricTangentCoframe g x)
    (hpos : (metricCoframeBasis b.toBasis g q₀).orientation = o.val x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      q x = q₀ ∧
      (∀ u : E, ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U) ∧
      (∀ y ∈ U, (metricCoframeBasis b.toBasis g (q y)).orientation = o.val y) ∧
      ∀ u : E, (LeviCivita g) (fun y => ((q y).toContinuousLinearEquiv g).symm u) x = 0 := by
  obtain ⟨V, hV, hxV, q, hqx, hq, hnormal⟩ := exists_local_normal_metricCoframe g x q₀
  have hpos' : (metricCoframeBasis b.toBasis g (q x)).orientation = o.val x := by
    rw [hqx]
    exact hpos
  obtain ⟨U, hU, hxU, hUV, hpositive⟩ :=
    exists_open_metricCoframe_orientation_eq b g o q x hV hxV hq hpos'
  exact ⟨U, hU, hxU, q, hqx, fun u => (hq u).mono hUV, hpositive, hnormal⟩

/-- The original metric and smooth orientation supply a positive normal local
coframe at every point in positive dimension, with no auxiliary frame premise. -/
theorem exists_local_positive_normal_metricCoframe
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (hn : 0 < Module.finrank ℝ E)
    (g : SmoothRiemannianMetric I M) (o : SmoothOrientation I M) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ q : ∀ y, MetricTangentCoframe g y,
      (∀ u : E, ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U) ∧
      (∀ y ∈ U, (metricCoframeBasis b.toBasis g (q y)).orientation = o.val y) ∧
      ∀ u : E, (LeviCivita g) (fun y => ((q y).toContinuousLinearEquiv g).symm u) x = 0 := by
  let : Nonempty (Fin (Module.finrank ℝ E)) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨U, hU, hx, q, _, hq, hpos, hnormal⟩ :=
    exists_local_positive_normal_metricCoframe_prescribed b g o x
      (positiveMetricTangentCoframe b g x (o.val x))
      (positiveMetricTangentCoframe_orientation b g x (o.val x))
  exact ⟨U, hU, hx, q, hq, hpos, hnormal⟩

end
end IndexTheory.Index
