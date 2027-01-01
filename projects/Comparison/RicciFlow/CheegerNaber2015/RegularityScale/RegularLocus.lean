/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import RicciFlow.CheegerNaber2015.HarmonicRadius.Chart

/-!
# Metric-limit scales on the Riemannian regular locus

The regular set and its smooth metric are supplied by the geometric limit
under consideration. The curvature scale uses ambient metric balls contained
in that locus. Harmonic charts take values in the regular locus. Both radii
vanish at singular points.
-/

noncomputable section
open Set Filter
open scoped ENNReal Topology Manifold ContDiff
namespace DifferentialGeometry
namespace RegularityScale

variable {n : ℕ} {X : Type*} [MetricSpace X] (R : Set X)
    [ChartedSpace (HarmonicRadius.Coordinates n) R] [IsManifold (𝓡 n) ∞ R]

open Classical in
private def curvatureOn (g : SmoothRiemannianMetric (𝓡 n) R) (x : X) : ℝ :=
  if h : x ∈ R then riemannCurvatureNorm g ⟨x, h⟩ else 0

private theorem curvatureOn_nonneg (g : SmoothRiemannianMetric (𝓡 n) R) (x : X) :
    0 ≤ curvatureOn R g x := by
  unfold curvatureOn
  split
  · exact riemannCurvatureNorm_nonneg _ _
  · exact le_rfl

/-- Curvature radius of an ambient point with a specified smooth regular locus. -/
def onRegularLocus (g : SmoothRiemannianMetric (𝓡 n) R) : X → ℝ :=
  cappedRadius edist R (curvatureOn R g)

theorem lipschitzWith_onRegularLocus (g : SmoothRiemannianMetric (𝓡 n) R) :
    LipschitzWith 1 (onRegularLocus R g) :=
  lipschitzWith_cappedRadius R _ (curvatureOn_nonneg R g)

theorem onRegularLocus_eq_zero_of_notMem (g : SmoothRiemannianMetric (𝓡 n) R)
    {x : X} (hx : x ∉ R) : onRegularLocus R g x = 0 :=
  cappedRadius_eq_zero_of_notMem (curvatureOn_nonneg R g) (edist_self _) hx

theorem onRegularLocus_pos_of_mem (hR : IsOpen R)
    (g : SmoothRiemannianMetric (𝓡 n) R) {x : X} (hx : x ∈ R) :
    0 < onRegularLocus R g x := by
  let x' : R := ⟨x, hx⟩
  let C := riemannCurvatureNorm g x' + 1
  let V := {y : R | riemannCurvatureNorm g y < C}
  have hV : IsOpen V := isOpen_lt (continuous_riemannCurvatureNorm g) continuous_const
  have hxV : x ∈ ((↑) : R → X) '' V := ⟨x', by dsimp [V, C]; linarith, rfl⟩
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp ((hR.isOpenMap_subtype_val V hV).mem_nhds hxV)
  apply cappedRadius_pos_of_locally_bounded hb (C := C)
    (by dsimp [C]; linarith [riemannCurvatureNorm_nonneg g x'])
  intro y hy
  have hym : y ∈ Metric.ball x b := by
    rw [Metric.mem_ball, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hb).mp (by simpa [edist_dist] using hy)
  obtain ⟨y', hy'V, rfl⟩ := hbV hym
  exact ⟨y'.property, by simpa [curvatureOn, y'.property] using (le_of_lt hy'V)⟩

theorem onRegularLocus_eq_zero_iff (hR : IsOpen R)
    (g : SmoothRiemannianMetric (𝓡 n) R) (x : X) :
    onRegularLocus R g x = 0 ↔ x ∉ R :=
  ⟨fun h hx => (onRegularLocus_pos_of_mem R hR g hx).ne' h, onRegularLocus_eq_zero_of_notMem R g⟩

end RegularityScale
namespace HarmonicRadius

variable {n : ℕ} {X : Type*} [TopologicalSpace X] (R : Set X)
    [ChartedSpace (Coordinates n) R] [IsManifold (𝓡 n) ∞ R]

open Classical in
/-- Harmonic radius on the regular locus, extended by zero on its complement. -/
def onRegularLocus (g : SmoothRiemannianMetric (𝓡 n) R) (x : X) : ℝ≥0∞ :=
  if h : x ∈ R then harmonicRadius g ⟨x, h⟩ else 0

theorem onRegularLocus_eq_of_mem (g : SmoothRiemannianMetric (𝓡 n) R)
    {x : X} (hx : x ∈ R) : onRegularLocus R g x = harmonicRadius g ⟨x, hx⟩ := by
  simp [onRegularLocus, hx]

theorem onRegularLocus_eq_zero_of_notMem (g : SmoothRiemannianMetric (𝓡 n) R)
    {x : X} (hx : x ∉ R) : onRegularLocus R g x = 0 := by
  simp [onRegularLocus, hx]

end HarmonicRadius
end DifferentialGeometry
