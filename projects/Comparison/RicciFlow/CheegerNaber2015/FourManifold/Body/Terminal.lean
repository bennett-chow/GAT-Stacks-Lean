/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.SmallVolumes
import RicciFlow.CheegerNaber2015.FourManifold.Body.LastIndex

/-! Existence of a terminal center for the original logarithmic volume ratio in (8.61). -/
noncomputable section
open Set Metric Filter Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- A positive volume threshold at a dyadic index gives an original terminal center with
controlled displacement, a largest index at that center, and the strict uniform drop (8.61)
at every point of its doubled ball. -/
theorem exists_terminal_center_of_positive_volume_threshold {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) {δ θ : ℝ} (hδ : 0 ≤ δ) (hθ : 0 < θ)
    (hR : RicciBoundedBelow g (-3 * δ)) (j : ℕ)
    (hp : θ ≤ logVolumeRatio g δ p (dyadicRadius j / 4)) :
    ∃ (x : M) (β : ℕ), j ≤ β ∧
      (riemannianEDistOf g x p).toReal ≤ 4 * (dyadicRadius j - dyadicRadius β) ∧
      IsGreatest {l : ℕ | θ ≤ logVolumeRatio g δ x (dyadicRadius l / 4)} β ∧
      ∀ y ∈ riemannianBallOf g x (2 * dyadicRadius β),
        logVolumeRatio g δ y (dyadicRadius β / 8) < θ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  obtain ⟨B,hB⟩ := exists_last_dyadic_volume_index_on_compact g hg hδ hθ hR
    (isCompact_closedBall p (4 * dyadicRadius j))
  let P (x : M) (i : ℕ) := θ ≤ logVolumeRatio g δ x (dyadicRadius i/4)
  obtain ⟨x,β,hj,_,hx,hh,hmax,hstop⟩ := exists_last_index_near P p j B hp (by
    intro x hx k hk
    by_contra! hb
    exact (not_le_of_gt (hB x hx k hb.le)) hk)
  refine ⟨x,β,hj,hx,⟨hh,fun l hl => le_of_not_gt fun h => hmax l h hl⟩,?_⟩
  intro y hy
  have hdist : dist y x ≤ 2 * dyadicRadius β := by
    change riemannianEDistOf g x y < ENNReal.ofReal _ at hy
    rw [riemannianEDistOf_comm] at hy
    exact (ENNReal.toReal_lt_of_lt_ofReal hy).le
  have h := lt_of_not_ge (hstop y (mem_closedBall.mpr hdist))
  have he : dyadicRadius (β+1) / 4 = dyadicRadius β / 8 := by
    simp only [dyadicRadius,pow_succ]; ring
  rwa [← he]

end DifferentialGeometry.FourManifold
