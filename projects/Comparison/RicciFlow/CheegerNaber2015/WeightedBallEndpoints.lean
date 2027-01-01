/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.RiemannianBallVolume
import RicciFlow.MeasureTheory.VariationSingularScaleBall
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Weighted variation at both endpoints

For the singular scale in Cheeger--Naber Definition 1.30, weighted Riemannian
volume has no mass on the boundary of a positive-radius ball. Continuity of
the density on the open observation domain suffices for local finiteness.
-/

noncomputable section

open Set Filter Metric Manifold Bundle MeasureTheory
open scoped ENNReal Topology ContDiff Manifold

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {J : Type*}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- If the singular scale is below the cap, every positive radius from that
scale through the cap satisfies the variation estimate for continuous weights
against the actual Riemannian volume. -/
theorem variation_bound_riemannianBall_of_singularScale
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (x : M)
    (V : J → Measure M) (f : J → M → ℝ) (δ : ℝ) {R r : ℝ}
    (hf : ∀ j, ContinuousOn (f j) (riemannianBallOf g x R))
    (hr : 0 < r) (hrR : r ≤ R) :
    let μ := riemannianVolumeMeasure I M g
    let W := fun j => μ.withDensity (fun y => ENNReal.ofReal (f j y))
    let s := variationSingularScale (riemannianBallOf g x) V W δ R
    s ≤ r → s < R → ∀ j,
      ENNReal.ofReal (r ^ 2) * V j (riemannianBallOf g x r) ≤
        ENNReal.ofReal δ * ∫⁻ y in riemannianBallOf g x r, ENNReal.ofReal (f j y) ∂μ := by
  intro μ W s hs hcap j
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have he (a b : M) : edist a b = riemannianEDistOf g a b :=
    IsRiemannianManifold.out (I := I) a b
  have hb : riemannianBallOf g x = ball x := by
    funext s
    ext y
    change riemannianEDistOf g x y < ENNReal.ofReal s ↔ dist y x < s
    rw [← he, edist_dist, dist_comm x y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  change variationSingularScale (riemannianBallOf g x) V W δ R ≤ r at hs
  change variationSingularScale (riemannianBallOf g x) V W δ R < R at hcap
  rw [hb] at hs hcap hf ⊢
  change _ ≤ ENNReal.ofReal δ * ∫⁻ y in ball x r, ENNReal.ofReal (f j y) ∂μ
  rw [← withDensity_apply _ isOpen_ball.measurableSet]
  change _ ≤ ENNReal.ofReal δ * W j (ball x r)
  have hR := hr.le.trans hrR
  rcases hrR.eq_or_lt with rfl | hlt
  · exact variation_bound_ball_at_cap_of_singularScale_lt x V W δ hR hcap j
  apply variation_bound_ball_of_singularScale_le x V W δ hR hs hlt j
  · obtain ⟨t, hrt, htR⟩ := exists_between hlt
    use t, hrt
    let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
    let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    have hi : IntegrableOn (f j) (closedBall x t) μ :=
      ((hf j).mono (closedBall_subset_ball htR)).integrableOn_compact (isCompact_closedBall x t)
    exact (withDensity_apply _ isOpen_ball.measurableSet).trans_ne
      (hi.mono_set ball_subset_closedBall).lintegral_lt_top.ne
  · apply withDensity_absolutelyContinuous
    have hclosed : riemannianClosedBallOf g x r = closedBall x r := by
      ext y
      change riemannianEDistOf g x y ≤ ENNReal.ofReal r ↔ dist y x ≤ r
      rw [← he, edist_dist, dist_comm x y, ENNReal.ofReal_le_ofReal_iff hr.le]
    have hnull := riemannianVolumeMeasure_closedBall_sdiff_ball g hg x hr
    rwa [hb, hclosed, closedBall_sdiff_ball] at hnull

end DifferentialGeometry
