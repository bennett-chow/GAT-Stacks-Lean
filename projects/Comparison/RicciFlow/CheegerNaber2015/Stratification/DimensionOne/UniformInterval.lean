/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.DimensionOne.LineCover
import RicciFlow.CheegerNaber2015.Stratification.DimensionOne.Submetry

/-! A positive unit-ball volume gives uniformly sized exact interval charts at every center. -/

noncomputable section
open Set Metric Function MeasureTheory Manifold
open scoped ENNReal NNReal ContDiff Manifold
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₁ M] [IsManifold (𝓡 1) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 1) M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every closed ball of sufficiently small radius in a complete connected one-manifold is
an isometric real interval. The radius is uniform everywhere and uses only the given
volume lower bound at one point. -/
theorem exists_interval_isometry_of_volume (g : SmoothRiemannianMetric (𝓡 1) M)
    (hg : RiemannianMetricComplete g) (hRic : RicciBoundedBelow g 0) (p : M) {v : ℝ}
    (hvol : v ≤ (riemannianVolumeMeasure (𝓡 1) M g).real (riemannianBallOf g p 1))
    (x : M) {r : ℝ} (hr : 0 ≤ r) (hrv : 4 * r < v / euclideanUnitBallVolume 1) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 1) M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    ∃ (a : ℝ) (e : closedBall a r ≃ᵢ closedBall x r), (e ⟨a, mem_closedBall_self hr⟩).val = x := by
  let : NeZero (Module.finrank ℝ E₁) := ⟨by simp⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 1) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let unitVolume := euclideanUnitBallVolume 1
  have hunitVolume : 0 < unitVolume := euclideanUnitBallVolume_pos _
  obtain ⟨F, hsur, hball, hp⟩ := exists_metric_line_cover_of_complete g hg p
  have hsep (u w : ℝ) (he : F u = F w) (hne : u ≠ w) : v / unitVolume ≤ dist u w := by
    let d := dist u w
    have hd : 0 < d := dist_pos.mpr hne
    have hper : Periodic F d := by
      have H := hp u w he hne
      change Periodic F |u-w|
      rcases le_total u w with huw | hwu
      · rwa [abs_of_nonpos (sub_nonpos.mpr huw), neg_sub]
      · rw [abs_of_nonneg (sub_nonneg.mpr hwu), ← neg_sub w u]
        exact H.neg
    have hsub : riemannianBallOf g p 1 ⊆ ball (F 0) d := by
      intro y _
      obtain ⟨s, rfl⟩ := hsur y
      obtain ⟨z, hz, hF⟩ := hper.exists_mem_Ico₀ hd s
      rw [← hball 0 d hd, hF]
      refine ⟨z, ?_, rfl⟩
      simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1] using hz.2
    have H := (riemannianBallOf_volume_model_comparison g hg 0
      (by simpa using hRic) (F 0) hd le_rfl (by norm_num)).2
    have hb : riemannianBallOf g (F 0) d = ball (F 0) d := by
      ext z; change edist (F 0) z < ENNReal.ofReal d ↔ dist z (F 0) < d
      rw [edist_comm, edist_lt_ofReal]
    rw [hb, finrank_euclideanSpace_fin, modelVolume_zero 1 d le_rfl, pow_one] at H
    have hU := hvol.trans ((measureReal_mono hsub (H.trans_lt ENNReal.ofReal_lt_top).ne).trans
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top H))
    rw [ENNReal.toReal_ofReal (mul_nonneg hunitVolume.le hd.le)] at hU
    exact (div_le_iff₀ hunitVolume).mpr (hU.trans_eq (mul_comm _ _))
  obtain ⟨a, rfl⟩ := hsur x
  obtain ⟨e, h⟩ := exists_closedBall_isometry_of_separated_lifts F hball hr hrv hsep a
  exact ⟨a, e, h⟩

end DifferentialGeometry
