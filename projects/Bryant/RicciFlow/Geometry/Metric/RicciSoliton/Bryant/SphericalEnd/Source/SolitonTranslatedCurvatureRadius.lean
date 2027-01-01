/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedDistance
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Physical curvature radius on a translated parabolic tube -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SteadyTranslation
variable {E F H H' P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [T2Space P] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

/-- A common time buffer and a common curvature norm bound on the translated
source balls produce a positive original ambient radius independent of the
translation and of the reference time. The stage threshold may depend on the
translated label. Competitors leaving the chart are excluded by ball capture. -/
theorem uniform_original_radius_of_translated_curvature
    {D : ℕ → RealTimeInterval} (S : ∀ n, SolutionOn (I := J) (M := M) (D n))
    (g : ℝ → SmoothRiemannianMetric I P) (φ : ℕ → PartialDiffeomorph I J P M ∞)
    (T : Set ℝ) {ρ τ L C : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) (hL : 0 < L)
    (hc : ∀ t ∈ T, ∀ p, IsCompact (riemannianClosedBallOf (g t) p ρ))
    (hstage : ∀ p, ∀ᶠ n in atTop, ∀ t ∈ T,
      riemannianClosedBallOf (g t) p ρ ⊆ (φ n).source ∧
      (∀ z ∈ riemannianClosedBallOf (g t) p ρ, ∀ v : TangentSpace I z,
        let w := mfderiv I J (φ n) z v
        (g t).inner z v v ≤ L ^ 2 * ((S n).base.metric t).inner (φ n z) w w) ∧
      ∀ s ∈ (D n).carrier, |s-t| ≤ τ → ∀ z ∈ riemannianClosedBallOf (g t) p ρ,
        Real.sqrt (normSq0S ((S n).base.metric s) (φ n z) 4 ((S n).base.rm04 s (φ n z))) ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, ∀ᶠ n in atTop, ∀ t ∈ T,
      ENNReal.ofReal r ≤ curvatureRadius (S n) (φ n p) t := by
  let r := min ((|C|+1)⁻¹) (min (Real.sqrt τ) (ρ/L))
  have hC : 0 < |C|+1 := by positivity
  have hr : 0 < r := lt_min (inv_pos.mpr hC) (lt_min (Real.sqrt_pos.mpr hτ) (div_pos hρ hL))
  have h1 : |C|+1 ≤ r⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hr (min_le_left (|C|+1)⁻¹ (min (Real.sqrt τ) (ρ/L)))
  have hRm : C ≤ r⁻¹^2 := by nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg (r⁻¹-1)]
  have htime : r^2 ≤ τ := by
    have h : r ≤ Real.sqrt τ := (min_le_right _ _).trans (min_le_left (Real.sqrt τ) (ρ/L))
    exact ((sq_le_sq₀ hr.le (Real.sqrt_nonneg τ)).mpr h).trans_eq (Real.sq_sqrt hτ.le)
  have hsmall : r ≤ ρ/L := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,fun p => ?_⟩
  filter_upwards [hstage p] with n hn
  intro t ht
  obtain ⟨hsource,hmetric,hR⟩ := hn t ht
  have hcap := DifferentialGeometry.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
    (g t) ((S n).base.metric t) (φ n) p hρ hL (hc t ht p) hsource hmetric
  have had : IsCurvatureRadius (S n) (φ n p) t r := by
    refine ⟨hr, fun s hs hst y hy => ?_⟩
    obtain ⟨z,hz,rfl⟩ := hcap (hy.trans_le (ENNReal.ofReal_le_ofReal hsmall))
    exact (hR s hs (hst.trans htime) z hz).trans hRm
  exact had.le_radius

end BryantBlueprint.SteadyTranslation
