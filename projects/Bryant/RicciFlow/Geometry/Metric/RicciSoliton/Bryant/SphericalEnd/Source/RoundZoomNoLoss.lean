/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FineBallSurvival
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasuredRoundZoom
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundZoomGrid
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.StrictConvexBetween

/-! # An explicit heat-mass condition for the entire Euclidean infinitesimal slice -/
noncomputable section
open Set Filter Topology Metric MeasureTheory Function
open scoped ENNReal Topology
namespace BryantBlueprint.SphericalEnd

/-- Magnified round slices whose distinguished probability laws converge weakly
have the whole Euclidean four-space as measured metric support if, on each
bounded region, their fixed positive-radius balls carry uniformly positive
mass. The radius in the mass estimate may be arbitrarily small relative to
the distance from the basepoint. -/
theorem nonempty_euclidean_isometry_of_fine_ball_mass
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    {Y Z : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (s : ℕ → Iio (0 : ℝ)) (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => k n * sliceRadius (s n)) atTop atTop)
    (φ : ∀ n, X n → RoundCylinder) (hsur : ∀ n, Surjective (φ n))
    (hφ : ∀ n x y, dist x y = k n * roundCylinderLength (s n) (φ n x) (φ n y))
    (g : ∀ n, X n → Z) (hg : ∀ n, Isometry (g n)) (hm : ∀ n, Measurable (g n))
    (e : Y → Z) (he : Isometry e) (ν : ∀ n, ProbabilityMeasure (X n)) (μ : ProbabilityMeasure Y)
    (hfull : (μ : Measure Y).support = univ)
    (hlim : Tendsto (fun n => (ν n).map (g n)) atTop (𝓝 (μ.map e)))
    (b : Y) (o : ∀ n, X n) (ho : Tendsto (fun n => g n (o n)) atTop (𝓝 (e b)))
    (hball : ∀ (r : ℝ), 0 < r → ∀ D : ℝ, ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, ∀ x : X n, dist (o n) x ≤ D → c ≤ (ν n : Measure (X n)) (ball x r)) :
    Nonempty (Y ≃ᵢ Euc 4) := by
  classical
  obtain ⟨j, hj, _⟩ := exists_isometry_of_weak_roundZoom_limit
    s k hk hr φ hφ g hg hm e he ν μ hfull hlim
  let : ProperSpace Y := ⟨fun y r => hj.isEmbedding.isCompact_iff.mpr
    ((isCompact_closedBall (j y) r).of_isClosed_subset
      (hj.isClosedEmbedding.isClosedMap _ isClosed_closedBall)
      (by rintro _ ⟨z, hz, rfl⟩; simpa only [mem_closedBall, hj.dist_eq] using hz))⟩
  obtain ⟨a, ha₀, hbound, ha⟩ := exists_roundZoom_grid s k hk hr φ hsur hφ o
  have hmass (v : Euc 4) (r : ℝ) (hr : 0 < r) : ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, c ≤ ((ν n).map (g n) : Measure Z) (ball (g n (a n v)) r) := by
    obtain ⟨c, hc, hn⟩ := hball r hr ((Real.pi+1)*‖v‖)
    refine ⟨c, hc, hn.mono fun n hh => ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hm n) measurableSet_ball]
    have heq : g n ⁻¹' ball (g n (a n v)) r = ball (a n v) r := by
      ext z
      simp only [mem_preimage, mem_ball, (hg n).dist_eq]
    rw [heq]
    exact hh _ (hbound n v)
  choose q hq using fun v => exists_near_limit_points_of_fine_ball_mass μ e he.continuous.measurable
    (fun n => (ν n).map (g n)) hlim (fun n => g n (a n v)) (hmass v)
  let f (n : ℕ) (v : Euc 4) := if v = 0 then b else q v n
  have hfit (v : Euc 4) : Tendsto (fun n => dist (g n (a n v)) (e (f n v))) atTop (𝓝 0) := by
    by_cases hv : v = 0
    · subst v
      simpa [f, ha₀] using tendsto_iff_dist_tendsto_zero.mp ho
    · simpa [f, hv] using hq v
  have hdist (v w : Euc 4) : Tendsto (fun n => dist (f n v) (f n w)) atTop (𝓝 (dist v w)) := by
    apply (ha v w).congr_dist
    have hdiff (n : ℕ) : dist (dist (a n v) (a n w)) (dist (f n v) (f n w)) ≤
        dist (g n (a n v)) (e (f n v)) + dist (g n (a n w)) (e (f n w)) := by
      simpa only [(hg n).dist_eq, he.dist_eq] using
        dist_dist_dist_le (g n (a n v)) (g n (a n w)) (e (f n v)) (e (f n w))
    exact squeeze_zero (fun _ => dist_nonneg) hdiff
      (by simpa only [add_zero] using (hfit v).add (hfit w))
  obtain ⟨l, hl⟩ := exists_isometry_of_approximants f 0 b (by intro n; simp [f]) hdist
  let hjl : Euc 4 ≃ᵃⁱ[ℝ] Euc 4 :=
    (hj.comp hl).affineIsometryOfStrictConvexSpace.toAffineIsometryEquiv rfl
  have hsurj : Surjective j := fun v => by
    obtain ⟨w, hw⟩ := hjl.surjective v
    refine ⟨l w, ?_⟩
    simpa only [hjl, AffineIsometry.toAffineIsometryEquiv_apply,
      Isometry.affineIsometryOfStrictConvexSpace_apply, comp_apply] using hw
  exact ⟨⟨Equiv.ofBijective j ⟨hj.injective, hsurj⟩, hj⟩⟩

end BryantBlueprint.SphericalEnd
