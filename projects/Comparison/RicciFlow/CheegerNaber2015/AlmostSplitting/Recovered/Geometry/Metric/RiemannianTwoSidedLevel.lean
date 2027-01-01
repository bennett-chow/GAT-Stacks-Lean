/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianDistanceLevel

/-! Nearby level points of an approximate signed distance coordinate. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- If a continuous function approximates distance coordinates in both
orientations, every nearby scalar level has an actual point at controlled
distance. The statement includes the zero level and either sign of f(x)-a. -/
theorem exists_riemannian_level_point_of_two_distance_approximations
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (x qMinus qPlus : M) {f : M → ℝ} {a cMinus cPlus ν : ℝ} (hν : 0 ≤ ν)
    (hroomMinus : |f x - a| + 2 * ν ≤ (riemannianEDistOf g x qMinus).toReal)
    (hroomPlus : |f x - a| + 2 * ν ≤ (riemannianEDistOf g x qPlus).toReal)
    (hf : ContinuousOn f (riemannianClosedBallOf g x (|f x - a| + 2 * ν)))
    (hcloseMinus : ∀ y ∈ riemannianClosedBallOf g x (|f x - a| + 2 * ν),
      |f y - ((riemannianEDistOf g qMinus y).toReal - cMinus)| ≤ ν)
    (hclosePlus : ∀ y ∈ riemannianClosedBallOf g x (|f x - a| + 2 * ν),
      |-f y - ((riemannianEDistOf g qPlus y).toReal - cPlus)| ≤ ν) :
    ∃ y : M, f y = a ∧ (riemannianEDistOf g x y).toReal ≤ |f x - a| + 2 * ν := by
  rcases le_total a (f x) with hax | hxa
  · have habs : |f x - a| = f x - a := abs_of_nonneg (sub_nonneg.mpr hax)
    rw [habs] at hroomMinus hf hcloseMinus ⊢
    obtain ⟨y, hy, hdist, _⟩ := exists_riemannian_level_point_of_close_distance
      g hg x qMinus hν hax hroomMinus hf hcloseMinus
    exact ⟨y, hy, hdist⟩
  · have habs : |f x - a| = a - f x := by rw [abs_of_nonpos (sub_nonpos.mpr hxa)]; ring
    have hsign : -f x - -a = a - f x := by ring
    have hroom : -f x - -a + 2 * ν ≤ (riemannianEDistOf g x qPlus).toReal := by
      simpa only [hsign, habs] using hroomPlus
    have hf' : ContinuousOn (fun y => -f y)
        (riemannianClosedBallOf g x (-f x - -a + 2 * ν)) := by
      rw [hsign, ← habs]
      exact hf.neg
    have hc : ∀ y ∈ riemannianClosedBallOf g x (-f x - -a + 2 * ν),
        |-f y - ((riemannianEDistOf g qPlus y).toReal - cPlus)| ≤ ν := by
      simpa only [hsign, habs] using hclosePlus
    obtain ⟨y, hy, hdist, _⟩ := exists_riemannian_level_point_of_close_distance
      g hg x qPlus (f := fun y => -f y) (a := -a) hν (neg_le_neg hxa) hroom hf' hc
    refine ⟨y, neg_injective hy, ?_⟩
    simpa only [hsign, habs] using hdist
end DifferentialGeometry
