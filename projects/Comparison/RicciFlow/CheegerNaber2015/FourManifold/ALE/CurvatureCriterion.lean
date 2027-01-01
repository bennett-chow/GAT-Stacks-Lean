/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.BlowdownObservation
import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.RoundGroup
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.EuclideanCriterion
import RicciFlow.CheegerNaber2015.Stratification.CorrespondenceBalls

/-! Pointwise Einstein curvature from a large quotient-ball observation away from the origin. -/
noncomputable section
open Set Metric Manifold GromovHausdorff
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

private theorem ghDist_to_euclidean_twoBall (Q : RoundSphereQuotient.{0, 0} V 3) :
    letI := deckFintype Q
    letI := properSpace_euclideanOrbitSpace Q.ρ.range
    ∀ y : euclideanOrbitSpace Q.ρ.range, 8 * (Fintype.card Q.ρ.range : ℝ) ≤
      dist y (orbitProjection Q.ρ.range 0) → ghDistClosedBalls y (0 : V) 2 = 0 := by
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  intro y hy
  obtain ⟨z,rfl⟩ := orbitProjection_surjective Q.ρ.range y
  rw [dist_to_orbit_origin] at hy
  let o := orbitProjection Q.ρ.range z
  let e := closedBallOrbitIsometry Q.ρ.range (round_action_range_free Q) z 2 (by linarith)
  have he : ghDistClosedBalls o z 2 = 0 := by
    let : Nonempty (closedBall z (2:ℝ)) := ⟨⟨z,mem_closedBall_self (by norm_num)⟩⟩
    let : Nonempty (closedBall o (2:ℝ)) := ⟨⟨o,mem_closedBall_self (by norm_num)⟩⟩
    change dist (toGHSpace (closedBall o (2:ℝ))) (toGHSpace (closedBall z (2:ℝ))) = 0
    exact dist_eq_zero.mpr (toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e.symm⟩)
  have ht : ghDistClosedBalls z (0:V) 2 = 0 := by
    simpa using ghDistClosedBalls_isometry (IsometryEquiv.addRight (-z)) z 2
  have hle := ghDistClosedBalls_triangle o z (0:V) 2
  rw [he,ht,add_zero] at hle
  exact le_antisymm hle dist_nonneg

/-- At a fixed distance K from the marked origin, a sufficiently accurate observation of the
large ball forces small original curvature. K depends on the deck order, never on tolerance. -/
theorem exists_curvature_tolerance_of_quotient_ball (Q : RoundSphereQuotient.{0, 0} V 3) :
    letI := deckFintype Q
    let K := 8 * (Fintype.card Q.ρ.range : ℝ) + 2
    ∀ θ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g) (p x : M), (∀ z, metricRicciAt g z = 0) →
      letI := roundObservationMetric g
      dist x p = K → BallCorrespondence p (orbitProjection Q.ρ.range 0) (K + 5) ε →
        riemannCurvatureNorm g x < θ := by
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  intro K θ hθ
  obtain ⟨η,hη,H⟩ := exists_einstein_curvature_tolerance_of_euclidean_closedBall
    (by decide : 2 ≤ 4) hθ
  let ε := min 1 (η/8)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have he₁ : ε ≤ 1 := min_le_left ..
  have heη : ε ≤ η/8 := min_le_right ..
  refine ⟨ε,hε,?_⟩
  intro M _ _ _ _ _ _ _ g hg p x hflat
  let := roundObservationMetric g
  let := hg.properSpace_toPseudoMetricSpace
  intro hx B
  obtain ⟨y,hy⟩ := B.cover_left x (by change dist x p ≤ K+5; linarith)
  have hnear := abs_le.mp (B.distortion hy B.center)
  let T := B.recenter (r := 3) hy (by linarith) (by linarith [hnear.1])
  have hball := T.ghDistClosedBalls_le 2 (by norm_num) (by norm_num; linarith)
    (by norm_num; linarith) (exists_constant_speed_path g hg x)
  have hd := ghDist_to_euclidean_twoBall Q y (by dsimp only [K] at hx; linarith [hnear.2])
  have htri := ghDistClosedBalls_triangle x y (0:V) 2
  rw [hd,add_zero] at htri
  have hEin : HasEinsteinConstantOn g univ 0 := by
    intro z _ v w
    rw [← metricRicciAt_apply_eq_ricciTensor,hflat]; simp
  exact H M g hg x 0 hEin (fun z => by rw [hEin.sqrt_normSq_ricci (mem_univ z)]; simpa using hη.le)
    (by linarith) x (mem_closedBall_self (by norm_num))

end DifferentialGeometry.FourManifold
