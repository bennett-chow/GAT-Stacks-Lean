/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Observation
import RicciFlow.CheegerNaber2015.Stratification.Closed

/-! Recentring a marked quotient comparison at the same observation radius. -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff NNReal

namespace Metric

/-- In a geodesic source the same marked target ball compares to a nearby source ball.
The estimate accounts for trimming both source balls to their original radius. -/
theorem IsBasedBallApproximation.moveSourceCenter {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {p q : X} {o : Y} {R : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε)
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ u v, dist (γ u) (γ v) = dist u v * dist a b)
    {f : closedBall p R → closedBall o R} (H : IsBasedBallApproximation R.property f ε) :
    ∃ F : closedBall q R → closedBall o R,
      IsBasedBallApproximation R.property F (2 * ε + 2 * dist q p) := by
  classical
  have trim (a b : X) (x : closedBall a R) : ∃ z : closedBall b R, dist x.val z.val ≤ dist a b := by
    obtain ⟨γ,hγ⟩ := hseg b x
    obtain ⟨z,hz,hzx⟩ := exists_radial_point_of_geodesic b x γ hγ R R.property
    refine ⟨⟨z, hz.le.trans (min_le_left ..)⟩, ?_⟩
    rw [dist_comm, hzx]
    exact max_le (by linarith [dist_triangle x.val a b, mem_closedBall.mp x.property]) dist_nonneg
  choose j hj using trim q p
  refine ⟨f ∘ j, ?_, ?_, ?_⟩
  · let x : closedBall q R := ⟨q, mem_closedBall_self R.property⟩
    let y : closedBall p R := ⟨p, mem_closedBall_self R.property⟩
    have h₁ := (abs_le.mp (H.distortion (j x) y)).2
    have h₂ := dist_triangle (j x).val q p
    have h₃ := hj x
    change dist q (j x).val ≤ _ at h₃
    rw [dist_comm] at h₃
    have h₄ := dist_triangle (f (j x)).val (f y).val o
    have h₅ := H.center
    change dist (f y).val o ≤ ε at h₅
    change dist (f (j x)).val (f y).val - dist (j x).val p ≤ ε at h₁
    change dist (f (j x)).val o ≤ _
    linarith
  · intro x y
    have h₁ := H.distortion (j x) (j y)
    have h₂ := dist_dist_dist_le x.val y.val (j x).val (j y).val
    rw [Real.dist_eq, abs_sub_comm] at h₂
    have h₃ := hj x
    have h₄ := hj y
    change |dist (f (j x)) (f (j y)) - dist (j x).val (j y).val| ≤ ε at h₁
    change |dist (f (j x)) (f (j y)) - dist x.val y.val| ≤ _
    grind only [abs_le]
  · intro y
    obtain ⟨x,hx⟩ := H.dense y
    obtain ⟨z,hz⟩ := trim p q x
    refine ⟨z, ?_⟩
    have h₁ := hj z
    have h₂ := (abs_le.mp (H.distortion (j z) x)).2
    change dist (f (j z)) (f x) - dist (j z).val x.val ≤ ε at h₂
    rw [dist_comm] at h₁ hz
    rw [dist_comm p q] at hz
    have h₃ := dist_triangle (j z).val z.val x.val
    have h₄ := dist_triangle (f (j z)) (f x) y
    change dist (f (j z)) y ≤ _
    calc
      _ ≤ _ := h₄
      _ ≤ (ε + dist (j z).val x.val) + ε := add_le_add (by linarith only [h₂]) hx
      _ ≤ _ := by linarith only [h₃, h₁, hz]
end Metric

namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- A small change of the original center preserves comparison with exactly the same group,
including the marked map on the closed observation ball. -/
theorem HasRoundQuotientApproximation.nearby {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {x y : M}
    {Q : RoundSphereQuotient E 3} {R : ℝ≥0} {ε d η : ℝ} (hε : 0 ≤ ε)
    (hxy : (riemannianEDistOf g y x).toReal ≤ d) (hη : 3 * (ε + d) < η)
    (H : HasRoundQuotientApproximation g hg x Q R ε) :
    HasRoundQuotientApproximation g hg y Q R η := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  obtain ⟨_, f, hf⟩ := H
  obtain ⟨F, hF⟩ := hf.moveSourceCenter (q := y) hε (exists_constant_speed_path g hg)
  change dist y x ≤ d at hxy
  exact ⟨hF.ghDistClosedBalls_le.trans_lt (by linarith), F,
    hF.mono (by linarith [dist_nonneg (x := y) (y := x)])⟩
end DifferentialGeometry.FourManifold
