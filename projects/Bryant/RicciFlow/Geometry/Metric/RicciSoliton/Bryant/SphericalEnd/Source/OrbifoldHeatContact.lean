/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatSlope
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeightHeatBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.WeightedSupport
import DifferentialGeometry.Geometry.Operator.GradientPullback
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import Mathlib.Analysis.Real.Cardinality

/-! # Spatial contacts for the heat maximum principle through isolated points -/
noncomputable section
open Set Filter Manifold Metric Topology Bundle
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- A radius in (1,2) whose entire sphere consists of regular points. This
uses only countability of the discrete singular set, with no compact-core bound. -/
theorem exists_regular_distance_sphere [SecondCountableTopology X] (o : X) :
    ∃ R ∈ Ioo (1:ℝ) 2, ∀ x : X, dist o x = R → A.Regular x := by
  have hS : {x : X | ¬ A.Regular x}.Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete A.isDiscrete_singular
  have hn : ¬ Ioo (1:ℝ) 2 ⊆ dist o '' {x | ¬ A.Regular x} :=
    fun h => (by norm_num : ¬ (2:ℝ) ≤ 1) (Cardinal.Real.Ioo_countable_iff.mp ((hS.image _).mono h))
  obtain ⟨R,hR,hnot⟩ := not_subset.mp hn
  exact ⟨R,hR,fun x hx => by by_contra hs; exact hnot ⟨x,hs,hx⟩⟩

/-- Along a segment from a singular point toward the pole, the flattened
square of the distance drops to first order while every smooth orbifold
test is stationary to first order. Hence such a point cannot be a contact. -/
theorem not_localMax_flat_distance_at_singular
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (hseg : HasArclengthSegments X)
    (w : SmoothFunction A) {o x : X} (hs : ¬ A.Regular x) {R c : ℝ}
    (hR : 0 ≤ R) (hx : R < dist o x) (hc : 0 < c) :
    ¬ IsLocalMax (fun y => w y - c * (1 + (max (dist o y - R) 0)^2)) x := by
  intro hm
  let d := dist o x
  have hp : 0 < d-R := sub_pos.mpr hx
  have hsl := g.eventually_abs_sub_le_dist_at_singular hd w x hs (c*(d-R)) (mul_pos hc hp)
  obtain ⟨b,hb,hnb⟩ := Metric.mem_nhds_iff.mp (hm.and hsl)
  obtain ⟨s,hs0,hss⟩ := exists_between (lt_min hb hp)
  have hsd : s < d-R := hss.trans_le (min_le_right ..)
  have hsd' : s ≤ dist x o := by rw [dist_comm]; change s ≤ d; linarith
  obtain ⟨y,hxy,hyo⟩ := arms_of_segments hseg x o s hs0.le hsd'
  have hy : y ∈ ball x b := by
    rw [mem_ball,dist_comm,hxy]
    exact hss.trans_le (min_le_left ..)
  obtain ⟨hyM,hyS⟩ := hnb hy
  change w y - c*(1+(max (dist o y-R) 0)^2) ≤ w x - c*(1+(max (d-R) 0)^2) at hyM
  rw [dist_comm y o,dist_comm x o] at hyo
  change dist o y = d-s at hyo
  rw [hyo,max_eq_left (by linarith : 0 ≤ d-s-R),max_eq_left hp.le] at hyM
  change |w y - w x| ≤ c*(d-R)*dist x y at hyS
  rw [hxy] at hyS
  have hl := (abs_le.mp hyS).1
  have hstrict := mul_pos (mul_pos hc hs0) (sub_pos.mpr hsd)
  nlinarith only [hyM,hl,hstrict]

/-- At a regular point the kernel's centered-chart generator agrees with
the regular manifold generator on the same physical smooth test. -/
theorem weighted_regularParam [SecondCountableTopology X]
    (f : SmoothFunction A) (x : A.regularOpen) (β : C^∞⟮model, A.regularOpen; ℝ⟯) :
    let F := A.regularParam x
    let u : C^∞⟮model, (A.chart x.val).Domain; ℝ⟯ :=
      ⟨β ∘ F, β.contMDiff.comp (A.regularParam_local x).contMDiff⟩
    weightedLaplacian (g.lift x.val) (-(f.lift x.val)) u (A.chart x.val).origin =
      weightedLaplacian g.regularMetric (-f.regularPotential) β x := by
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let F := A.regularParam x
  let h := A.regularParam_local x
  let z := (A.chart x.val).origin
  let u : C^∞⟮model, (A.chart x.val).Domain; ℝ⟯ := ⟨β ∘ F, β.contMDiff.comp h.contMDiff⟩
  change weightedLaplacian (g.lift x.val) (-(f.lift x.val)) u z = _
  rw [← steadyHeatOperator_eq_weighted,← steadyHeatOperator_eq_weighted]
  have hLap := laplacian_localPull g.regularMetric F h β z
  rw [g.regularPull] at hLap
  have hi := A.regularParam_local x z
  have hg (φ : C^∞⟮model, A.regularOpen; ℝ⟯) :=
    mfderiv_gradientFun_eq_of_pullback_inner (g.lift x.val) g.regularMetric F z
      (hi.mdifferentiableAt (by simp)) (fun v w => (g.regularMetric_param x z v w).symm)
      (hi.mfderivToContinuousLinearEquiv (by simp)).surjective φ
      (φ.contMDiff.mdifferentiable (by simp) _)
  have he : F z = x := A.regularParam_origin x
  have hinner := (g.regularMetric_param x z (gradientFun (g.lift x.val)
    (f.regularPotential ∘ F) z) (gradientFun (g.lift x.val) (β ∘ F) z)).symm
  change _ = g.regularMetric.inner (F z) _ _ at hinner
  rw [hg f.regularPotential,hg β] at hinner
  rw [he] at hLap hinner
  exact congrArg₂ (· + ·) hLap hinner

end BryantOrbifold.RiemannianMetric
