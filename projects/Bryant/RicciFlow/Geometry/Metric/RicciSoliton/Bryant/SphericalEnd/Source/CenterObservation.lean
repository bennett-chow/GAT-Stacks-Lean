/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedHeatCenterFamily
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.ParameterSweep

/-! # Localization along a smooth locus inside a proper ambient metric space -/

open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator BryantLaw
noncomputable section
namespace BryantBlueprint.MarkedCenterLimits
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {X : Type*} [MetricSpace X] [ProperSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [LocallyPathConnectedSpace X] {z : ℝ → M} {c : ℝ → ℝ} {k : ℝ}

/-- The ambient collar topology and the identity of the regular distances suffice to
recenter the smooth limits at every regular point escaping in the ambient manifold. -/
theorem spatial_limits_of_ambient_collars (H : MarkedCenterLimits g z c k) (j : M → X)
    (hball : ∀ x s, riemannianBallOf g x s = j ⁻¹' ball (j x) s)
    (hs : gradientRicciSoliton g (-f) 0) {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    (R F : X → ℝ) (hRc : Continuous R) (hR : ∀ x, 0 < R x) (hF : Continuous F)
    (hEpos : 0 < E) (hmark : ∀ x, IsLocalExtr F x → R x = E)
    (htransfer : ∀ {x : M} {r L b η : ℝ}, PinchedLevelNeck g f x r L b η →
      SweepingLevelCollar R F (j x) r L b η) (hc : Continuous c) {a : ℝ}
    (hover : ∀ᶠ i in atTop, ∀ᶠ l in 𝓝 i,
      (ball (j (z i)) (a / c i) ∩ ball (j (z l)) (a / c l)).Nonempty) :
    HasSubsequentialScalarCylinderCharts g (comap j (cocompact X)) id := by
  obtain ⟨d,hd,hD⟩ := exists_finite_round_link_distance_bound
    (scaleMetric k H.link_pos roundLinkMetric)
  let r := 2 * (d+2) + |a| + 1
  let b := 12*r + 2
  let A := d + (b+1) + 1
  let η := fun i => (6/k + 1) * c i ^ 2
  have hr : 2*(d+2) < r := by dsimp [r]; linarith [abs_nonneg a]
  have har : a ≤ r := by dsimp [r]; linarith [le_abs_self a]
  have hb : 12*r < b := by dsimp [b]; linarith
  have hwidth : 1 < b+1/4 := by dsimp [b]; linarith
  have hA : d+(b+1) < A := lt_add_one _
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η,zero_pow two_ne_zero,mul_zero] using
      (H.scale_tendsto_zero.pow 2).const_mul (6/k + 1)
  have hN := H.eventually_pinchedLevelNecks hs hE hd hD hr hb hA
  intro p hp
  obtain ⟨t,ht,hobs⟩ := exists_observing_times_of_level_collars R F hRc hR hF hEpos hmark
    (j ∘ z) hc H.eventually_scale_pos hη (show 0 < r by linarith) har hwidth hover
    (hN.mono fun _ hn => hn.elim fun N => ⟨htransfer N⟩) (tendsto_comap_iff.mp hp)
  apply H.charts_on_center_balls ht (2*A)
  exact hobs.mono fun n hn => (hball _ _).symm.subset hn

end BryantBlueprint.MarkedCenterLimits
