/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.PolarSmooth
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.MetricSpeeds

/-! The three contributions to the speed of a curve in the metric cone. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone.SmoothAngularLink
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
variable {d k n : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation "D" => ((Euc k × positiveRadius) × Z)
local notation "𝓟" => ModelWithCorners.prod (ModelWithCorners.prod (𝓡 k) 𝓘(ℝ)) (𝓡 d)

/-- The velocity of an arbitrary polar curve has horizontal, radial and angular
contributions, with the angular metric scaled by the square of the transverse radius. -/
theorem polar_curve_energy (S : SmoothAngularLink n k d Z) [NeZero (Module.finrank ℝ (Euc n))]
    (γ : ℝ → D) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    letI := S.regionManifold
    letI := S.linkManifold
    MDifferentiableAt 𝓘(ℝ) 𝓟 γ 0 →
      let X := polarPoint ∘ γ
      let z := fun t => (γ t).2
      let V := mfderiv 𝓘(ℝ) (𝓡 n) X 0 1
      let w := mfderiv 𝓘(ℝ) (𝓡 d) z 0 1
      S.regionMetric.inner (X 0) V V = ‖deriv (fun t => (γ t).1.1) 0‖ ^ 2 +
        (deriv (fun t => (γ t).1.2.val) 0) ^ 2 +
        (γ 0).1.2.val ^ 2 * S.linkMetric.inner (z 0) w w := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  intro hγ X z V w
  let a (t : ℝ) := (γ t).1.1
  let r (t : ℝ) := (γ t).1.2.val
  have hdX := ((S.contMDiff_polarPoint (γ 0)).mdifferentiableAt (by simp)).comp 0 hγ
  have hdz : MDifferentiableAt 𝓘(ℝ) (𝓡 d) z 0 := mdifferentiableAt_snd.comp 0 hγ
  have hda : DifferentiableAt ℝ a 0 :=
    (mdifferentiableAt_fst.comp 0 (mdifferentiableAt_fst.comp 0 hγ)).differentiableAt
  have hr₀ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun t => (γ t).1.2) 0 :=
    mdifferentiableAt_snd.comp 0 (mdifferentiableAt_fst.comp 0 hγ)
  have hval := (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := positiveRadius) (n := ∞))
  have hdr : DifferentiableAt ℝ r 0 :=
    ((hval.mdifferentiableAt (by simp)).comp 0 hr₀).differentiableAt
  have hi := (S.smoothInclusion (z 0)).mdifferentiableAt (by simp)
  have hX := tendsto_sq_dist_div_sq_of_local_metric S.regionMetric X hdX (S.localDistance (X 0))
  have hZ := tendsto_sq_dist_div_sq_of_local_metric S.regionMetric (unitSection k ∘ z)
    (hi.comp 0 hdz) (S.localDistance (unitSection k (z 0)))
  have hunit : mfderiv 𝓘(ℝ) (𝓡 n) (unitSection k ∘ z) 0 1 =
      mfderiv (𝓡 d) (𝓡 n) (unitSection k) (z 0) w := mfderiv_comp_apply 0 hi hdz 1
  rw [hunit] at hZ
  change Tendsto _ _ (𝓝 (S.regionMetric.inner (unitSection k (z 0)) _ _)) at hZ
  rw [← S.inducedMetric] at hZ
  have hA := tendsto_sq_dist_div_sq_of_hasDerivAt hda.hasDerivAt
  have hR := tendsto_sq_dist_div_sq_of_hasDerivAt hdr.hasDerivAt
  simp only [Real.dist_eq, sq_abs, Real.norm_eq_abs] at hR
  have hrt : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) := hdr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have H := (hA.add hR).add ((hrt.mul_const (r 0)).mul hZ)
  rw [← pow_two] at H
  apply tendsto_nhds_unique hX (H.congr' ?_)
  filter_upwards with t
  change dist (a t) (a 0) ^ 2 / t ^ 2 + (r t - r 0) ^ 2 / t ^ 2 +
    r t * r 0 * (dist (unitSection k (z t)) (unitSection k (z 0)) ^ 2 / t ^ 2) =
      dist (polarPoint (γ t)) (polarPoint (γ 0)) ^ 2 / t ^ 2
  rw [polarPoint_dist_sq]
  dsimp only [a, r, z]
  ring

end Metric.SplitCone.SmoothAngularLink
