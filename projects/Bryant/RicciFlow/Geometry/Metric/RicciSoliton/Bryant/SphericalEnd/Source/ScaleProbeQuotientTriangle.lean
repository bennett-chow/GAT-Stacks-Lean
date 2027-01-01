/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeRoundLink
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeProductBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeOrbit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleObservation
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.RoundMetricDescent
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import Mathlib.Analysis.Normed.Module.Connected

/-! # Uniform three-point exclusion on smooth spherical quotient cylinders

The descended metric on a nontrivial spherical space form has diameter at
most a right angle. Project a short great circle joining lifts after
translating one endpoint by a deck transformation. Radius-two rescaling
and the Riemannian product length inequality exclude the same open
three-distance window for every nontrivial smooth space form.
-/
open Set Metric MeasureTheory Real Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped NNReal ENNReal Manifold ContDiff Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd
noncomputable section
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev S := sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩
private local instance : ConnectedSpace S := Subtype.connectedSpace
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [V] : 1 < Module.finrank ℝ V))
    0 (by norm_num : 0 ≤ (1 : ℝ)))
variable (D : RoundSphereQuotient V 3)

private theorem proj_distance_le (p q : S) :
    riemannianEDistOf D.gQuot (D.proj p) (D.proj q) ≤
      riemannianEDistOf (roundMetric (E := V) (n := 3)) p q := by
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D.proj := by
    apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      _ D.proj_smooth _ rfl
    intro x
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    by_contra hn
    have h := D.gQuot_inner_proj x v v
    rw [hv, map_zero] at h
    exact (ne_of_gt ((roundMetric (E := V) (n := 3)).pos x v hn)) h.symm
  have H := Metric.edistOf_le_of_quad_of_localDiffeomorph (roundMetric (E := V) (n := 3))
    D.gQuot D.proj hloc (c := 1) zero_lt_one (by
      intro x v
      rw [D.gQuot_inner_proj, one_mul]) p q
  simpa only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] using H

/-- The actual descended round length metric has diameter at most
`π/2` for every nontrivial finite free orthogonal quotient of the three-sphere. -/
theorem sphericalQuotient_length_le_right [Nontrivial D.Γ] (x y : D.Q) :
    (riemannianEDistOf D.gQuot x y).toReal ≤ π / 2 := by
  obtain ⟨p, rfl⟩ := D.proj_surjective x
  obtain ⟨q, rfl⟩ := D.proj_surjective y
  let ρ : Representation ℝ D.Γ V :=
    { toFun := fun g => (D.ρ g).toLinearEquiv.toLinearMap
      map_one' := by ext v; simp
      map_mul' := by intro a b; ext v; simp }
  have hf (v : V) (h : ∀ g, ρ g v = v) : v = 0 := by
    by_contra hn
    obtain ⟨g, hg⟩ := exists_ne (1 : D.Γ)
    let u : S := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]⟩
    apply hg (D.action_free g u _)
    apply Subtype.ext
    rw [sphereDiffeo_coe]
    change D.ρ g (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v
    rw [map_smul]
    exact congrArg (fun z : V => ‖v‖⁻¹ • z) (h g)
  obtain ⟨g, hg⟩ := exists_orbit_inner_ge_positivePart ρ hf (p : V) (q : V)
  let r := sphereDiffeo (n := 3) (D.ρ g) q
  have hinner : 0 ≤ ⟪(p : V), (r : V)⟫ := (le_max_left ..).trans hg
  have HH := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ p r) (proj_distance_le D p r)
  rw [round_length_distance_eq_arccos] at HH
  rw [← D.proj_smul g q]
  exact HH.trans (Real.arccos_le_pi_div_two.mpr hinner)

/-- The small triangle window vanishes on every metric realization of
the radius-two round quotient cylinder, for arbitrary sampling law. -/
theorem measured_quotient_triangleWindow_zero [Nontrivial D.Γ]
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (e : X → D.Q × ℝ)
    (hd : ∀ x y, dist x y = (riemannianEDistOf
      (Metric.cylinderMetric (scaleMetric 4 (by norm_num) D.gQuot)) (e x) (e y)).toReal)
    (μ : ProbabilityMeasure X) :
    tripleDistanceProbe (triangleWindowTest ⟨π, Real.pi_pos.le⟩) 1 μ = 0 := by
  let : CompactSpace D.Q := D.proj_surjective.compactSpace D.proj_smooth.continuous
  let : ConnectedSpace D.Q := D.proj_surjective.connectedSpace D.proj_smooth.continuous
  apply measured_bounded_cylinder_triangleWindow_zero _ _ _ e hd
  intro x y
  rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    show √(4 : ℝ) = 2 by norm_num]
  change _ ≤ π
  linarith [sphericalQuotient_length_le_right D x y]

end
end BryantBlueprint.SphericalEnd
