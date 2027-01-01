/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticFourPoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticDominatedSamples

/-! # Two strict-past slices of a round weak tangent obstruct a static source -/
open Set Real Filter MeasureTheory Bamler MetricFlow
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u

/-- The disjoint slabs leave room for a uniform strict chord comparison. -/
theorem separated_sliceRadii (u v : Iio (0 : ℝ))
    (hu : (u : ℝ) ∈ Ioo (-2) (-1)) (hv : (v : ℝ) ∈ Ioo (-130) (-128)) :
    2 * (sliceRadius u * π) ≤ sliceRadius v := by
  have h₁ : sliceRadius u ^ 2 = -4 * (u : ℝ) := Real.sq_sqrt (by linarith [hu.2])
  have h₂ : sliceRadius v ^ 2 = -4 * (v : ℝ) := Real.sq_sqrt (by linarith [hv.2])
  have hsq : (8 * sliceRadius u) ^ 2 ≤ sliceRadius v ^ 2 := by
    nlinarith [hu.1, hv.2]
  have h := (sq_le_sq₀ (by positivity [sliceRadius_pos u]) (sliceRadius_pos v).le).mp hsq
  linarith [mul_lt_mul_of_pos_left Real.pi_lt_four (sliceRadius_pos u)]

/-- The earlier four samples are chosen on the genuine full-support
slice. No finite samples at the later-depth slice can approximate all
their pair distances to within four times the indicated tolerance. -/
theorem exists_forbidden_round_sample
    {Y W : Type*} [MetricSpace Y] [MetricSpace W] (u v : Iio (0 : ℝ))
    (hR : 2 * (sliceRadius u * π) ≤ sliceRadius v)
    (e : Y ≃ RoundCylinder) (e' : W ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist u (e x) (e y))
    (he' : ∀ x y, edist x y = cylinderSliceEDist v (e' x) (e' y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y : Fin 4 → Y, ∀ w : Fin 4 → W,
      ¬ ∀ i j, |dist (y i) (y j) - dist (w i) (w j)| < 4 * δ := by
  let L := sliceRadius u * π
  have hL : 0 < L := mul_pos (sliceRadius_pos u) Real.pi_pos
  have h₁ (p q : RoundCylinder) :
      dist (e.symm p) (e.symm q) = roundCylinderLength u p q := by
    rw [dist_edist, he, e.apply_symm_apply, e.apply_symm_apply]; rfl
  have h₂ (p q : W) : dist p q = roundCylinderLength v (e' p) (e' q) := by
    rw [dist_edist, he']; rfl
  obtain ⟨a,b,c,d,hab,hbc,hcd,hda,hac,hbd⟩ := exists_great_circle_square u
  let z : Fin 4 → RoundCylinder := ![a,b,c,d]
  refine ⟨L/400, by positivity, fun i => e.symm (z i), ?_⟩
  intro w hw
  have hh (i j : Fin 4) : |roundCylinderLength v (e' (w i)) (e' (w j)) -
      roundCylinderLength u (z i) (z j)| < L/100 := by
    rw [abs_sub_comm, ← h₂, ← h₁]
    linarith [hw i j]
  apply no_square_of_small_diameter v hL hR (e' (w 0)) (e' (w 1)) (e' (w 2)) (e' (w 3))
  · simpa only [z, Matrix.cons_val_zero, Matrix.cons_val_one, hab] using hh 0 1
  · have h := hh 1 2
    change |_ - roundCylinderLength u b c| < _ at h
    rwa [hbc] at h
  · have h := hh 2 3
    change |_ - roundCylinderLength u c d| < _ at h
    rwa [hcd] at h
  · have h := hh 3 0
    change |_ - roundCylinderLength u d a| < _ at h
    rwa [hda] at h
  · have h := hh 0 2
    change |_ - roundCylinderLength u a c| < _ at h
    rwa [hac] at h
  · have h := hh 1 3
    change |_ - roundCylinderLength u b d| < _ at h
    rwa [hbd] at h

/-- A fixed positive comparison tolerance obstructs the two round slices
simultaneously. The threshold depends on the actual earlier probability;
full support ensures that it is positive for all four chosen balls. -/
theorem round_slice_pair_obstruction
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : HasRoundThreeCylinderSlices Q)
    (u v : Iio (0 : ℝ)) (hu : (u : ℝ) ∈ Ioo (-2) (-1)) (hv : (v : ℝ) ∈ Ioo (-130) (-128)) :
    ∃ (hu' : (u : ℝ) ∈ Q.times) (hv' : (v : ℝ) ∈ Q.times) (δ : ℝ), 0 < δ ∧
      ∃ y : Fin 4 → Q.flow.Slice ⟨u,hu'⟩,
        (∀ i, 0 < sampleTentMass (Q.conjugate.probability ⟨u,hu'⟩) δ (y i)) ∧
        ∀ w : Fin 4 → Q.flow.Slice ⟨v,hv'⟩,
          ¬ ∀ i j, |dist (y i) (y j) - dist (w i) (w j)| < 4 * δ := by
  obtain ⟨ht, e, he⟩ := hQ u
  obtain ⟨hs, e', he'⟩ := hQ v
  obtain ⟨δ,hδ,y,hy⟩ := exists_forbidden_round_sample u v (separated_sliceRadii u v hu hv)
    e e' he he'
  exact ⟨ht, hs, δ, hδ, y, fun i => sampleTentMass_pos _ (Q.fullSupport _) δ hδ (y i), hy⟩

end
end BryantBlueprint.SphericalEnd
