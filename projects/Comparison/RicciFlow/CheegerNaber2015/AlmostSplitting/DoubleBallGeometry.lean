/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.GeodesicFirstVariation

/-! # Scalar product distances from local product geometry on the doubled ball -/

noncomputable section

open Set Metric Filter

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- A minimizing segment in its constant-speed unit-interval parametrization. -/
abbrev IsUnitSpeedParametrizedSegment {x y : X} (γ : Path x y) : Prop :=
  ∀ s t, dist (γ s) (γ t) = dist s t * dist x y

private theorem endpoint_distances {x y : X} {γ : Path x y}
    (hγ : IsUnitSpeedParametrizedSegment γ) (t : unitInterval) :
    dist x (γ t) = (t : ℝ) * dist x y ∧ dist (γ t) y = (1 - (t : ℝ)) * dist x y := by
  constructor
  · have h := hγ 0 t
    rw [Path.source] at h
    change dist x (γ t) = |0 - (t : ℝ)| * dist x y at h
    simpa only [zero_sub, abs_neg,
      abs_of_nonneg t.property.1] using h
  · have h := hγ t 1
    rw [Path.target] at h
    change dist (γ t) y = |(t : ℝ) - 1| * dist x y at h
    simpa only [
      abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub] using h

private theorem segment_mem_ball_of_length {p x y : X} {S : ℝ} {γ : Path x y}
    (hγ : IsUnitSpeedParametrizedSegment γ) (hS : dist p x + dist x y < S) (t : unitInterval) :
    γ t ∈ ball p S := by
  have h := dist_triangle p x (γ t)
  rw [(endpoint_distances hγ t).1] at h
  rw [mem_ball, dist_comm]
  linarith [mul_le_mul_of_nonneg_right t.property.2 (dist_nonneg (x := x) (y := y))]

/-- A minimizing segment with both endpoints in the open radius-R ball
stays in the open doubled ball, with no convexity assumptions. -/
theorem segment_mem_double_ball {p x y : X} {R : ℝ} {γ : Path x y}
    (hγ : IsUnitSpeedParametrizedSegment γ) (hx : x ∈ ball p R) (hy : y ∈ ball p R)
    (t : unitInterval) : γ t ∈ ball p (2 * R) := by
  have h1 := dist_triangle_right (γ t) p x
  have h2 := dist_triangle_right (γ t) p y
  rw [dist_comm (γ t) x, (endpoint_distances hγ t).1] at h1
  rw [(endpoint_distances hγ t).2] at h2
  have hh := dist_triangle_right x y p
  rw [dist_comm p x] at h1
  rw [dist_comm p y] at h2
  change dist x p < R at hx
  change dist y p < R at hy
  change dist (γ t) p < 2 * R
  linarith

variable {p : X} {v : X → ℝ} {R : ℝ}
    (h : IsLocallyScalarProductCoordinateOn v (ball p (2 * R)))
    (hgeo : ∀ x y : X, ∃ γ : Path x y, IsUnitSpeedParametrizedSegment γ)

include h hgeo

/-- The radial transverse energy is unchanged across any calibrated edge
whose total distance from the center plus length fits in the source ball. -/
theorem IsLocallyScalarProductCoordinateOn.radial_calibrated {x z : X}
    (hsize : dist p x + dist x z < 2 * R) (hcal : dist x z = |v z - v x|) :
    scalarTransverseEnergy v p z = scalarTransverseEnergy v p x := by
  obtain ⟨γ,hγ⟩ := hgeo x z
  have hi := segment_mem_ball_of_length hγ hsize
  apply h.calibrated_of_interior_geodesics p γ hγ hi hcal
  intro t
  obtain ⟨σ,hσ⟩ := hgeo p (γ t)
  refine ⟨σ,hσ,segment_mem_ball_of_length hσ ?_⟩
  simpa only [dist_self, zero_add, dist_comm p] using (show dist (γ t) p < 2 * R from hi t)

private theorem projected_segment_mem_ball {x z : X} {γ : Path x z}
    (hγ : IsUnitSpeedParametrizedSegment γ) (hx : x ∈ ball p R)
    (hsize : dist x z ≤ R) (hcal : dist x z = |v z - v x|) (hz : v z = v p)
    (t : unitInterval) : γ t ∈ ball p R := by
  have hx' : dist p x < R := by rwa [dist_comm]
  have hlen : dist p x + dist x z < 2 * R := by linarith
  have hi := segment_mem_ball_of_length hγ hlen
  have haf := h.affine_on_geodesic γ hγ hi t
  have hdiff : v (γ t) - v x = (t : ℝ) * (v z - v x) := by linarith only [haf]
  have hstep : dist x (γ t) = |v (γ t) - v x| := by
    rw [(endpoint_distances hγ t).1, hcal, hdiff, abs_mul, abs_of_nonneg t.property.1]
  have hsmall : dist x (γ t) ≤ dist x z := by
    rw [(endpoint_distances hγ t).1]
    simpa using mul_le_mul_of_nonneg_right t.property.2 (dist_nonneg (x := x) (y := z))
  have he := h.radial_calibrated hgeo (lt_of_le_of_lt (add_le_add_right hsmall _) hlen) hstep
  have hval : v (γ t) - v p = (1 - (t : ℝ)) * (v x - v p) := by rw [hz] at haf; linarith
  have hsq : (v (γ t) - v p) ^ 2 ≤ (v x - v p) ^ 2 := by
    rw [hval, mul_pow]
    have hc : (1 - (t : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
    simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg (v x - v p))
  change dist p (γ t) ^ 2 - _ = dist p x ^ 2 - _ at he
  have hd : dist p (γ t) ≤ dist p x :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  change dist (γ t) p < R
  rw [dist_comm]
  exact hd.trans_lt hx'

/-- If a point is moved to the base level along a calibrated segment, every
anchor in the smaller ball sees the correct Pythagorean difference. -/
theorem IsLocallyScalarProductCoordinateOn.projected_energy {a x z : X}
    (ha : a ∈ ball p R) (hx : x ∈ ball p R) (hsize : dist x z ≤ R)
    (hcal : dist x z = |v z - v x|) (hz : v z = v p) :
    z ∈ ball p R ∧ scalarTransverseEnergy v a z = scalarTransverseEnergy v a x := by
  obtain ⟨γ,hγ⟩ := hgeo x z
  have hinside := projected_segment_mem_ball h hgeo hγ hx hsize hcal hz
  have hR : 0 < R := dist_nonneg.trans_lt hx
  refine ⟨by simpa using hinside 1, ?_⟩
  apply h.calibrated_of_interior_geodesics a γ hγ
    (fun t => ball_subset_ball (by linarith) (hinside t)) hcal
  intro t
  obtain ⟨σ,hσ⟩ := hgeo a (γ t)
  exact ⟨σ,hσ,segment_mem_double_ball hσ ha (hinside t)⟩

/-- Product distortion vanishes on the entire open smaller ball for any
choice of calibrated projections to the centered level. -/
theorem IsLocallyScalarProductCoordinateOn.dist_sq_eq_of_calibrated_projections
    {x y x₀ y₀ : X} (hx : x ∈ ball p R) (hy : y ∈ ball p R)
    (hxs : dist x x₀ ≤ R) (hys : dist y y₀ ≤ R)
    (hxc : dist x x₀ = |v x₀ - v x|) (hyc : dist y y₀ = |v y₀ - v y|)
    (hx₀ : v x₀ = v p) (hy₀ : v y₀ = v p) :
    dist x y ^ 2 = (v x - v y) ^ 2 + dist x₀ y₀ ^ 2 := by
  obtain ⟨hyR,he1⟩ := h.projected_energy hgeo hx hy hys hyc hy₀
  obtain ⟨_,he2⟩ := h.projected_energy hgeo hyR hx hxs hxc hx₀
  simp only [scalarTransverseEnergy, hx₀, hy₀, sub_self, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at he1 he2
  rw [dist_comm y₀ x₀, dist_comm y₀ x] at he2
  linarith

end Metric
