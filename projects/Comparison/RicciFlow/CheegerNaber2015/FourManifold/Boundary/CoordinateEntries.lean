/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.SphereShape

/-! # The entrywise first-jet condition of (8.79) implies the coordinate sphere shape estimate -/

noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open HarmonicRadius
local notation "E" => Coordinates 4

/-- The entries in (8.79) in the standard Euclidean orthonormal frame. -/
def collarMetricEntry (g : SmoothRiemannianMetric (𝓡 4) E) (i j : Fin 4) (x : E) : ℝ :=
  euclideanMetricCoefficients g x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem coordinate_metric_jet_le_of_partial_bounds (g : SmoothRiemannianMetric (𝓡 4) E) (x : E)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j k, |fderiv ℝ (collarMetricEntry g i j) x (EuclideanSpace.single k 1)| ≤ ε) :
    ‖fderiv ℝ (euclideanMetricCoefficients g) x‖ ≤ 64 * ε := by
  let A := fderiv ℝ (euclideanMetricCoefficients g) x
  let e (i : Fin 4) := EuclideanSpace.single i (1:ℝ)
  have hd := (contDiff_euclideanMetricCoefficients g).differentiable (by simp) x
  have h₀ (k i j : Fin 4) : ‖A (e k) (e i) (e j)‖ ≤ ε := by
    have hh := h i j k
    change |fderiv ℝ (fun z => euclideanMetricCoefficients g z (e i) (e j)) x (e k)| ≤ ε at hh
    rw [fderiv_apply_fixed (hd.clm_apply (differentiableAt_const _)),fderiv_apply_fixed hd] at hh
    exact hh
  have h₁ (k i : Fin 4) : ‖A (e k) (e i)‖ ≤ 4*ε :=
    norm_linearMap_le_of_single_bound (A (e k) (e i)) hε (h₀ k i)
  have h₂ (k : Fin 4) : ‖A (e k)‖ ≤ 4*(4*ε) :=
    norm_linearMap_le_of_single_bound (A (e k)) (by positivity) (h₁ k)
  have h₃ := norm_linearMap_le_of_single_bound A (by positivity) h₂
  norm_num at h₃
  linarith

/-- The pointwise conclusion of Theorem 8.78 on every coordinate sphere between radii one and
two, directly from the componentwise C¹ estimates (8.79) of the lifted metric. -/
theorem abs_secondForm_le_of_collar_entries (g : SmoothRiemannianMetric (𝓡 4) E) (x v w : E)
    (hx : 1 ≤ ‖x‖) (hx' : ‖x‖ ≤ 2)
    (h0 : ∀ i j, |collarMetricEntry g i j x - if i = j then 1 else 0| ≤ (1 / 64 : ℝ))
    (h1 : ∀ i j k, |fderiv ℝ (collarMetricEntry g i j) x (EuclideanSpace.single k 1)| ≤ 1 / 64)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (htan : inner ℝ x w = 0) :
    |levelSecondForm g Geometry.gaussianPotential x v w| ≤ 104 := by
  have he (i j : Fin 4) : coefficient g id i j x = collarMetricEntry g i j x := by
    simp only [coefficient,mfderiv_id]
    rfl
  have hq (u : E) : |g.inner x u u - ‖u‖^2| ≤ (1 / 64 : ℝ)*4*‖u‖^2 := by
    have hh := quadratic_error_le_of_entrywise (g := g) (φ := id) (z := x)
      (by norm_num : (0:ℝ) ≤ 1/64) (fun i j => (he i j).symm ▸ h0 i j) u
    rw [mfderiv_id] at hh
    exact hh
  apply abs_coordinate_sphere_secondForm_le g x v w hx hx' _ _ _ hv hw htan
  · exact fun u => by nlinarith [(abs_le.mp (hq u)).1,sq_nonneg ‖u‖]
  · exact fun u => by nlinarith [(abs_le.mp (hq u)).2,sq_nonneg ‖u‖]
  · exact (coordinate_metric_jet_le_of_partial_bounds g x (by norm_num) h1).trans (by norm_num)

end DifferentialGeometry.FourManifold
