/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.OrbitMetric
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Path

/-! Geodesics of a finite Euclidean orbit space are obtained by projecting nearest-lift segments. -/
noncomputable section
open Set Metric
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A unit-interval curve that preserves its total endpoint distance and contracts
all subintervals by at most that slope preserves the distances of every subinterval. -/
theorem dist_path_eq_of_lipschitz_endpoints {X : Type*} [PseudoMetricSpace X] {x y : X}
    (γ : Path x y) (h : ∀ s t, dist (γ s) (γ t) ≤ dist s t * dist x y) :
    ∀ s t, dist (γ s) (γ t) = dist s t * dist x y := by
  intro s t
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm (γ s), dist_comm s, this t s (le_of_not_ge hst)]
  apply le_antisymm (h s t)
  have hh := dist_triangle4 (γ 0) (γ s) (γ t) (γ 1)
  have h₁ := h 0 s
  have h₂ := h t 1
  rw [γ.source, γ.target] at hh
  rw [γ.source] at h₁
  rw [γ.target] at h₂
  have h₀ : dist (0 : unitInterval) s = (s : ℝ) := by
    change |0 - (s : ℝ)| = _; rw [zero_sub,abs_neg, abs_of_nonneg s.property.1]
  have h₃ : dist t (1 : unitInterval) = 1 - (t : ℝ) := by
    change |(t : ℝ) - 1| = _; rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]; ring
  have hst' : dist s t = (t : ℝ) - s := by
    change |(s : ℝ) - t| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))]; ring
  rw [h₀] at h₁; rw [h₃] at h₂; rw [hst']
  linarith only [hh, h₁, h₂]

/-- The finite Hausdorff-orbit model is geodesic also at the fixed origin. -/
theorem exists_orbit_geodesic (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]
    (x y : euclideanOrbitSpace Γ) :
    ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y := by
  obtain ⟨a,rfl⟩ := orbitProjection_surjective Γ x
  obtain ⟨b,rfl⟩ := orbitProjection_surjective Γ y
  obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Γ a b
  let c := A.val b
  have hc : orbitProjection Γ c = orbitProjection Γ b := orbitProjection_map Γ A b
  let hLip : LipschitzWith 1 (orbitProjection Γ) := LipschitzWith.of_dist_le_mul
    fun x y => by simpa using dist_orbitProjection_le Γ x y
  let γ := ((Path.segment a c).map hLip.continuous).cast rfl hc.symm
  refine ⟨γ, dist_path_eq_of_lipschitz_endpoints γ fun s t => ?_⟩
  change dist (orbitProjection Γ (AffineMap.lineMap a c (s : ℝ)))
    (orbitProjection Γ (AffineMap.lineMap a c (t : ℝ))) ≤ _
  rw [hA]
  exact (dist_orbitProjection_le Γ _ _).trans_eq (dist_lineMap_lineMap a c (s : ℝ) (t : ℝ))

end DifferentialGeometry.FourManifold
