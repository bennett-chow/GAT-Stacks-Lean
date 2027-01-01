/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.OffAxis.Similarities
import RicciFlow.CheegerNaber2015.Stratification.ScaleBallMaps
import RicciFlow.CheegerNaber2015.RicciLimits.ConeAxis

/-! The similarity orbit of a point off the cone axis is an isometric Euclidean half-space. -/
noncomputable section
open Set WithLp
open scoped ENNReal Topology
universe u
namespace Metric.SplitCone
variable {k : ℕ} {Z : Type u} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)

/-- Fixing one link direction identifies the positive Euclidean half-space isometrically
with a family of points in the split cone. -/
def halfSpaceRay (z : Z) (x : {x : WithLp 2 (Axes × ℝ) // 0 < x.snd}) :
    SplitCone k Z :=
  toLp 2 (x.val.fst, EuclideanCone.ray ⟨x.val.snd, x.property⟩ z)

theorem isometry_halfSpaceRay (z : Z) : Isometry (halfSpaceRay (k := k) z) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change dist (halfSpaceRay z x) (halfSpaceRay z y) ^ 2 = dist x.val y.val ^ 2
  rw [prod_dist_sq_eq_of_L2, prod_dist_sq_eq_of_L2]
  simp only [halfSpaceRay, toLp_fst, toLp_snd, EuclideanCone.dist_ray_ray,
    coneDistance_same_direction, Real.dist_eq]

/-- At positive radii all the points in a single horizontal-radial sheet are related
by global similarities, preserving all tangent-cone obstructions. -/
theorem ray_mem_singularStratum_iff (j : ℕ) (a b : Axes) (r t : Ioi (0 : ℝ)) (z : Z) :
    toLp 2 (b, EuclideanCone.ray t z) ∈ singularStratum j (SplitCone k Z) ↔
      toLp 2 (a, EuclideanCone.ray r z) ∈ singularStratum j (SplitCone k Z) := by
  let c := t.val / r.val
  have hc : 0 < c := div_pos t.property r.property
  let g := IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.addRight (b - c • a))
    (IsometryEquiv.refl (EuclideanCone Z))
  let f := (dilationEquiv k Z c hc).trans g.toEquiv
  have hf (x y : SplitCone k Z) : dist (f x) (f y) = c * dist x y :=
    (g.dist_eq _ _).trans (dist_dilate _ _ _ _)
  have he : f (toLp 2 (a, EuclideanCone.ray r z)) = toLp 2 (b, EuclideanCone.ray t z) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change c • a + (b - c • a) = b
      abel
    · change EuclideanCone.ray ⟨c * r.val, _⟩ z = EuclideanCone.ray t z
      congr 1
      exact Subtype.ext (div_mul_cancel₀ t.val r.property.ne')
  rw [← he]
  exact mem_singularStratum_similarity_iff hc f hf j _

/-- Any off-axis point in the classical j-stratum forces the dimension of that stratum
to be at least k+1, for a cone with k Euclidean directions. -/
theorem succ_le_dimH_singularStratum_of_ray_mem {j : ℕ} {a : Axes} {r : Ioi (0 : ℝ)} {z : Z}
    (h : toLp 2 (a, EuclideanCone.ray r z) ∈ singularStratum j (SplitCone k Z)) :
    ((k + 1 : ℕ) : ℝ≥0∞) ≤ dimH (singularStratum j (SplitCone k Z)) := by
  let U : Set (WithLp 2 (Axes × ℝ)) := {x | 0 < x.snd}
  have hU : IsOpen U := isOpen_lt continuous_const (WithLp.continuous_snd 2 _ _)
  have H : U ∈ 𝓝 (toLp 2 ((0 : Axes), (1 : ℝ))) := hU.mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)
  have hd : dimH U = ((k + 1 : ℕ) : ℝ≥0∞) := by
    rw [Real.dimH_of_mem_nhds H, (WithLp.linearEquiv 2 ℝ (Axes × ℝ)).finrank_eq]
    simp
  have incl : halfSpaceRay (k := k) z '' univ ⊆ singularStratum j (SplitCone k Z) := by
    rintro _ ⟨x, _, rfl⟩
    exact (ray_mem_singularStratum_iff j a x.val.fst r ⟨x.val.snd, x.property⟩ z).mpr h
  have hdim := (isometry_halfSpaceRay (k := k) z).dimH_image univ
  have hcoe := (isometry_subtype_coe (s := U)).dimH_image univ
  rw [image_univ, Subtype.range_coe] at hcoe
  exact hd ▸ hcoe ▸ hdim ▸ dimH_mono incl

end Metric.SplitCone
