/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Analysis.Complex.Basic
import DifferentialGeometry.Geometry.Metric.Sphere.Round.GreatCircle
import DifferentialGeometry.Topology.ProjectiveSpace.Real
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Path

/-! # An explicit hemisphere filling of the doubled projective semicircle

A closed complex disk parametrizes a great hemisphere in the covering sphere.
Its boundary traces two antipodal semicircles. Both arcs project to the same
based loop in real projective three-space. Sliding the disk boundary along
chords toward its basepoint and projecting gives a based contraction.

With Lean 4.35.0-rc3 and the public DifferentialGeometry library at commit
`10ddf1ae376ca4679fbeca5631e37de9f1a32342`, build the imports and run
`lake env lean -DwarningAsError=true ProjectiveHemisphere.lean`.
-/

/-! # The hemisphere in the covering three-sphere as a closed disk -/

namespace DifferentialGeometry.Geometry

open scoped RealInnerProductSpace

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "𝔻₀" => Metric.closedBall (0 : ℂ) 1

variable (z : Topology.SphereThree) (u : E₄) (hu : ‖u‖ = 1) (hzu : ⟪(z : E₄), u⟫ = 0)
  (v : E₄) (hv : ‖v‖ = 1) (hzv : ⟪(z : E₄), v⟫ = 0) (huv : ⟪u, v⟫ = 0)

/-- Lift the Euclidean closed unit disk onto the great hemisphere with pole `v` and equatorial
orthonormal basis `z, u` by taking the nonnegative square root of the remaining squared length. -/
noncomputable def projectiveHemisphereDisk : C(𝔻₀, Topology.SphereThree) where
  toFun w := ⟨(w : ℂ).re • (z : E₄) + (w : ℂ).im • u + Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) • v, by
    have hz : ‖(z : E₄)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.property
    have hh := Real.sq_sqrt (show 0 ≤ 1 - ‖(w : ℂ)‖ ^ 2 by
      nlinarith [sq_nonneg ‖(w : ℂ)‖, norm_nonneg (w : ℂ)])
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [norm_add_sq_real, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, hzu, hzv, huv, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, hz, hu, hv, mul_one, sq_abs]
    nlinarith [Complex.sq_norm_sub_sq_re (w : ℂ)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
-- End of projectiveHemisphereDisk

/-- On the unit circle the height is zero, so the boundary lies on the equatorial great circle. -/
theorem projectiveHemisphereDisk_boundary (w : 𝔻₀) (hw : ‖(w : ℂ)‖ = 1) :
    (projectiveHemisphereDisk z u hu hzu v hv hzv huv w : E₄) =
      (w : ℂ).re • (z : E₄) + (w : ℂ).im • u := by
  simp [projectiveHemisphereDisk, hw]
-- End of projectiveHemisphereDisk_boundary

/-- The center of the disk is the pole of the hemisphere. -/
theorem projectiveHemisphereDisk_center :
    (projectiveHemisphereDisk z u hu hzu v hv hzv huv ⟨0, by simp⟩ : E₄) = v := by
  simp [projectiveHemisphereDisk]
-- End of projectiveHemisphereDisk_center

/-- The boundary basepoint at real coordinate one maps to the starting point of the semicircle. -/
theorem projectiveHemisphereDisk_one :
    projectiveHemisphereDisk z u hu hzu v hv hzv huv ⟨1, by simp⟩ = z := by
  apply Subtype.ext
  simp [projectiveHemisphereDisk]
-- End of projectiveHemisphereDisk_one

include hu hzu hv hzv huv in
private theorem hemisphere_inner_coordinates (a b c : ℝ) :
    let x := a • (z : E₄) + b • u + c • v
    ⟪(z : E₄), x⟫ = a ∧ ⟪u, x⟫ = b ∧ ⟪v, x⟫ = c := by
  have hz : ‖(z : E₄)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have huz : ⟪u, (z : E₄)⟫ = 0 := (real_inner_comm _ _).trans hzu
  have hvz : ⟪v, (z : E₄)⟫ = 0 := (real_inner_comm _ _).trans hzv
  have hvu : ⟪v, u⟫ = 0 := (real_inner_comm _ _).trans huv
  simp [inner_add_right, real_inner_smul_right, hz, hu, hv,
    hzu, hzv, huv, huz, hvz, hvu]

/-- The disk embeds in the sphere: its first two frame coordinates recover its input. -/
theorem projectiveHemisphereDisk_isClosedEmbedding :
    _root_.Topology.IsClosedEmbedding (projectiveHemisphereDisk z u hu hzu v hv hzv huv) := by
  apply (projectiveHemisphereDisk z u hu hzu v hv hzv huv).continuous.isClosedEmbedding
  intro w₁ w₂ heq
  have coords (w : 𝔻₀) :=
    hemisphere_inner_coordinates z u hu hzu v hv hzv huv
      (w : ℂ).re (w : ℂ).im (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2))
  have h (e : E₄) := congrArg (fun p : Topology.SphereThree => ⟪e, (p : E₄)⟫) heq
  apply Subtype.ext
  exact Complex.ext ((coords w₁).1.symm.trans ((h z).trans (coords w₂).1))
    ((coords w₁).2.1.symm.trans ((h u).trans (coords w₂).2.1))
-- End of projectiveHemisphereDisk_isClosedEmbedding

/-- The image is exactly the side of the great two-sphere in the frame's three-plane
on which the pole coordinate is nonnegative. -/
theorem projectiveHemisphereDisk_range :
    Set.range (projectiveHemisphereDisk z u hu hzu v hv hzv huv) =
      {p : Topology.SphereThree | (p : E₄) ∈ Submodule.span ℝ {(z : E₄), u, v} ∧
        0 ≤ ⟪v, (p : E₄)⟫} := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    let h := Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2)
    refine ⟨Submodule.mem_span_triple.mpr ⟨(w : ℂ).re, (w : ℂ).im, h, rfl⟩, ?_⟩
    exact (hemisphere_inner_coordinates z u hu hzu v hv hzv huv _ _ h).2.2.symm ▸
      Real.sqrt_nonneg _
  · rintro ⟨hspan, hheight⟩
    obtain ⟨a, b, c, hp⟩ := Submodule.mem_span_triple.mp hspan
    have hc : 0 ≤ c := by
      rw [← hp, (hemisphere_inner_coordinates z u hu hzu v hv hzv huv a b c).2.2] at hheight
      exact hheight
    have hz : ‖(z : E₄)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    have hp1 : ‖(p : E₄)‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
      have H := congrArg (fun x : E₄ => ‖x‖ ^ 2) hp
      simpa [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        hzu, hzv, huv, norm_smul, Real.norm_eq_abs, hz, hu, hv, hp1] using H
    let w : ℂ := ⟨a, b⟩
    have hw : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [w, pow_two]
    have hmem : w ∈ 𝔻₀ := by
      rw [mem_closedBall_zero_iff]
      nlinarith [sq_nonneg c, norm_nonneg w]
    have hsqrt : Real.sqrt (1 - ‖w‖ ^ 2) = c := by
      rw [show 1 - ‖w‖ ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc]
    refine ⟨⟨w, hmem⟩, Subtype.ext ?_⟩
    change a • (z : E₄) + b • u + Real.sqrt (1 - ‖w‖ ^ 2) • v = (p : E₄)
    rwa [hsqrt]
-- End of projectiveHemisphereDisk_range

/-- Every semicircle plane admits a unit pole perpendicular to both of its directions. -/
theorem exists_projectiveHemispherePole (z : Topology.SphereThree) (u : E₄) :
    ∃ v : E₄, ‖v‖ = 1 ∧ ⟪(z : E₄), v⟫ = 0 ∧ ⟪u, v⟫ = 0 := by
  classical
  let P := Submodule.span ℝ ({(z : E₄), u} : Set E₄)
  have hproper : P < ⊤ := by
    apply span_lt_top_of_card_lt_finrank
    simp only [Set.toFinset_insert, Set.toFinset_singleton, finrank_euclideanSpace_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by decide)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h : Pᗮ = ⊥ => hproper.ne (Submodule.orthogonal_eq_bot_iff.mp h))
  have hzorth := (P.mem_orthogonal x).mp hx (z : E₄) (Submodule.subset_span (by simp))
  have huorth := (P.mem_orthogonal x).mp hx u (Submodule.subset_span (by simp))
  exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
    by simp [real_inner_smul_right, hzorth], by simp [real_inner_smul_right, huorth]⟩
-- End of exists_projectiveHemispherePole

end DifferentialGeometry.Geometry

/-! # The projected great semicircle in round real projective three-space -/

namespace DifferentialGeometry.Geometry

open scoped _root_.Manifold ContDiff RealInnerProductSpace unitInterval

private instance semicircleFinrank :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- Trace the great circle from z to its antipode through the unit direction u. -/
noncomputable def greatSemicircleToAntipode (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0) :
    Path z (-z) where
  toFun t := greatCircle z u hu hzu (Real.pi * (t : ℝ))
  continuous_toFun := (greatCircle_smooth (n := 3) z u hu hzu).continuous.comp
    (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by
    apply Subtype.ext
    simp [greatCircle_val]
-- End of greatSemicircleToAntipode

/-- A path with antipodal endpoints projects to a loop at their common line. -/
noncomputable def projectiveThreeLoop {z : Topology.SphereThree} (c : Path z (-z)) :
    Path (realProjectiveSpaceQuotientMap z) (realProjectiveSpaceQuotientMap z) :=
  (c.map realProjectiveSpaceQuotientMap_isCoveringMap.continuous).cast rfl
    (realProjectiveSpaceQuotientMap_eq_iff.mpr (Or.inr (by simp)))
-- End of projectiveThreeLoop

/-- An endpoint-preserving contraction would identify the lift ending at -z with
the constant lift ending at z. -/
theorem projectiveThreeLoop_not_nullhomotopic {z : Topology.SphereThree} (c : Path z (-z)) :
    ¬ (projectiveThreeLoop c).Homotopic (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  intro h
  let hp := realProjectiveSpaceQuotientMap_isCoveringMap (E := EuclideanSpace ℝ (Fin 4))
  let b := projectiveThreeLoop c
  have hc : c.toContinuousMap = hp.liftPath b.toContinuousMap z b.source :=
    (hp.eq_liftPath_iff' b.source).mpr ⟨rfl, c.source⟩
  have he := hp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := b.toContinuousMap) (γ₁ := .const _ (realProjectiveSpaceQuotientMap z)) h z b.source rfl
  rw [← hc, hp.liftPath_const (e := z) (x := realProjectiveSpaceQuotientMap z) rfl] at he
  have hend : -z = z := c.target.symm.trans he
  exact (ne_neg_of_mem_unit_sphere ℝ z) hend.symm
-- End of projectiveThreeLoop_not_nullhomotopic

/-- The great semicircle in the illustration projects to a noncontractible based loop. -/
theorem projectiveThree_semicircle_not_nullhomotopic (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0) :
    ¬ (projectiveThreeLoop (greatSemicircleToAntipode z u hu hzu)).Homotopic
      (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  exact projectiveThreeLoop_not_nullhomotopic _
-- End of projectiveThree_semicircle_not_nullhomotopic

end DifferentialGeometry.Geometry

/-! # Two traversals of a projective loop lifted to the sphere -/

namespace DifferentialGeometry.Geometry

/-- After a path reaches the antipode, its antipodal translate continues it back to its start. -/
noncomputable def antipodalDoubleLift {z : Topology.SphereThree} (c : Path z (-z)) : Path z z :=
  c.trans ((c.map (realProjectiveSpaceAntipodalHomeomorph _).continuous).cast rfl
    (Subtype.ext (by simp [realProjectiveSpaceAntipodalHomeomorph_coe])))
-- End of antipodalDoubleLift

/-- The second half of this closed lift projects to the same parametrized path as the first. -/
theorem antipodalDoubleLift_projection {z : Topology.SphereThree} (c : Path z (-z)) :
    (antipodalDoubleLift c).map realProjectiveSpaceQuotientMap_isCoveringMap.continuous =
      (projectiveThreeLoop c).trans (projectiveThreeLoop c) := by
  rw [antipodalDoubleLift, Path.map_trans]
  ext t
  rw [Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact realProjectiveSpaceQuotientMap_eq_iff.mpr (Or.inr rfl)
-- End of antipodalDoubleLift_projection

/-- The twice-traversed loop contracts by projecting a based contraction of its closed lift. -/
theorem projectiveThreeLoop_twice_nullhomotopic {z : Topology.SphereThree} (c : Path z (-z)) :
    ((projectiveThreeLoop c).trans (projectiveThreeLoop c)).Homotopic
      (Path.refl (realProjectiveSpaceQuotientMap z)) := by
  rw [← antipodalDoubleLift_projection]
  have h := SimplyConnectedSpace.paths_homotopic (antipodalDoubleLift c) (Path.refl z)
  exact h.map ⟨realProjectiveSpaceQuotientMap,
    realProjectiveSpaceQuotientMap_isCoveringMap.continuous⟩
-- End of projectiveThreeLoop_twice_nullhomotopic

end DifferentialGeometry.Geometry

/-! # The oriented rim of the hemisphere filling the doubled projective loop -/

namespace DifferentialGeometry.Geometry

open scoped RealInnerProductSpace unitInterval

/-- The point 1 on the rim of the parameter disk. -/
def projectiveHemisphereBasepoint : Metric.closedBall (0 : ℂ) 1 :=
  ⟨1, by simp⟩
-- End of projectiveHemisphereBasepoint

/-- Go once around the rim counterclockwise, starting at 1. -/
noncomputable def projectiveHemisphereBoundary : Path projectiveHemisphereBasepoint
    projectiveHemisphereBasepoint where
  toFun t := ⟨circleMap 0 1 (2 * Real.pi * (t : ℝ)), circleMap_mem_closedBall 0 zero_le_one _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    dsimp [circleMap]
    fun_prop
  source' := by
    apply Subtype.ext
    simp [circleMap, projectiveHemisphereBasepoint]
  target' := by
    apply Subtype.ext
    simp [circleMap, projectiveHemisphereBasepoint, Complex.exp_two_pi_mul_I]
-- End of projectiveHemisphereBoundary

private theorem antipodalDoubleLift_greatSemicircle_val (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : EuclideanSpace ℝ (Fin 4)), u⟫ = 0)
    (t : unitInterval) :
    (antipodalDoubleLift (greatSemicircleToAntipode z u hu hzu) t : EuclideanSpace ℝ (Fin 4)) =
      Real.cos (2 * Real.pi * (t : ℝ)) • (z : EuclideanSpace ℝ (Fin 4)) +
      Real.sin (2 * Real.pi * (t : ℝ)) • u := by
  unfold antipodalDoubleLift
  rw [Path.trans_apply]
  split
  · change Real.cos (Real.pi * (2 * (t : ℝ))) • _ + Real.sin (Real.pi * (2 * (t : ℝ))) • _ = _
    rw [show Real.pi * (2 * (t : ℝ)) = 2 * Real.pi * (t : ℝ) by ring]
  · change -(Real.cos (Real.pi * (2 * (t : ℝ) - 1)) • (z : EuclideanSpace ℝ (Fin 4)) +
        Real.sin (Real.pi * (2 * (t : ℝ) - 1)) • u) = _
    rw [show 2 * Real.pi * (t : ℝ) = Real.pi * (2 * (t : ℝ) - 1) + Real.pi by ring]
    rw [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul, neg_add]

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable (z : Topology.SphereThree) (u : E₄) (hu : ‖u‖ = 1) (hzu : ⟪(z : E₄), u⟫ = 0)
  (v : E₄) (hv : ‖v‖ = 1) (hzv : ⟪(z : E₄), v⟫ = 0) (huv : ⟪u, v⟫ = 0)

/-- The disk boundary traces the first semicircle followed by its antipodal image. -/
theorem projectiveHemisphereBoundary_lift (t : unitInterval) :
    projectiveHemisphereDisk z u hu hzu v hv hzv huv (projectiveHemisphereBoundary t) =
      antipodalDoubleLift (greatSemicircleToAntipode z u hu hzu) t := by
  apply Subtype.ext
  have hnorm : ‖(projectiveHemisphereBoundary t : ℂ)‖ = 1 := by
    change ‖circleMap 0 1 _‖ = 1
    simp
  rw [projectiveHemisphereDisk_boundary z u hu hzu v hv hzv huv _ hnorm,
    antipodalDoubleLift_greatSemicircle_val]
  change (circleMap 0 1 _).re • _ + (circleMap 0 1 _).im • u = _
  rw [circleMap_zero_re, circleMap_zero_im, one_mul, one_mul]
-- End of projectiveHemisphereBoundary_lift

/-- Projecting this disk's actual boundary gives two copies of the same parametrized loop. -/
theorem projectiveHemisphereBoundary_projection (t : unitInterval) :
    let b := projectiveThreeLoop (greatSemicircleToAntipode z u hu hzu)
    realProjectiveSpaceQuotientMap
      (projectiveHemisphereDisk z u hu hzu v hv hzv huv (projectiveHemisphereBoundary t)) =
      (b.trans b) t := by
  rw [projectiveHemisphereBoundary_lift]
  exact congrArg (fun p : Path _ _ => p t)
    (antipodalDoubleLift_projection (greatSemicircleToAntipode z u hu hzu))
-- End of projectiveHemisphereBoundary_projection

end DifferentialGeometry.Geometry

/-! # Contracting a disk boundary while fixing its marked point -/

namespace DifferentialGeometry.Geometry

/-- Move each point of a loop in the closed complex disk straight to its base point.
Convexity keeps every chord in the disk, and both ends of the loop stay fixed. -/
noncomputable def diskChordContraction {a : Metric.closedBall (0 : ℂ) 1} (b : Path a a) :
    b.Homotopy (Path.refl a) where
  toFun p := ⟨AffineMap.lineMap (b p.2 : ℂ) a (p.1 : ℝ),
    (convex_closedBall (0 : ℂ) 1).lineMap_mem (b p.2).property a.property p.1.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  map_zero_left t := by apply Subtype.ext; simp
  map_one_left t := by apply Subtype.ext; simp
  prop' s t ht := by
    rcases ht with rfl | ht
    · apply Subtype.ext
      simp
    · rw [Set.mem_singleton_iff] at ht
      subst t
      apply Subtype.ext
      simp
-- End of diskChordContraction

/-- In affine coordinates, a slice at time s is the loop scaled by 1 − s about a. -/
theorem diskChordContraction_apply {a : Metric.closedBall (0 : ℂ) 1} (b : Path a a)
    (s t : unitInterval) :
    (diskChordContraction b (s, t) : ℂ) = (1 - (s : ℝ)) • (b t : ℂ) + (s : ℝ) • (a : ℂ) :=
  AffineMap.lineMap_apply_module _ _ _
-- End of diskChordContraction_apply

/-- A disk map that agrees with a loop on a parametrized rim provides its based contraction
by composing the disk map with the chord homotopy. -/
noncomputable def diskFillingContraction {X : Type*} [TopologicalSpace X] {x : X}
    {a : Metric.closedBall (0 : ℂ) 1} (b : Path a a)
    (F : C(Metric.closedBall (0 : ℂ) 1, X)) (l : Path x x) (h : ∀ t, F (b t) = l t) :
    l.Homotopy (Path.refl x) := by
  have ha : F a = x := by simpa using h 0
  let K := diskChordContraction b
  exact {
    toFun := fun p => F (K p)
    continuous_toFun := F.continuous.comp K.continuous
    map_zero_left := fun t => by rw [K.apply_zero]; exact h t
    map_one_left := fun t => by rw [K.apply_one]; exact ha
    prop' := fun s t ht => by
      change F (K (s, t)) = l t
      rw [K.eq_fst s ht]
      exact h t }
-- End of diskFillingContraction

end DifferentialGeometry.Geometry

/-! # The projected hemisphere as a based filling of the doubled semicircle -/

namespace DifferentialGeometry.Geometry

open scoped RealInnerProductSpace

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "𝔻₀" => Metric.closedBall (0 : ℂ) 1

variable (z : Topology.SphereThree) (u : E₄) (hu : ‖u‖ = 1) (hzu : ⟪(z : E₄), u⟫ = 0)
  (v : E₄) (hv : ‖v‖ = 1) (hzv : ⟪(z : E₄), v⟫ = 0) (huv : ⟪u, v⟫ = 0)

/-- The continuous disk in projective three-space is the hemisphere followed by the projection. -/
noncomputable def projectedHemisphereDisk : C(𝔻₀, RealProjectiveThreeSpace) :=
  (⟨realProjectiveSpaceQuotientMap, realProjectiveSpaceQuotientMap_isCoveringMap.continuous⟩ :
    C(Topology.SphereThree, RealProjectiveThreeSpace)).comp
      (projectiveHemisphereDisk z u hu hzu v hv hzv huv)
-- End of projectedHemisphereDisk

/-- A particular based homotopy of the twice-traversed projective semicircle to the constant path.
It sends each chord from a boundary point to 1 through the projected hemisphere disk. -/
noncomputable def projectiveHemisphereContraction :
    let b := projectiveThreeLoop (greatSemicircleToAntipode z u hu hzu)
    (b.trans b).Homotopy (Path.refl (realProjectiveSpaceQuotientMap z)) :=
  diskFillingContraction projectiveHemisphereBoundary
    (projectedHemisphereDisk z u hu hzu v hv hzv huv) _
    (projectiveHemisphereBoundary_projection z u hu hzu v hv hzv huv)
-- End of projectiveHemisphereContraction

/-- The value of this particular contraction at time s and loop parameter t is the image of
the disk point (1 − s) exp(2πit) + s. -/
theorem projectiveHemisphereContraction_apply (s t : unitInterval) :
    let w := diskChordContraction projectiveHemisphereBoundary (s, t)
    (w : ℂ) = (1 - (s : ℝ)) • circleMap 0 1 (2 * Real.pi * (t : ℝ)) + (s : ℝ) • (1 : ℂ) ∧
      projectiveHemisphereContraction z u hu hzu v hv hzv huv (s, t) =
        realProjectiveSpaceQuotientMap (projectiveHemisphereDisk z u hu hzu v hv hzv huv w) := by
  exact ⟨diskChordContraction_apply _ _ _, rfl⟩
-- End of projectiveHemisphereContraction_apply

/-- Every projected great semicircle traversed twice bounds the projected hemisphere.
The based contracting homotopy evaluates that same disk along chords to the marked point. -/
theorem projectiveThree_semicircle_bounds_hemisphere (z : Topology.SphereThree)
    (u : EuclideanSpace ℝ (Fin 4)) (hu : ‖u‖ = 1) (hzu : ⟪(z : E₄), u⟫ = 0) :
    let b := projectiveThreeLoop (greatSemicircleToAntipode z u hu hzu)
    ∃ (v : E₄) (hv : ‖v‖ = 1) (hzv : ⟪(z : E₄), v⟫ = 0) (huv : ⟪u, v⟫ = 0),
      let F := projectedHemisphereDisk z u hu hzu v hv hzv huv
      (∀ t, F (projectiveHemisphereBoundary t) = (b.trans b) t) ∧
        ∃ H : (b.trans b).Homotopy (Path.refl (realProjectiveSpaceQuotientMap z)),
          ∀ s t, H (s, t) = F (diskChordContraction projectiveHemisphereBoundary (s, t)) := by
  obtain ⟨v, hv, hzv, huv⟩ := exists_projectiveHemispherePole z u
  exact ⟨v, hv, hzv, huv, projectiveHemisphereBoundary_projection z u hu hzu v hv hzv huv,
    projectiveHemisphereContraction z u hu hzu v hv hzv huv, fun _ _ => rfl⟩
-- End of projectiveThree_semicircle_bounds_hemisphere

end DifferentialGeometry.Geometry
