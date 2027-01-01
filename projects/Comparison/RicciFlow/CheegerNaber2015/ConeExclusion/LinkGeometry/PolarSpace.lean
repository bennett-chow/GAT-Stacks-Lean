/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.SurfaceAtlas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Joint polar coordinates on the full regular region and their exact distance identity. -/
noncomputable section
open Metric Set WithLp
open scoped Topology
namespace Metric.SplitCone
variable {k : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)
local notation "U" => positiveRegion k Z

/-- Radial parameter for the smooth coordinates away from the axis. -/
def positiveRadius : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- Actual cylindrical coordinates, using the transverse radius. -/
def polarPoint (p : (Axes × positiveRadius) × Z) : U :=
  ⟨toLp 2 (p.1.1, EuclideanCone.ray ⟨p.1.2.val, p.1.2.property⟩ p.2),
    (mem_positiveRegion_iff _).mpr p.1.2.property⟩

theorem continuous_polarPoint : Continuous (polarPoint (k := k) (Z := Z)) := by
  let r (p : (Axes × positiveRadius) × Z) : NNReal := ⟨p.1.2.val, p.1.2.property.le⟩
  have hr : Continuous r :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).subtype_mk _
  have h := EuclideanCone.continuous_polar.comp (hr.prodMk continuous_snd)
  apply Continuous.subtype_mk
  apply (prod_continuous_toLp ..).comp
  refine continuous_fst.fst'.prodMk (h.congr fun p => ?_)
  exact EuclideanCone.ofPolar_pos p.1.2.property p.2

/-- The horizontal and radial components extracted from the ambient metric cone. -/
def axialRadial (x : U) : Axes × positiveRadius :=
  (x.val.fst, ⟨x.val.snd.radius, (mem_positiveRegion_iff x.val).mp x.property⟩)

theorem continuous_axialRadial : Continuous (axialRadial (k := k) (Z := Z)) := by
  have h := (WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin k)) (EuclideanCone Z)).comp
    (continuous_subtype_val (p := fun x => x ∈ positiveRegion k Z))
  have hr := h.dist (continuous_const (y := EuclideanCone.vertex))
  simp only [EuclideanCone.dist_vertex_right] at hr
  exact ((WithLp.continuous_fst ..).comp continuous_subtype_val).prodMk (hr.subtype_mk _)

theorem axialRadial_polarPoint (p : (Axes × positiveRadius) × Z) :
    axialRadial (polarPoint p) = p.1 := rfl

theorem bijective_polarPoint : Function.Bijective (polarPoint (k := k) (Z := Z)) := by
  constructor
  · rintro ⟨⟨a, r⟩, z⟩ ⟨⟨b, s⟩, w⟩ h
    have h₁ := congrArg axialRadial h
    have h₂ := congrArg (fun q : U => q.val.snd) h
    exact Prod.ext h₁ (EuclideanCone.ray.inj h₂).2
  · intro x
    have hr := (mem_positiveRegion_iff x.val).mp x.property
    cases h : x.val.snd with
    | vertex => simp [h, EuclideanCone.radius] at hr
    | ray r z =>
      refine ⟨((x.val.fst, ⟨r.val, r.property⟩), z), Subtype.ext ?_⟩
      apply WithLp.ofLp_injective
      exact Prod.ext rfl h.symm

/-- Global polar product homeomorphism for an arbitrary compact link. -/
def polarHomeomorph [CompactSpace Z] : ((Axes × positiveRadius) × Z) ≃ₜ U := by
  have hp : IsProperMap (polarPoint (k := k) (Z := Z)) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_polarPoint, fun K hK => ?_⟩
    have H := (hK.image continuous_axialRadial).prod (isCompact_univ (X := Z))
    apply H.of_isClosed_subset (hK.isClosed.preimage continuous_polarPoint)
    exact fun p hp => ⟨⟨polarPoint p, hp, rfl⟩, trivial⟩
  exact (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨continuous_polarPoint, hp.isClosedMap, bijective_polarPoint⟩).homeomorph _

theorem polarHomeomorph_apply [CompactSpace Z] (p : (Axes × positiveRadius) × Z) :
    polarHomeomorph p = polarPoint p := rfl

/-- In joint coordinates, the angular term is exactly the squared unit chord times
the two transverse radii. This identity retains the original distance on the limit. -/
theorem polarPoint_dist_sq (p q : (Axes × positiveRadius) × Z) :
    dist (polarPoint p) (polarPoint q) ^ 2 = dist p.1.1 q.1.1 ^ 2 +
      (p.1.2.val - q.1.2.val) ^ 2 +
        p.1.2.val * q.1.2.val * dist (unitSection k p.2) (unitSection k q.2) ^ 2 := by
  change dist (polarPoint p).val (polarPoint q).val ^ 2 = _ +
    _ + _ * dist (unitSection k p.2).val (unitSection k q.2).val ^ 2
  simp only [polarPoint, unitSection, annularCoordinates, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, Real.sqrt_one, EuclideanCone.ofPolar_pos (by norm_num : (0 : ℝ) < 1),
    prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, dist_self, zero_add, EuclideanCone.dist_ray_ray,
    coneDistance_sq (x := (p.1.2.val, p.2)) (y := (q.1.2.val, q.2))
      p.1.2.property.le q.1.2.property.le,
    coneDistance_sq (x := (1, p.2)) (y := (1, q.2)) zero_le_one zero_le_one]
  ring

end Metric.SplitCone
