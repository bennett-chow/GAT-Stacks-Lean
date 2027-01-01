/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FunProp

/-! # Untwisting a disk bundle over a circle

An isotopy of a compact fiber untwists the actual mapping torus. We apply
the quotient map to a half-turn of the closed complex disk, distinguishing
the rim of each disk and a longitudinal circle in the product coordinates.
-/

set_option autoImplicit false
noncomputable section

open Set unitInterval
open scoped unitInterval Topology

namespace RicciFlow.Geometrization.DiskBundleUntwisting

abbrev Base := AddCircle (1 : ℝ)

/-- One gluing generator, from the last cross-section to the first. -/
inductive Ends {X : Type*} (f : X → X) : (X × I) → (X × I) → Prop
  | join (x : X) : Ends f (x, 1) (f x, 0)

/-- The quotient carries its usual quotient topology. -/
abbrev MappingTorus {X : Type*} (f : X → X) := Quot (Ends f)

section Isotopy

variable {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (H : I → X ≃ₜ X)
  (h₀ : H 0 = Homeomorph.refl X) (h₁ : H 1 = f)

/-- Product coordinates on the cut-open cylinder. -/
def cylinderMap (p : X × I) : X × Base := (H p.2 p.1, ((p.2 : ℝ) : Base))

include h₀ h₁ in
/-- The two representatives of every seam point give the same product coordinates. -/
theorem endpoints_agree (x : X) :
    cylinderMap H (x, 1) = cylinderMap H (f x, 0) := by
  apply Prod.ext
  · simp [cylinderMap, h₀, h₁]
  · change ((1 : ℝ) : Base) = ((0 : ℝ) : Base)
    simp [AddCircle.coe_period]

/-- The actual map out of the glued space. -/
def untwist : MappingTorus f → X × Base :=
  Quot.lift (cylinderMap H) fun _ _ h => by
    cases h with | join x => exact endpoints_agree f H h₀ h₁ x

private def lower (p : X × I) : X × I :=
  if p.2 = 1 then (f p.1, 0) else p

private theorem lower_in_quotient (p : X × I) :
    Quot.mk (Ends f) p = Quot.mk (Ends f) (lower f p) := by
  rcases p with ⟨x, t⟩
  by_cases ht : t = 1
  · subst t
    simpa [lower] using Quot.sound (Ends.join (f := (f : X → X)) x)
  · simp [lower, ht]

private theorem lower_time (p : X × I) : ((lower f p).2 : ℝ) ∈ Ico 0 (0 + 1) := by
  by_cases ht : p.2 = 1
  · simp [lower, ht]
  · have hval : (p.2 : ℝ) ≠ 1 := fun heq => ht (Subtype.ext heq)
    simpa [lower, ht] using And.intro p.2.property.1 (lt_of_le_of_ne p.2.property.2 hval)

/-- The same fiber and angle in the product determine a unique glued point. -/
theorem untwist_injective : Function.Injective (untwist f H h₀ h₁) := by
  intro a b hab
  obtain ⟨p, rfl⟩ := Quot.exists_rep a
  obtain ⟨q, rfl⟩ := Quot.exists_rep b
  have hcoord : cylinderMap H (lower f p) = cylinderMap H (lower f q) := by
    change untwist f H h₀ h₁ (Quot.mk _ (lower f p)) =
      untwist f H h₀ h₁ (Quot.mk _ (lower f q))
    rwa [← lower_in_quotient, ← lower_in_quotient]
  have htime : (lower f p).2 = (lower f q).2 :=
    Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (lower_time f p) (lower_time f q)).mp
      (congrArg Prod.snd hcoord))
  have hfirst := congrArg Prod.fst hcoord
  change H (lower f p).2 (lower f p).1 = H (lower f q).2 (lower f q).1 at hfirst
  rw [htime] at hfirst
  have hpq : lower f p = lower f q :=
    Prod.ext ((H (lower f q).2).injective hfirst) htime
  exact (lower_in_quotient f p).trans ((congrArg (Quot.mk _) hpq).trans
    (lower_in_quotient f q).symm)

/-- For any target angle, choose a representative t and use the inverse slice map. -/
theorem untwist_surjective : Function.Surjective (untwist f H h₀ h₁) := by
  rintro ⟨x, θ⟩
  have hi : θ ∈ ((↑) : ℝ → Base) '' Icc (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨s, hs, hθ⟩ := hi
  let t : I := ⟨s, by simpa using hs⟩
  refine ⟨Quot.mk _ ((H t).symm x, t), ?_⟩
  change ((H t) ((H t).symm x), ((t : ℝ) : Base)) = (x, θ)
  exact Prod.ext ((H t).apply_symm_apply x) hθ

/-- For a compact Hausdorff fiber, the explicit quotient map is a homeomorphism. -/
theorem untwist_isHomeomorph [CompactSpace X] [T2Space X]
    (hc : Continuous fun p : X × I => H p.2 p.1) :
    IsHomeomorph (untwist f H h₀ h₁) := by
  apply isHomeomorph_iff_continuous_bijective.mpr
  constructor
  · apply continuous_quot_lift
    exact hc.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtype_val.comp continuous_snd))
  · exact ⟨untwist_injective f H h₀ h₁, untwist_surjective f H h₀ h₁⟩

end Isotopy

abbrev Disk := Metric.closedBall (0 : ℂ) 1

/-- Multiplication by a unit complex number on the actual closed disk. -/
def rotate (a : Circle) : Disk ≃ₜ Disk :=
  (rotation a).toHomeomorph.subtype fun z => by
    simp [Metric.mem_closedBall, dist_zero_right]

/-- The continuously rotating marking used in the half-turn picture. -/
def marking (t : I) := rotate (Circle.exp (Real.pi * t))

theorem marking_zero : marking 0 = Homeomorph.refl Disk := by
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  change (Circle.exp (Real.pi * (0 : I)) : ℂ) * (z : ℂ) = z
  simp

/-- Gluing at the last disk exchanges the two ends of every diameter. -/
theorem marking_one (z : Disk) : (marking 1 z : ℂ) = -(z : ℂ) := by
  change (Circle.exp (Real.pi * (1 : I)) : ℂ) * (z : ℂ) = -(z : ℂ)
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- For the pictured disk the map into closed-disk times circle is a homeomorphism. -/
theorem half_turn_solid_torus :
    IsHomeomorph (untwist (marking 1) marking marking_zero rfl) := by
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply untwist_isHomeomorph
  apply Continuous.subtype_mk
  change Continuous fun p : Disk × I =>
    (Circle.exp (Real.pi * (p.2 : ℝ)) : ℂ) * (p.1 : ℂ)
  fun_prop

/-- The uncut meridian disk at a fixed base time. Its boundary is the observed rim. -/
def meridianDisk (t : I) (z : Disk) : MappingTorus (marking 1) :=
  Quot.mk _ (z, t)

/-- The whole meridian disk continuously fills the rim in the glued space, at one base angle. -/
theorem meridian_extends (t : I) :
    Continuous (meridianDisk t) ∧ ∀ z, (untwist (marking 1) marking marking_zero rfl
      (meridianDisk t z)).2 = ((t : ℝ) : Base) := by
  exact ⟨continuous_quot_mk.comp (continuous_id.prodMk continuous_const), fun _ => rfl⟩

/-- The path obtained by holding the untwisted disk coordinate fixed. -/
def longitude (z : Disk) (t : I) : MappingTorus (marking 1) :=
  Quot.mk _ ((marking t).symm z, t)

/-- The inverse rotation in the cylinder becomes a single turn of the base circle. -/
theorem longitude_in_product (z : Disk) (t : I) :
    untwist (marking 1) marking marking_zero rfl (longitude z t) = (z, ((t : ℝ) : Base)) := by
  exact Prod.ext ((marking t).apply_symm_apply z) rfl

/-- The two ends of the pictured longitude are genuinely equal in the mapping torus. -/
theorem longitude_closes (z : Disk) : longitude z 1 = longitude z 0 := by
  apply half_turn_solid_torus.injective
  rw [longitude_in_product, longitude_in_product]
  change (z, ((1 : ℝ) : Base)) = (z, ((0 : ℝ) : Base))
  simp [AddCircle.coe_period]

#print axioms endpoints_agree
#print axioms untwist_injective
#print axioms untwist_surjective
#print axioms untwist_isHomeomorph
#print axioms marking_zero
#print axioms marking_one
#print axioms half_turn_solid_torus
#print axioms meridian_extends
#print axioms longitude_in_product
#print axioms longitude_closes

end RicciFlow.Geometrization.DiskBundleUntwisting
