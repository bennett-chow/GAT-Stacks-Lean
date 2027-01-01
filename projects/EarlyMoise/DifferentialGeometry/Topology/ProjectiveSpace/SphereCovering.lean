import DifferentialGeometry.Topology.ProjectiveSpace.SphereQuotient
import DifferentialGeometry.Topology.ProjectiveSpace.Real
import Mathlib.Data.Set.Card
import Mathlib.Topology.ContinuousMap.Basic

open Set Metric Topology
noncomputable section
namespace DifferentialGeometry.ProjectiveSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isQuotientCoveringMap_sphereProjection :
    IsQuotientCoveringMap (sphereProjection (E := E))
      (realProjectiveSpaceAntipodalGroup E) where
  __ := isQuotientMap_sphereProjection
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    intro x y
    have h : sphereProjection x = sphereProjection y ↔
        realProjectiveSpaceQuotientMap x = realProjectiveSpaceQuotientMap y := by
      rw [sphereProjection_eq_iff, realProjectiveSpaceQuotientMap_eq_iff]
      exact or_congr Iff.rfl Subtype.ext_iff
    exact h.trans Quotient.eq''
  disjoint x := by
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ :=
      t2_separation (ne_neg_of_mem_unit_sphere ℝ x)
    refine ⟨U ∩ (Neg.neg ⁻¹' V),
      (hU.inter (hV.preimage continuous_neg)).mem_nhds ⟨hxU, hxV⟩, ?_⟩
    intro g hg
    rcases realProjectiveSpaceAntipodalGroup_eq_one_or_generator g with h | h
    · exact Subtype.ext h
    · exfalso
      obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := hg
      have hgw : g • w = -w := by
        change g.val w = -w
        rw [h]
        rfl
      exact Set.disjoint_left.mp hUV (by simpa only [hgw] using hz.1) hw.2

theorem isCoveringMap_sphereProjection :
    IsCoveringMap (sphereProjection (E := E)) :=
  isQuotientCoveringMap_sphereProjection.isCoveringMap

theorem fiber_sphereProjection (x : sphere (0 : E) 1) :
    sphereProjection ⁻¹' {sphereProjection x} = {x, -x} := by
  ext y
  simp only [mem_preimage, mem_singleton_iff, sphereProjection_eq_iff, mem_insert_iff]

theorem natCard_fiber_sphereProjection (y : Projectivization ℝ E) :
    Nat.card (sphereProjection ⁻¹' {y}) = 2 := by
  obtain ⟨x, rfl⟩ := sphereProjection_surjective y
  rw [Nat.card_coe_set_eq, fiber_sphereProjection]
  exact Set.ncard_pair (ne_neg_of_mem_unit_sphere ℝ x)

variable (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) (hf : ∀ x, f (-x) = -f x)

include hf in
private theorem sphereProjection_comp_factorsThrough :
    Function.FactorsThrough
      ((⟨sphereProjection, continuous_sphereProjection⟩ :
        C(sphere (0 : F) 1, Projectivization ℝ F)).comp f)
      (⟨sphereProjection, continuous_sphereProjection⟩ :
        C(sphere (0 : E) 1, Projectivization ℝ E)) := by
  intro x y h
  change sphereProjection (f x) = sphereProjection (f y)
  rcases (sphereProjection_eq_iff x y).mp h with rfl | hxy
  · rfl
  · apply (sphereProjection_eq_iff _ _).mpr
    exact Or.inr (by rw [hxy, hf])

def mapOfOddSphereMap : C(Projectivization ℝ E, Projectivization ℝ F) :=
  IsQuotientMap.lift (f := ⟨sphereProjection, continuous_sphereProjection⟩)
    (isQuotientMap_sphereProjection (E := E))
    ((⟨sphereProjection, continuous_sphereProjection⟩ :
      C(sphere (0 : F) 1, Projectivization ℝ F)).comp f)
    (sphereProjection_comp_factorsThrough f hf)

@[simp]
theorem mapOfOddSphereMap_sphereProjection (x : sphere (0 : E) 1) :
    mapOfOddSphereMap f hf (sphereProjection x) = sphereProjection (f x) :=
  ContinuousMap.congr_fun
    (IsQuotientMap.lift_comp (f := ⟨sphereProjection, continuous_sphereProjection⟩)
      (isQuotientMap_sphereProjection (E := E)) _
      (sphereProjection_comp_factorsThrough f hf)) x

def fiberMapOfOddSphereMap (y : Projectivization ℝ E) :
    sphereProjection ⁻¹' {y} →
      sphereProjection ⁻¹' {mapOfOddSphereMap f hf y} :=
  fun x => ⟨f x, by
    change sphereProjection (f x.val) = mapOfOddSphereMap f hf y
    rw [← mapOfOddSphereMap_sphereProjection f hf x.val, x.property]⟩

theorem fiberMapOfOddSphereMap_bijective (y : Projectivization ℝ E) :
    Function.Bijective (fiberMapOfOddSphereMap f hf y) := by
  constructor
  · intro x z hxz
    have hproj : sphereProjection x.val = sphereProjection z.val := x.property.trans z.property.symm
    rcases (sphereProjection_eq_iff _ _).mp hproj with h | h
    · exact Subtype.ext h
    · exfalso
      have heq : f x.val = f z.val := congrArg Subtype.val hxz
      have hneg : f x.val = -f z.val := by rw [h, hf]
      exact ne_neg_of_mem_unit_sphere ℝ (f z.val) (heq.symm.trans hneg)
  · obtain ⟨x, rfl⟩ := sphereProjection_surjective y
    intro z
    have hz : sphereProjection z.val = sphereProjection (f x) := by
      rw [← mapOfOddSphereMap_sphereProjection f hf x]
      exact z.property
    rcases (sphereProjection_eq_iff _ _).mp hz with h | h
    · exact ⟨⟨x, rfl⟩, Subtype.ext h.symm⟩
    · refine ⟨⟨-x, (sphereProjection_eq_iff _ _).mpr (Or.inr rfl)⟩, ?_⟩
      apply Subtype.ext
      exact (hf x).trans h.symm

end DifferentialGeometry.ProjectiveSpace
