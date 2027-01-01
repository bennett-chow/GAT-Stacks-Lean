/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.GroupTheory.PushoutI
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.FunProp

/-! # Spheres in a meridional filling

The product-boundary calculation gives the two faces of a filled surface
product and the sphere made from an arc and two meridian disks. We also
compute the group pushout associated to gluing the regular fiber to a
meridian. The geometric cutting of the two arcs is explained in the book.
-/

set_option autoImplicit false
noncomputable section
open Set Metric NormedSpace

namespace RicciFlow.Geometrization.MeridionalFillingSpheres

/-- The product-boundary formula for closed domains. For a surface domain and
a disk it gives the two pieces of the meridional filling. -/
theorem boundary_of_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Set X} {D : Set Y} (hF : IsClosed F) (hD : IsClosed D) :
    frontier (F ×ˢ D) = F ×ˢ frontier D ∪ frontier F ×ˢ D := by
  rw [frontier_prod_eq, hF.closure_eq, hD.closure_eq]

/-- The annulus of an arc and the two endpoint disks are one cylinder boundary. -/
def arcSphere : Set (ℝ × ℂ) :=
  Icc (-1 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1 ∪ {(-1 : ℝ), 1} ×ˢ closedBall (0 : ℂ) 1

theorem arcSphere_eq_max_sphere : arcSphere = sphere (0 : ℝ × ℂ) 1 := by
  rw [sphere_prod]
  simp [arcSphere, Real.sphere_eq_pair (0 : ℝ) zero_le_one, Real.closedBall_eq_Icc, union_comm]

/-- The two cylindrical faces really intersect along their two rim circles. -/
theorem common_rims :
    (Icc (-1 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) ∩ ({(-1 : ℝ), 1} ×ˢ closedBall (0 : ℂ) 1) =
    {(-1 : ℝ), 1} ×ˢ sphere (0 : ℂ) 1 := by
  ext ⟨s,z⟩
  simp only [mem_inter_iff, mem_prod]
  constructor
  · exact fun ⟨⟨_,hz⟩,⟨hs,_⟩⟩ => ⟨hs,hz⟩
  · rintro ⟨hs, hz⟩
    rcases hs with h | h
    · subst s
      exact ⟨⟨by norm_num, hz⟩, ⟨by simp, sphere_subset_closedBall hz⟩⟩
    · obtain rfl := mem_singleton_iff.mp h
      exact ⟨⟨by norm_num, hz⟩, ⟨by simp, sphere_subset_closedBall hz⟩⟩

section ChangeNorm
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ E] in
private theorem unit_ne_zero (x : sphere (0 : E) 1) : (x : E) ≠ 0 := by
  have h := mem_sphere_zero_iff_norm.mp x.property
  intro hz
  simp [hz] at h

private def direction (A : E ≃L[ℝ] V) (x : sphere (0 : E) 1) : sphere (0 : V) 1 :=
  ⟨normalize (A x), mem_sphere_zero_iff_norm.mpr (norm_normalize (by
    intro h
    have hx := unit_ne_zero x
    exact hx (A.injective (h.trans A.map_zero.symm))))⟩

private theorem direction_inverse (A : E ≃L[ℝ] V) (x : sphere (0 : E) 1) :
    direction A.symm (direction A x) = x := by
  apply Subtype.ext
  change normalize (A.symm (normalize (A x))) = (x : E)
  have hx : A x ≠ 0 := fun h =>
    unit_ne_zero x (A.injective (h.trans A.map_zero.symm))
  change normalize (A.symm (‖A x‖⁻¹ • A x)) = _
  rw [map_smul, A.symm_apply_apply, normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx))]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)

private theorem direction_continuous (A : E ≃L[ℝ] V) : Continuous (direction A) := by
  apply Continuous.subtype_mk
  change Continuous fun x : sphere (0 : E) 1 => ‖A x‖⁻¹ • A x
  apply Continuous.smul _ (A.continuous.comp continuous_subtype_val)
  apply Continuous.inv₀ (A.continuous.comp continuous_subtype_val).norm
  intro x
  apply norm_ne_zero_iff.mpr
  exact fun h => unit_ne_zero x
    (A.injective (h.trans A.map_zero.symm))

/-- Change the measuring norm and project radially to the new unit sphere. -/
def radialHomeomorph (A : E ≃L[ℝ] V) : sphere (0 : E) 1 ≃ₜ sphere (0 : V) 1 where
  toFun := direction A
  invFun := direction A.symm
  left_inv := direction_inverse A
  right_inv := direction_inverse A.symm
  continuous_toFun := direction_continuous A
  continuous_invFun := direction_continuous A.symm

end ChangeNorm

/-- The capped annulus is the round unit sphere in the Euclidean product of
a real line and a complex plane; this is an actual homeomorphism of spaces. -/
def cappedAnnulusHomeomorph : arcSphere ≃ₜ sphere (0 : WithLp 2 (ℝ × ℂ)) 1 :=
  (Homeomorph.setCongr arcSphere_eq_max_sphere).trans
    (radialHomeomorph (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).symm)

theorem capped_annulus_is_round_sphere :
    Nonempty (arcSphere ≃ₜ sphere (0 : WithLp 2 (ℝ × ℂ)) 1) := by
  exact ⟨cappedAnnulusHomeomorph⟩

section GroupCalculation
abbrev Winding := Multiplicative ℤ
inductive Side | page | solid deriving DecidableEq, Inhabited

variable (G : Type) [Group G]

private def piece : Side → Type _
  | .page => G × Winding
  | .solid => Winding

private instance (i : Side) : Group (piece G i) := by
  cases i
  · exact inferInstanceAs (Group (G × Winding))
  · exact inferInstanceAs (Group Winding)

/-- A winding around the boundary of the page represents c; the angular
coordinate of the filling disk is the regular circle fiber. -/
private def inclusion (c : G) : (i : Side) → Winding × Winding →* piece G i
  | .page => ((zpowersHom G c).comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _)
  | .solid => MonoidHom.fst _ _

/-- The group pushout of the two explicit boundary homomorphisms. -/
def FilledGroup (c : G) := Monoid.PushoutI (inclusion G c)

instance (c : G) : Group (FilledGroup G c) := inferInstanceAs (Group (Monoid.PushoutI _))

private def localGroups (c : G) : (i : Side) → piece G i →* G
  | .page => MonoidHom.fst G Winding
  | .solid => zpowersHom G c

private def readPage (c : G) : FilledGroup G c →* G :=
  Monoid.PushoutI.lift (localGroups G c) ((zpowersHom G c).comp (MonoidHom.fst _ _))
    (by intro i; cases i <;> rfl)

private def keepPage (c : G) : G →* FilledGroup G c :=
  (Monoid.PushoutI.of (φ := inclusion G c) Side.page).comp (MonoidHom.inl G Winding)

/-- The product block's actual map into the filled group. -/
def pageInclusion (c : G) : G × Winding →* FilledGroup G c :=
  Monoid.PushoutI.of (φ := inclusion G c) Side.page

private theorem read_of (c : G) (i : Side) (x : piece G i) :
    readPage G c (Monoid.PushoutI.of (φ := inclusion G c) i x) = localGroups G c i x :=
  Monoid.PushoutI.lift_of _ _ _ x

/-- The regular fiber of the page becomes trivial after meridional filling. -/
theorem regular_fiber_dies (c : G) (n : Winding) :
    pageInclusion G c (1, n) = 1 := by
  have h := (Monoid.PushoutI.of_apply_eq_base (inclusion G c) .page (1,n)).trans
    (Monoid.PushoutI.of_apply_eq_base (inclusion G c) .solid (1,n)).symm
  have hpage : inclusion G c .page (1,n) = (1,n) := by
    change (((zpowersHom G c) 1), n) = (1, n)
    rw [map_one]
  have hsolid : inclusion G c .solid (1,n) = 1 := rfl
  rw [hpage, hsolid, map_one] at h
  exact h

private theorem solid_generator (c : G) (n : Winding) :
    (Monoid.PushoutI.of (φ := inclusion G c) .solid) n =
      keepPage G c ((zpowersHom G c) n) := by
  exact (Monoid.PushoutI.of_apply_eq_base (inclusion G c) .solid (n,1)).trans
    (Monoid.PushoutI.of_apply_eq_base (inclusion G c) .page (n,1)).symm

private theorem read_keep (c : G) :
    (readPage G c).comp (keepPage G c) = MonoidHom.id G := by
  apply MonoidHom.ext
  intro g
  change readPage G c (Monoid.PushoutI.of (φ := inclusion G c) .page (g,1)) = g
  exact read_of G c .page (g,1)

private theorem keep_read (c : G) :
    (keepPage G c).comp (readPage G c) = MonoidHom.id (FilledGroup G c) := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | page =>
      apply MonoidHom.ext
      intro p
      rcases p with ⟨g,n⟩
      change keepPage G c (readPage G c (Monoid.PushoutI.of (φ := inclusion G c) .page (g,n))) =
        pageInclusion G c (g,n)
      refine (congrArg (keepPage G c) (read_of G c .page (g,n))).trans ?_
      change pageInclusion G c (g,1) = pageInclusion G c (g,n)
      calc
        _ = pageInclusion G c (g,1) * pageInclusion G c (1,n) := by
          rw [regular_fiber_dies, mul_one]
        _ = pageInclusion G c ((g,1) * (1,n)) := ((pageInclusion G c).map_mul _ _).symm
        _ = _ := by simp
    | solid =>
      apply MonoidHom.ext
      intro n
      change keepPage G c (readPage G c (Monoid.PushoutI.of (φ := inclusion G c) .solid n)) =
        Monoid.PushoutI.of (φ := inclusion G c) .solid n
      rw [read_of]
      exact (solid_generator G c n).symm

/-- The full pushout is the surface group, with the boundary word c arbitrary. -/
def filledGroupEquiv (c : G) : FilledGroup G c ≃* G where
  toFun := readPage G c
  invFun := keepPage G c
  left_inv := DFunLike.congr_fun (keep_read G c)
  right_inv := DFunLike.congr_fun (read_keep G c)
  map_mul' := (readPage G c).map_mul

/-- Read the surviving class of a product loop after filling. -/
theorem filled_page_loop (c g : G) (n : Winding) :
    filledGroupEquiv G c (pageInclusion G c (g,n)) = g := by
  exact read_of G c .page (g,n)

end GroupCalculation

abbrev PageGroup := FreeGroup (Fin 2)

/-- A boundary orientation on the punctured torus gives this commutator word. -/
def boundaryWord : PageGroup :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- The explicit meridional pushout has free group of rank two in the example. -/
theorem punctured_torus_group :
    Nonempty (FilledGroup PageGroup boundaryWord ≃* FreeGroup (Fin 2)) := by
  exact ⟨filledGroupEquiv PageGroup boundaryWord⟩

#print axioms boundary_of_product
#print axioms arcSphere_eq_max_sphere
#print axioms common_rims
#print axioms radialHomeomorph
#print axioms cappedAnnulusHomeomorph
#print axioms capped_annulus_is_round_sphere
#print axioms regular_fiber_dies
#print axioms filledGroupEquiv
#print axioms filled_page_loop
#print axioms punctured_torus_group

end RicciFlow.Geometrization.MeridionalFillingSpheres
