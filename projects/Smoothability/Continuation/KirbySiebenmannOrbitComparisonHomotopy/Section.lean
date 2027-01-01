import Continuation.KirbySiebenmannOrbitComparisonHomotopy.JoinedLifting
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! A relative lift extending the identity TOP frame on the original PL bar. -/
noncomputable section
open CategoryTheory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem plOrbitInclusion_mono : Mono (homogeneousPLFamilyOrbitInclusion F) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro x y
  refine QuotientGroup.induction_on x fun a => ?_
  refine QuotientGroup.induction_on y fun b he => ?_
  obtain ⟨g, hg, hab⟩ := (homogeneous_orbit_eq_iff n.unop.len (simplexPLSubgroup F n.unop)
    (fun i => (a i).val) (fun i => (b i).val)).mp he
  exact (homogeneous_orbit_eq_iff n.unop.len (⊤ : Subgroup (simplexPLSubgroup F n.unop)) a b).mpr
    ⟨(⟨g, hg⟩ : simplexPLSubgroup F n.unop), trivial, fun i => Subtype.ext (hab i)⟩

/-- The identity TOP frame above each PL orbit. -/
def joinedPLSection : homogeneousFullOrbits (plSimplicial F) ⟶ joinedFrameSpace F :=
  lift (SSet.const (fun _ => (1 : (simplicial F).obj (op ⦋0⦌))) :
    homogeneousFullOrbits (plSimplicial F) ⟶ homogeneousEG (simplicial F)) (𝟙 _)

theorem joinedPLSection_snd : joinedPLSection F ≫ snd _ _ = 𝟙 _ := lift_snd _ _

theorem joinedPLSection_projection :
    joinedPLSection F ≫ joinedFrameProjection F = homogeneousPLFamilyOrbitInclusion F := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro q
  refine QuotientGroup.induction_on q fun b => ?_
  apply congrArg (QuotientGroup.mk (s := homogeneousRightSubgroup n.unop.len
    (simplexPLSubgroup F n.unop)))
  funext i
  let h := (simplicial F).map (n.unop.const ⦋0⦌ 0).op
  let y : (simplicial F).obj n := (b i).val
  exact (congrArg (· * y) h.hom.map_one).trans (one_mul y)

/-- There is a global simplicial section of the joined-frame projection agreeing
exactly with the identity TOP frame on the original PL homogeneous subspace. -/
theorem exists_joined_relative_section :
    ∃ s : topHomogeneousPLOrbits F ⟶ joinedFrameSpace F,
      homogeneousPLFamilyOrbitInclusion F ≫ s = joinedPLSection F ∧
      s ≫ joinedFrameProjection F = 𝟙 _ := by
  let p := joinedFrameProjection F
  let i := homogeneousPLFamilyOrbitInclusion F
  have sq : CommSq (joinedPLSection F) i p (𝟙 _) := ⟨by
    rw [Category.comp_id]
    exact joinedPLSection_projection F⟩
  have : sq.HasLift :=
    (joinedFrameProjection_rlp_monomorphisms F i (plOrbitInclusion_mono F)).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Smoothability.TopologicalHomeomorphismFamily
