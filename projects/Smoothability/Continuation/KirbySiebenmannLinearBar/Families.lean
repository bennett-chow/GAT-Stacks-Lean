import Continuation.KirbySiebenmannClassifyingPair.Bar

/-! The subgroup of original TOP families acting by real linear equivalences on each fiber. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
universe u
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original jointly continuous and jointly invertible families whose action on each
whole original fiber is a real continuous linear automorphism. -/
def fiberLinearSubgroup (P : Type*) [TopologicalSpace P] :
    Subgroup (TopologicalHomeomorphismFamily P F) where
  carrier := {e | ∀ p : P, ∃ L : F ≃L[ℝ] F, ∀ v : F, e.homeomorph (p, v) = (p, L v)}
  one_mem' := fun _ => ⟨ContinuousLinearEquiv.refl ℝ F, fun _ => rfl⟩
  mul_mem' := by
    intro e d he hd p
    obtain ⟨A, ha⟩ := he p
    obtain ⟨B, hb⟩ := hd p
    refine ⟨B.trans A, fun v => ?_⟩
    change e.homeomorph (d.homeomorph (p, v)) = (p, A (B v))
    rw [hb, ha]
  inv_mem' := by
    intro e he p
    obtain ⟨A, ha⟩ := he p
    refine ⟨A.symm, fun v => ?_⟩
    change e.homeomorph.symm (p, v) = (p, A.symm v)
    apply e.homeomorph.injective
    rw [e.homeomorph.apply_symm_apply, ha, A.apply_symm_apply]

theorem mem_fiberLinearSubgroup_iff (e : TopologicalHomeomorphismFamily P F) :
    e ∈ fiberLinearSubgroup F P ↔
      ∀ p : P, ∃ L : F ≃L[ℝ] F, ∀ v : F, e.homeomorph (p, v) = (p, L v) := Iff.rfl

theorem pullback_mem_fiberLinearSubgroup (b : C(Q, P)) {e : TopologicalHomeomorphismFamily P F}
    (he : e ∈ fiberLinearSubgroup F P) : pullback b e ∈ fiberLinearSubgroup F Q := by
  intro q
  obtain ⟨A, ha⟩ := he (b q)
  refine ⟨A, fun v => ?_⟩
  rw [pullback_apply, ha]

/-- The actual simplicial subgroup uses ordinary pullback along every simplex operator. -/
def linearSimplicial : SimplicialObject GrpCat.{u} where
  obj n := GrpCat.of (fiberLinearSubgroup F (SimplexCategory.toTop₀.obj n.unop))
  map f := GrpCat.ofHom
    { toFun := fun e => ⟨pullback (SimplexCategory.toTop₀.map f.unop).hom e.val,
        pullback_mem_fiberLinearSubgroup F _ e.property⟩
      map_one' := Subtype.ext ((pullback (F := F) (SimplexCategory.toTop₀.map f.unop).hom).map_one)
      map_mul' := fun e d => Subtype.ext
        ((pullback (SimplexCategory.toTop₀.map f.unop).hom).map_mul e.val d.val) }
  map_id n := by
    apply GrpCat.ext
    intro e
    apply Subtype.ext
    exact congrArg (fun h : (simplicial F).obj n ⟶ (simplicial F).obj n => h e.val)
      ((simplicial F).map_id n)
  map_comp f g := by
    apply GrpCat.ext
    intro e
    apply Subtype.ext
    exact congrArg (fun h : (simplicial F).obj _ ⟶ (simplicial F).obj _ => h e.val)
      ((simplicial F).map_comp f g)

/-- Forget only the proof of linearity on the fibers, keeping the entire original family. -/
def linearSimplicialInclusion : linearSimplicial F ⟶ simplicial F where
  app n := GrpCat.ofHom (fiberLinearSubgroup F (SimplexCategory.toTop₀.obj n.unop)).subtype
  naturality _ _ _ := by
    apply GrpCat.ext
    intro _
    rfl

def fiberLinearBar : SSet.{u} := diagonalBar.obj (linearSimplicial F)

def fiberLinearBarInclusion : fiberLinearBar F ⟶ topBar F :=
  diagonalBar.map (linearSimplicialInclusion F)

end Smoothability.TopologicalHomeomorphismFamily
