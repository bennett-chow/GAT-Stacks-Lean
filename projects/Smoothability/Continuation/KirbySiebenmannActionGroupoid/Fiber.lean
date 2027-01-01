import Continuation.KirbySiebenmannActionGroupoid.Bar
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-! The strict fiber of the actual action-bar projection over the TOP bar vertex. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private def constantCosetChain (n : SimplexCategory) (q : topPLCosets F n) :
    ComposableArrows (topPLActionCategory F n) n.len :=
  (Functor.const _).obj (ActionCategory.objEquiv _ _ q)

/-- The constant chain at a coset uses only identity TOP labels; its object is the
original coset in the actual parameter degree. -/
def cosetToActionBar : topPLCosetSSet F ⟶ topPLActionBar F where
  app n := ↾(constantCosetChain F n.unop)
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro q
    apply CategoryTheory.Functor.ext (fun _ => rfl) (fun i j a => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The constant-coset embedding remembers the coset at its first object in every degree. -/
theorem cosetToActionBar_injective (n : SimplexCategory) :
    Function.Injective ((cosetToActionBar F).app (op n)) := by
  intro x y h
  exact congrArg (fun c : ComposableArrows (topPLActionCategory F n) n.len => (c.obj 0).back) h

private def identityBarChain (n : SimplexCategory) : (topBar F).obj (op n) :=
  (Functor.const _).obj (SingleObj.star
    (TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F))

/-- The TOP bar vertex is its original single-object identity chain in degree zero. -/
def topBarBaseVertex : (topBar F) _⦋0⦌ := identityBarChain F ⦋0⦌

omit [NormedSpace ℝ F] in
private theorem map_topBarBaseVertex (n : SimplexCategory) (f : n ⟶ ⦋0⦌) :
    (topBar F).map f.op (topBarBaseVertex F) = identityBarChain F n := by
  apply CategoryTheory.Functor.ext (fun _ => rfl) (fun i j a => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem labels_one_iff_constant (n : SimplexCategory)
    (u : ComposableArrows (topPLActionCategory F n) n.len) :
    (actionBarProjection F).app (op n) u = identityBarChain F n ↔
      ∃ q : topPLCosets F n, (cosetToActionBar F).app (op n) q = u := by
  constructor
  · intro h
    have hlabel {i j : Fin (n.len + 1)} (a : i ⟶ j) : (u.map a).hom =
        (1 : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F) :=
      congrArg (fun c : ComposableArrows
        (SingleObj (TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F)) n.len =>
          c.map a) h
    refine ⟨(u.obj 0).back, ?_⟩
    apply cosetActionFunctor_ext
    · intro j
      let a : (0 : Fin (n.len + 1)) ⟶ j := homOfLE (Fin.zero_le _)
      let g : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F := (u.map a).hom
      have hg : g = 1 := hlabel a
      have ho : g • (u.obj 0).back = (u.obj j).back := (u.map a).map_val
      exact ((congrArg (fun z : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F =>
        z • (u.obj 0).back) hg).trans (one_smul _ _)).symm.trans ho
    · intro _ _ a
      exact (hlabel a).symm
  · rintro ⟨q, rfl⟩
    exact CategoryTheory.Functor.ext (fun _ => rfl)

/-- Inside the diagonal action bar the entire strict fiber of its projection over the
TOP vertex equals the image of the original coset simplicial set. -/
theorem actionBar_identityFiber_eq_range :
    (SSet.Subcomplex.ofSimplex (topBarBaseVertex F)).preimage (actionBarProjection F) =
      SSet.Subcomplex.range (cosetToActionBar F) := by
  ext n u
  change (actionBarProjection F).app n u ∈ (SSet.Subcomplex.ofSimplex (topBarBaseVertex F)).obj n ↔
    ∃ q : topPLCosets F n.unop, (cosetToActionBar F).app n q = u
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).trans ?_
  refine Iff.trans ?_ (labels_one_iff_constant F n.unop u)
  constructor
  · rintro ⟨f, hf⟩
    exact hf.symm.trans (map_topBarBaseVertex F n.unop f)
  · intro h
    exact ⟨n.unop.const _ 0, (map_topBarBaseVertex F n.unop _).trans h.symm⟩

end Smoothability.TopologicalHomeomorphismFamily
