import Continuation.KirbySiebenmannAtlasHomotopy.Refinement

/-! Reindex each chart slot of the original topological Čech nerve independently. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set
open scoped Simplicial
namespace Smoothability
universe u
variable {B : TopCat.{u}} {κ ι : Type u}
variable (W : κ → Opens B) (U : ι → Opens B)

private theorem sigma_component_ext {a b : Σ i, U i}
    (hi : a.1 = b.1) (hb : a.2.val = b.2.val) : a = b := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext hb)

theorem cechNervePoint_ext_base_indices (n : ℕ) {a b : CechNerveSpace U n}
    (hb : cechNerveBase U n a = cechNerveBase U n b)
    (hi : ∀ i, (cechNerveComponent U n i a).1 = (cechNerveComponent U n i b).1) : a = b := by
  apply Concrete.limit_ext
  intro j
  cases j with
  | none => exact hb
  | some i =>
    apply sigma_component_ext U (hi i)
    exact (cechNerveComponent_base U n i a).trans (hb.trans (cechNerveComponent_base U n i b).symm)

variable (n : ℕ) (r : Fin (n + 1) → κ → ι) (h : ∀ k i, W i ≤ U (r k i))

/-- The actual nerve map with a separately selected refinement at each vertex; its
components use the original maps of cover arrows. -/
def cechMixedNerveMap : CechNerveSpace W n ⟶ CechNerveSpace U n :=
  let d (i : Fin (n + 1)) := cechCoveredNerveMap W U (𝟙 B) (r i) (fun j _ hj => h i j hj) n
  WidePullback.lift (cechNerveBase W n) (fun i => d i ≫ cechNerveComponent U n i) (fun i => by
    rw [Category.assoc]
    change d i ≫ (cechNerveComponent U n i ≫ TauCeti.TopCat.openCoverMap U) = _
    rw [show cechNerveComponent U n i ≫ TauCeti.TopCat.openCoverMap U =
      cechNerveBase U n from WidePullback.π_arrow _ i]
    apply ConcreteCategory.hom_ext
    intro x
    exact cechCoveredNerveMap_base W U (𝟙 B) (r i) _ n x)

theorem cechMixedNerveMap_base (x : CechNerveSpace W n) :
    cechNerveBase U n (cechMixedNerveMap W U n r h x) = cechNerveBase W n x :=
  ConcreteCategory.congr_hom (WidePullback.lift_base _ _ _ _) x

theorem cechMixedNerveMap_index (i : Fin (n + 1)) (x : CechNerveSpace W n) :
    (cechNerveComponent U n i (cechMixedNerveMap W U n r h x)).1 =
      r i (cechNerveComponent W n i x).1 := by
  let d := cechCoveredNerveMap W U (𝟙 B) (r i) (fun j _ hj => h i j hj) n
  have he : cechNerveComponent U n i (cechMixedNerveMap W U n r h x) =
      cechNerveComponent U n i (d x) :=
    ConcreteCategory.congr_hom (WidePullback.lift_π _ _ _ _ _) x
  exact (congrArg Sigma.fst he).trans (cechCoveredNerveMap_index W U (𝟙 B) (r i) _ n i x)

end Smoothability
