import IndexTheory.SpinCIndex.Applications.RelativeCochainRestriction
/-! Functor laws for the existing actual smooth relative cohomology pullback.
These laws keep the original cochains, classes, maps and support sets. -/
noncomputable section
open CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeCohomologyFunctor
open IndexTheory.DeRham
variable {E H M N P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H N]
  [TopologicalSpace P] [ChartedSpace H P]
/-- The actual identity pair map induces the identity on existing classes. -/
theorem map_id (A : Set M) (n : ℕ) :
    relCohomologyMap (I := I) id contMDiff_id (Set.mapsTo_id A) n = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨z,rfl⟩ := relCocycleClass_surjective A n a
  rw [relCohomologyMap_relCocycleClass]
  rfl

/-- Actual pair pullbacks compose contravariantly, on the original classes. -/
theorem map_comp (f : M → N) (hf : ContMDiff I I ∞ f)
    (g : N → P) (hg : ContMDiff I I ∞ g) {A : Set M} {B : Set N} {C : Set P}
    (hab : Set.MapsTo f A B) (hbc : Set.MapsTo g B C) (n : ℕ) :
    (relCohomologyMap f hf hab n).comp (relCohomologyMap g hg hbc n) =
      relCohomologyMap (g ∘ f) (hg.comp hf) (hbc.comp hab) n := by
  apply LinearMap.ext
  intro a
  obtain ⟨z,rfl⟩ := relCocycleClass_surjective C n a
  simp only [LinearMap.comp_apply,relCohomologyMap_relCocycleClass]
  rfl
/-- A genuine smooth equivalence of the specified pairs induces a bijection. -/
theorem map_bijective (e : M ≃ N) (hf : ContMDiff I I ∞ e)
    (hg : ContMDiff I I ∞ e.symm) {A : Set M} {B : Set N}
    (hab : Set.MapsTo e A B) (hba : Set.MapsTo e.symm B A) (n : ℕ) :
    Function.Bijective (relCohomologyMap e hf hab n) := by
  let f := relCohomologyMap e hf hab n
  let g := relCohomologyMap e.symm hg hba n
  have hfg : f.comp g = LinearMap.id := by
    dsimp [f,g]
    rw [map_comp]
    convert map_id I A n using 1
    simp only [Function.comp_def,Equiv.symm_apply_apply]
    rfl
  have hgf : g.comp f = LinearMap.id := by
    dsimp [f,g]
    rw [map_comp]
    convert map_id I B n using 1
    simp only [Function.comp_def,Equiv.apply_symm_apply]
    rfl
  change Function.Bijective f
  constructor
  · intro a b h
    exact (LinearMap.congr_fun hgf a).symm.trans
      ((congrArg g h).trans (LinearMap.congr_fun hgf b))
  · intro a
    exact ⟨g a,LinearMap.congr_fun hfg a⟩

/-- Empty actual ambient spaces have zero relative smooth cohomology in every degree. -/
theorem empty_subsingleton [IsEmpty M] (A : Set M) (n : ℕ) :
    Subsingleton (relCohomology I M A n) := by
  have : IsEmpty (SmoothSimplex I M n) := ⟨fun σ => isEmptyElim (σ.val ⟨0, by simp [stdSimplexAff]⟩)⟩
  have : Subsingleton (relCocycles I M A n) := inferInstance
  exact (relCocycleClass_surjective A n).subsingleton

end IndexTheory.SpinCIndex.RelativeCohomologyFunctor
