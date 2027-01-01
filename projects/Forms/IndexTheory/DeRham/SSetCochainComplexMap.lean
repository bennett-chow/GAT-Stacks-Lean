import IndexTheory.DeRham.SSetCohomologyMap

/-! # Simplicial pullback as a morphism of real cochain complexes -/

noncomputable section

open CategoryTheory

namespace IndexTheory.DeRham

universe u

variable {X Y Z : SSet.{u}}

/-- The morphism of real cochain complexes induced contravariantly by a simplicial map. -/
def ssetCochainMap (φ : X ⟶ Y) : ssetCochainComplex Y ⟶ ssetCochainComplex X where
  f k := ModuleCat.ofHom (ssetCochainPullback φ k)
  comm' i j hij := by
    have hj : i + 1 = j := hij
    subst j
    rw [ssetCochainComplex_d, ssetCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact ssetCoboundary_ssetCochainPullback φ i

/-- The degreewise map is actual pullback of cochains. -/
theorem ssetCochainMap_f (φ : X ⟶ Y) (k : ℕ) :
    (ssetCochainMap φ).f k = ModuleCat.ofHom (ssetCochainPullback φ k) := rfl

@[simp] theorem ssetCochainMap_id : ssetCochainMap (𝟙 X) = 𝟙 (ssetCochainComplex X) := by
  ext k f
  rfl

theorem ssetCochainMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    ssetCochainMap (φ ≫ ψ) = ssetCochainMap ψ ≫ ssetCochainMap φ := by
  ext k f
  rfl

/-- The induced cohomology map agrees with the previously defined cocycle pullback. -/
theorem homologyMap_ssetCochainMap (φ : X ⟶ Y) (k : ℕ) :
    HomologicalComplex.homologyMap (ssetCochainMap φ) k =
      ModuleCat.ofHom (ssetCohomologyPullback φ k) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  change _ = ssetCohomologyPullback φ k (ssetCocycleClass k α)
  rw [ssetCohomologyPullback_ssetCocycleClass]
  apply (ModuleCat.mono_iff_injective ((ssetCochainComplex X).homologyι k)).mp inferInstance
  rw [ssetCocycleClass_homologyι]
  have h := congrArg (fun f => f (ssetCocycleClass k α))
    (HomologicalComplex.homologyι_naturality (ssetCochainMap φ) k)
  change _ = (HomologicalComplex.opcyclesMap (ssetCochainMap φ) k)
    ((ssetCochainComplex Y).homologyι k (ssetCocycleClass k α)) at h
  rw [ssetCocycleClass_homologyι] at h
  exact h.trans (congrArg (fun f => f α.val)
    (HomologicalComplex.p_opcyclesMap (ssetCochainMap φ) k))

end IndexTheory.DeRham
