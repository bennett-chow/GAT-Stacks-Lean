import IndexTheory.DeRham.SSetCochainComplexMap
import IndexTheory.DeRham.SSetRelativeCohomologyMap
import Mathlib.Algebra.Homology.ConcreteCategory

/-! # The long exact sequence of real cohomology of a simplicial pair

Restriction to the smaller simplicial set is surjective on cochains: a function on its
simplices extends to the ambient simplices because the pair inclusion is a monomorphism.
The resulting short exact sequence gives the connecting map and all three exactness sites.
-/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

/-- Restriction along a simplicial monomorphism is surjective on real cochains. -/
theorem ssetCochainPullback_surjective_of_mono {X Y : SSet.{u}} (φ : X ⟶ Y)
    [Mono φ] (k : ℕ) : Function.Surjective (ssetCochainPullback φ k) := by
  intro f
  have hφ : Function.Injective (φ.app (Opposite.op ⦋k⦌)) :=
    (CategoryTheory.mono_iff_injective _).mp inferInstance
  refine ⟨Function.extend (φ.app _) f 0, ?_⟩
  funext σ
  exact hφ.extend_apply f 0 σ

/-- A relative cochain restricts to zero on the subspace. -/
theorem ssetRelativeCochainInclusion_comp (P : SSetPair.{u}) :
    ssetRelativeCochainInclusion P ≫ ssetCochainMap P.hom = 0 := by
  ext k α
  exact α.2

/-- The short complex of relative cochains, absolute cochains and restricted cochains. -/
def ssetRelativeCochainSequence (P : SSetPair.{u}) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℝ) ℕ) :=
  ShortComplex.mk (ssetRelativeCochainInclusion P) (ssetCochainMap P.hom)
    (ssetRelativeCochainInclusion_comp P)

/-- The cochain sequence of a simplicial pair is short exact. -/
theorem ssetRelativeCochainSequence_shortExact (P : SSetPair.{u}) :
    (ssetRelativeCochainSequence P).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro f hf
    exact ⟨⟨f, hf⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr (ssetCochainPullback_surjective_of_mono P.hom k)

/-- The relative inclusion is natural as a map of cochain complexes. -/
theorem ssetRelativeCochainMap_inclusion {P Q : SSetPair.{u}} (φ : P ⟶ Q) :
    ssetRelativeCochainMap φ ≫ ssetRelativeCochainInclusion P =
      ssetRelativeCochainInclusion Q ≫ ssetCochainMap φ.hom.right := by
  ext k α
  rfl

/-- A map of pairs induces a morphism of the cochain short exact sequences. -/
def ssetRelativeCochainSequenceMap {P Q : SSetPair.{u}} (φ : P ⟶ Q) :
    ssetRelativeCochainSequence Q ⟶ ssetRelativeCochainSequence P where
  τ₁ := ssetRelativeCochainMap φ
  τ₂ := ssetCochainMap φ.hom.right
  τ₃ := ssetCochainMap φ.hom.left
  comm₁₂ := ssetRelativeCochainMap_inclusion φ
  comm₂₃ := by
    change ssetCochainMap φ.hom.right ≫ ssetCochainMap P.hom =
      ssetCochainMap Q.hom ≫ ssetCochainMap φ.hom.left
    rw [← ssetCochainMap_comp, ← ssetCochainMap_comp]
    have h : φ.hom.left ≫ Q.hom = P.hom ≫ φ.hom.right := φ.hom.w
    exact congrArg ssetCochainMap h.symm

@[simp] theorem ssetRelativeCochainSequenceMap_id (P : SSetPair.{u}) :
    ssetRelativeCochainSequenceMap (𝟙 P) = 𝟙 (ssetRelativeCochainSequence P) := by
  apply ShortComplex.hom_ext
  · exact ssetRelativeCochainMap_id
  · exact ssetCochainMap_id
  · exact ssetCochainMap_id

theorem ssetRelativeCochainSequenceMap_comp {P Q R : SSetPair.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    ssetRelativeCochainSequenceMap (φ ≫ ψ) =
      ssetRelativeCochainSequenceMap ψ ≫ ssetRelativeCochainSequenceMap φ := by
  apply ShortComplex.hom_ext
  · exact ssetRelativeCochainMap_comp φ ψ
  · exact ssetCochainMap_comp φ.hom.right ψ.hom.right
  · exact ssetCochainMap_comp φ.hom.left ψ.hom.left

/-- The connecting map from subspace cohomology to relative cohomology. -/
def ssetRelativeCohomologyConnecting (P : SSetPair.{u}) (k : ℕ) :
    ssetCohomology P.left k →ₗ[ℝ] ssetRelativeCohomology P (k + 1) :=
  ((ssetRelativeCochainSequence_shortExact P).δ k (k + 1) (by simp)).hom

/-- The connecting map commutes with pullback of pairs. -/
theorem ssetRelativeCohomologyConnecting_natural {P Q : SSetPair.{u}} (φ : P ⟶ Q) (k : ℕ) :
    (ssetRelativeCohomologyPullback φ (k + 1)).comp (ssetRelativeCohomologyConnecting Q k) =
      (ssetRelativeCohomologyConnecting P k).comp (ssetCohomologyPullback φ.hom.left k) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (ssetRelativeCochainSequenceMap φ) (ssetRelativeCochainSequence_shortExact Q)
    (ssetRelativeCochainSequence_shortExact P) k (k + 1) (by simp)
  change _ ≫ HomologicalComplex.homologyMap (ssetRelativeCochainMap φ) (k + 1) =
    HomologicalComplex.homologyMap (ssetCochainMap φ.hom.left) k ≫ _ at h
  rw [homologyMap_ssetCochainMap] at h
  exact congrArg ModuleCat.Hom.hom h

/-- Compute the connecting homomorphism by extending a cocycle and taking its coboundary. -/
theorem ssetRelativeCohomologyConnecting_class (P : SSetPair.{u}) (k : ℕ)
    (α : (ssetCoboundary P.left k).ker) (f : SSetCochain P.right k)
    (hf : ssetCochainPullback P.hom k f = α.val)
    (β : (ssetRelativeCoboundary P (k + 1)).ker)
    (hβ : β.val.val = ssetCoboundary P.right k f) :
    ssetRelativeCohomologyConnecting P k (ssetCocycleClass k α) =
      ssetRelativeCocycleClass P (k + 1) β := by
  let K := ssetCochainComplex P.left
  let L := ssetRelativeCochainComplex P
  have hα : K.d k (k + 1) α.val = 0 := by
    rw [ssetCochainComplex_d]
    exact α.2
  have hβ' : (ssetRelativeCochainSequence P).f.f (k + 1) β.val =
      (ssetCochainComplex P.right).d k (k + 1) f := by
    rw [ssetCochainComplex_d]
    exact hβ
  have hδ := (ssetRelativeCochainSequence_shortExact P).δ_apply k (k + 1) (by simp)
    α.val hα f hf β.val hβ' (k + 2) (by simp)
  have h₃ : K.homologyπ k (K.cyclesMk α.val (k + 1) (by simp) hα) =
      ssetCocycleClass k α := by
    apply (ModuleCat.mono_iff_injective (K.homologyι k)).mp inferInstance
    rw [ssetCocycleClass_homologyι]
    change (K.homologyπ k ≫ K.homologyι k) _ = _
    rw [HomologicalComplex.homology_π_ι]
    exact congrArg (K.pOpcycles k) (K.i_cyclesMk α.val (k + 1) (by simp) hα)
  have h₁ : ∀ hβ₁ : L.d (k + 1) (k + 2) β.val = 0,
      L.homologyπ (k + 1) (L.cyclesMk β.val (k + 2) (by simp) hβ₁) =
        ssetRelativeCocycleClass P (k + 1) β := by
    intro hβ₁
    apply (ModuleCat.mono_iff_injective (L.homologyι (k + 1))).mp inferInstance
    rw [ssetRelativeCocycleClass_homologyι]
    change (L.homologyπ (k + 1) ≫ L.homologyι (k + 1)) _ = _
    rw [HomologicalComplex.homology_π_ι]
    exact congrArg (L.pOpcycles (k + 1)) (L.i_cyclesMk β.val (k + 2) (by simp) hβ₁)
  change ssetRelativeCohomologyConnecting P k
    (K.homologyπ k (K.cyclesMk α.val (k + 1) (by simp) hα)) =
      L.homologyπ (k + 1) (L.cyclesMk β.val (k + 2) (by simp) _) at hδ
  rw [h₃] at hδ
  exact hδ.trans (h₁ _)

/-- Exactness at absolute cohomology. -/
theorem ssetRelativeCohomology_exact_absolute (P : SSetPair.{u}) (k : ℕ) :
    Function.Exact (ssetRelativeToAbsoluteCohomology P k) (ssetCohomologyPullback P.hom k) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((ssetRelativeCochainSequence_shortExact P).homology_exact₂ k)
  change Function.Exact
    (HomologicalComplex.homologyMap (ssetRelativeCochainInclusion P) k).hom
    (HomologicalComplex.homologyMap (ssetCochainMap P.hom) k).hom at h
  rw [homologyMap_ssetCochainMap] at h
  exact h

/-- Exactness at subspace cohomology. -/
theorem ssetRelativeCohomology_exact_subspace (P : SSetPair.{u}) (k : ℕ) :
    Function.Exact (ssetCohomologyPullback P.hom k) (ssetRelativeCohomologyConnecting P k) := by
  have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((ssetRelativeCochainSequence_shortExact P).homology_exact₃ k (k + 1) (by simp))
  change Function.Exact (HomologicalComplex.homologyMap (ssetCochainMap P.hom) k).hom
    (ssetRelativeCohomologyConnecting P k) at h
  rw [homologyMap_ssetCochainMap] at h
  exact h

/-- Exactness at relative cohomology in positive degrees. -/
theorem ssetRelativeCohomology_exact_relative (P : SSetPair.{u}) (k : ℕ) :
    Function.Exact (ssetRelativeCohomologyConnecting P k)
      (ssetRelativeToAbsoluteCohomology P (k + 1)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((ssetRelativeCochainSequence_shortExact P).homology_exact₁ k (k + 1) (by simp))

/-- In degree zero the relative-to-absolute map is injective. -/
theorem ssetRelativeToAbsoluteCohomology_zero_injective (P : SSetPair.{u}) :
    Function.Injective (ssetRelativeToAbsoluteCohomology P 0) := by
  intro x y h
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective P 0 x
  obtain ⟨β, rfl⟩ := ssetRelativeCocycleClass_surjective P 0 y
  rw [ssetRelativeToAbsoluteCohomology_class, ssetRelativeToAbsoluteCohomology_class] at h
  have hαβ := ssetCocycleClass_zero_injective h
  have hv : α.val.val = β.val.val := congrArg (fun z => z.val) hαβ
  exact congrArg (ssetRelativeCocycleClass P 0) (Subtype.ext (Subtype.ext hv))

end IndexTheory.DeRham
