import IndexTheory.DeRham.SSetRelativeCohomology

/-! # Naturality of real relative cohomology and its cup product -/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

variable {P Q R : SSetPair.{u}}

/-- Pullback of relative cochains along a morphism of simplicial pairs. -/
def ssetRelativeCochainPullback (φ : P ⟶ Q) (k : ℕ) :
    ssetRelativeCochains Q k →ₗ[ℝ] ssetRelativeCochains P k :=
  (ssetCochainPullback φ.hom.right k).restrict fun α hα => by
    have h := congrArg (fun f => ssetCochainPullback f k α) φ.hom.w
    exact h.symm.trans ((congrArg (ssetCochainPullback φ.hom.left k) hα).trans (map_zero _))

/-- Relative pullback is ordinary pullback of the underlying cochain. -/
theorem ssetRelativeCochainPullback_coe (φ : P ⟶ Q) (k : ℕ)
    (α : ssetRelativeCochains Q k) :
    (ssetRelativeCochainPullback φ k α : SSetCochain P.right k) =
      ssetCochainPullback φ.hom.right k α.val := rfl

@[simp] theorem ssetRelativeCochainPullback_id (k : ℕ) (α : ssetRelativeCochains P k) :
    ssetRelativeCochainPullback (𝟙 P) k α = α := rfl

theorem ssetRelativeCochainPullback_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) (k : ℕ)
    (α : ssetRelativeCochains R k) :
    ssetRelativeCochainPullback (φ ≫ ψ) k α =
      ssetRelativeCochainPullback φ k (ssetRelativeCochainPullback ψ k α) := rfl

theorem ssetRelativeCoboundary_pullback (φ : P ⟶ Q) (k : ℕ)
    (α : ssetRelativeCochains Q k) :
    ssetRelativeCoboundary P k (ssetRelativeCochainPullback φ k α) =
      ssetRelativeCochainPullback φ (k + 1) (ssetRelativeCoboundary Q k α) :=
  Subtype.ext (ssetCoboundary_ssetCochainPullback φ.hom.right k α.val)

/-- Pullback as a morphism of relative cochain complexes. -/
def ssetRelativeCochainMap (φ : P ⟶ Q) :
    ssetRelativeCochainComplex Q ⟶ ssetRelativeCochainComplex P where
  f k := ModuleCat.ofHom (ssetRelativeCochainPullback φ k)
  comm' i j hij := by
    have hj : i + 1 = j := hij
    subst j
    rw [ssetRelativeCochainComplex_d, ssetRelativeCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact ssetRelativeCoboundary_pullback φ i

@[simp] theorem ssetRelativeCochainMap_id :
    ssetRelativeCochainMap (𝟙 P) = 𝟙 (ssetRelativeCochainComplex P) := by
  ext k α
  rfl

theorem ssetRelativeCochainMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    ssetRelativeCochainMap (φ ≫ ψ) = ssetRelativeCochainMap ψ ≫ ssetRelativeCochainMap φ := by
  ext k α
  rfl

/-- Pullback of relative cocycles. -/
def ssetRelativeCocyclePullback (φ : P ⟶ Q) (k : ℕ) :
    (ssetRelativeCoboundary Q k).ker →ₗ[ℝ] (ssetRelativeCoboundary P k).ker :=
  (ssetRelativeCochainPullback φ k).restrict fun α hα => by
    rw [LinearMap.mem_ker] at hα ⊢
    rw [ssetRelativeCoboundary_pullback, hα, map_zero]

/-- The contravariant map on real relative cohomology induced by a morphism of pairs. -/
def ssetRelativeCohomologyPullback (φ : P ⟶ Q) (k : ℕ) :
    ssetRelativeCohomology Q k →ₗ[ℝ] ssetRelativeCohomology P k :=
  (HomologicalComplex.homologyMap (ssetRelativeCochainMap φ) k).hom

/-- Pullback acts on a cohomology class by pulling back its relative cocycle. -/
theorem ssetRelativeCohomologyPullback_class (φ : P ⟶ Q) (k : ℕ)
    (α : (ssetRelativeCoboundary Q k).ker) :
    ssetRelativeCohomologyPullback φ k (ssetRelativeCocycleClass Q k α) =
      ssetRelativeCocycleClass P k (ssetRelativeCocyclePullback φ k α) := by
  apply (ModuleCat.mono_iff_injective ((ssetRelativeCochainComplex P).homologyι k)).mp inferInstance
  rw [ssetRelativeCocycleClass_homologyι]
  have h := congrArg (fun f => f (ssetRelativeCocycleClass Q k α))
    (HomologicalComplex.homologyι_naturality (ssetRelativeCochainMap φ) k)
  change _ = (HomologicalComplex.opcyclesMap (ssetRelativeCochainMap φ) k)
    ((ssetRelativeCochainComplex Q).homologyι k (ssetRelativeCocycleClass Q k α)) at h
  rw [ssetRelativeCocycleClass_homologyι] at h
  exact h.trans (congrArg (fun f => f α.val)
    (HomologicalComplex.p_opcyclesMap (ssetRelativeCochainMap φ) k))

@[simp] theorem ssetRelativeCohomologyPullback_id (k : ℕ) (x : ssetRelativeCohomology P k) :
    ssetRelativeCohomologyPullback (𝟙 P) k x = x := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective P k x
  rw [ssetRelativeCohomologyPullback_class]
  rfl

theorem ssetRelativeCohomologyPullback_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) (k : ℕ)
    (x : ssetRelativeCohomology R k) :
    ssetRelativeCohomologyPullback (φ ≫ ψ) k x =
      ssetRelativeCohomologyPullback φ k (ssetRelativeCohomologyPullback ψ k x) := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective R k x
  rw [ssetRelativeCohomologyPullback_class, ssetRelativeCohomologyPullback_class,
    ssetRelativeCohomologyPullback_class]
  rfl

/-- The map from relative to absolute cohomology is natural in the pair. -/
theorem ssetRelativeToAbsoluteCohomology_natural (φ : P ⟶ Q) (k : ℕ)
    (x : ssetRelativeCohomology Q k) :
    ssetRelativeToAbsoluteCohomology P k (ssetRelativeCohomologyPullback φ k x) =
      ssetCohomologyPullback φ.hom.right k (ssetRelativeToAbsoluteCohomology Q k x) := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective Q k x
  rw [ssetRelativeCohomologyPullback_class, ssetRelativeToAbsoluteCohomology_class,
    ssetRelativeToAbsoluteCohomology_class, ssetCohomologyPullback_ssetCocycleClass]
  rfl

/-- Relative–absolute cup products of cochains commute with pullback of pairs. -/
theorem ssetRelativeCupTo_pullback (φ : P ⟶ Q) (p q N : ℕ) (hN : p + q = N)
    (α : ssetRelativeCochains Q p) (β : SSetCochain Q.right q) :
    ssetRelativeCochainPullback φ N (ssetRelativeCupTo Q p q N hN α β) =
      ssetRelativeCupTo P p q N hN (ssetRelativeCochainPullback φ p α)
        (ssetCochainPullback φ.hom.right q β) :=
  Subtype.ext (ssetCupTo_ssetCochainPullback φ.hom.right p q N hN α.val β).symm

/-- Naturality of the relative–absolute cup product. -/
theorem ssetRelativeCohomologyPullback_cup (φ : P ⟶ Q) (p q N : ℕ) (hN : p + q = N)
    (x : ssetRelativeCohomology Q p) (y : ssetCohomology Q.right q) :
    ssetRelativeCohomologyPullback φ N (ssetRelativeCohomologyCup Q p q N hN x y) =
      ssetRelativeCohomologyCup P p q N hN (ssetRelativeCohomologyPullback φ p x)
        (ssetCohomologyPullback φ.hom.right q y) := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective Q p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  rw [ssetRelativeCohomologyCup_class, ssetRelativeCohomologyPullback_class,
    ssetRelativeCohomologyPullback_class, ssetCohomologyPullback_ssetCocycleClass,
    ssetRelativeCohomologyCup_class]
  congr 1
  exact Subtype.ext (ssetRelativeCupTo_pullback φ p q N hN α.val β.val)

end IndexTheory.DeRham
