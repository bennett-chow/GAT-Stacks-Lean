import IndexTheory.DeRham.SSetCohomologyMap
import IndexTheory.DeRham.SmoothRelativeHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-! # Real relative cohomology of simplicial pairs

Relative cochains of a simplicial pair are the actual cochains on its ambient simplicial set
whose pullback to the subspace vanishes. Their coboundary is the restricted absolute coboundary.
-/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

/-- Real relative cochains: ambient cochains vanishing on the subspace of a simplicial pair. -/
def ssetRelativeCochains (P : SSetPair.{u}) (k : ℕ) : Submodule ℝ (SSetCochain P.right k) :=
  (ssetCochainPullback P.hom k).ker

theorem mem_ssetRelativeCochains (P : SSetPair.{u}) (k : ℕ) (f : SSetCochain P.right k) :
    f ∈ ssetRelativeCochains P k ↔ ssetCochainPullback P.hom k f = 0 := Iff.rfl

/-- The coboundary of a relative cochain is relative. -/
theorem ssetCoboundary_mem_ssetRelativeCochains (P : SSetPair.{u}) (k : ℕ)
    (f : ssetRelativeCochains P k) :
    ssetCoboundary P.right k f ∈ ssetRelativeCochains P (k + 1) := by
  exact (ssetCoboundary_ssetCochainPullback P.hom k f.val).symm.trans
    ((congrArg (ssetCoboundary P.left k) f.2).trans (map_zero _))

/-- The relative coboundary is the restriction of the absolute coboundary. -/
def ssetRelativeCoboundary (P : SSetPair.{u}) (k : ℕ) :
    ssetRelativeCochains P k →ₗ[ℝ] ssetRelativeCochains P (k + 1) :=
  ((ssetCoboundary P.right k).comp (ssetRelativeCochains P k).subtype).codRestrict _
    (ssetCoboundary_mem_ssetRelativeCochains P k)

theorem ssetRelativeCoboundary_coe (P : SSetPair.{u}) (k : ℕ)
    (f : ssetRelativeCochains P k) :
    (ssetRelativeCoboundary P k f : SSetCochain P.right (k + 1)) =
      ssetCoboundary P.right k f := rfl

theorem ssetRelativeCoboundary_ssetRelativeCoboundary (P : SSetPair.{u}) (k : ℕ)
    (f : ssetRelativeCochains P k) :
    ssetRelativeCoboundary P (k + 1) (ssetRelativeCoboundary P k f) = 0 :=
  Subtype.ext (ssetCoboundary_ssetCoboundary (X := P.right) k f.val)

/-- The real relative cochain complex of a simplicial pair. -/
def ssetRelativeCochainComplex (P : SSetPair.{u}) : CochainComplex (ModuleCat.{u} ℝ) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of ℝ (ssetRelativeCochains P k))
    (fun k => ModuleCat.ofHom (ssetRelativeCoboundary P k)) (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact ssetRelativeCoboundary_ssetRelativeCoboundary P k)

theorem ssetRelativeCochainComplex_d (P : SSetPair.{u}) (k : ℕ) :
    (ssetRelativeCochainComplex P).d k (k + 1) =
      ModuleCat.ofHom (ssetRelativeCoboundary P k) :=
  CochainComplex.of_d (X := fun k => ModuleCat.of ℝ (ssetRelativeCochains P k))
    (d := fun k => ModuleCat.ofHom (ssetRelativeCoboundary P k)) k

/-- Real relative cohomology of a simplicial pair. -/
def ssetRelativeCohomology (P : SSetPair.{u}) (k : ℕ) : ModuleCat.{u} ℝ :=
  (ssetRelativeCochainComplex P).homology k

/-- Inclusion of relative cochains into the ambient cochain complex. -/
def ssetRelativeCochainInclusion (P : SSetPair.{u}) :
    ssetRelativeCochainComplex P ⟶ ssetCochainComplex P.right where
  f k := ModuleCat.ofHom (ssetRelativeCochains P k).subtype
  comm' i j hij := by
    have hj : i + 1 = j := hij
    subst j
    rw [ssetRelativeCochainComplex_d, ssetCochainComplex_d]
    rfl

private def relativeCocycleToCocomplex (P : SSetPair.{u}) (k : ℕ) :
    (ssetRelativeCoboundary P k).ker →ₗ[ℝ] cocomplexCycles (ssetRelativeCochainComplex P) k where
  toFun α := ⟨α.val, by
    change (ssetRelativeCochainComplex P).d k (k + 1) α.val = 0
    rw [ssetRelativeCochainComplex_d]
    exact α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The relative cohomology class of a relative cocycle. -/
def ssetRelativeCocycleClass (P : SSetPair.{u}) (k : ℕ) :
    (ssetRelativeCoboundary P k).ker →ₗ[ℝ] ssetRelativeCohomology P k :=
  (cocomplexCycleClass (ssetRelativeCochainComplex P) k).comp (relativeCocycleToCocomplex P k)

theorem ssetRelativeCocycleClass_homologyι (P : SSetPair.{u}) (k : ℕ)
    (α : (ssetRelativeCoboundary P k).ker) :
    (ssetRelativeCochainComplex P).homologyι k (ssetRelativeCocycleClass P k α) =
      (ssetRelativeCochainComplex P).pOpcycles k α.val :=
  cocomplexCycleClass_homologyι _ _ _

theorem ssetRelativeCocycleClass_surjective (P : SSetPair.{u}) (k : ℕ) :
    Function.Surjective (ssetRelativeCocycleClass P k) := by
  intro x
  obtain ⟨α, rfl⟩ := cocomplexCycleClass_surjective (ssetRelativeCochainComplex P) k x
  have hα : ssetRelativeCoboundary P k α.val = 0 := by
    have h := α.2
    change (ssetRelativeCochainComplex P).d k (k + 1) α.val = 0 at h
    rwa [ssetRelativeCochainComplex_d] at h
  exact ⟨⟨α.val, hα⟩, rfl⟩

theorem ssetRelativeCocycleClass_eq_zero_iff_succ (P : SSetPair.{u}) (k : ℕ)
    (α : (ssetRelativeCoboundary P (k + 1)).ker) :
    ssetRelativeCocycleClass P (k + 1) α = 0 ↔
      ∃ γ : ssetRelativeCochains P k, ssetRelativeCoboundary P k γ = α.val := by
  change cocomplexCycleClass (ssetRelativeCochainComplex P) (k + 1)
    (relativeCocycleToCocomplex P (k + 1) α) = 0 ↔ _
  rw [cocomplexCycleClass_eq_zero_iff_succ, ssetRelativeCochainComplex_d]
  rfl

theorem ssetRelativeCocycleClass_zero_injective (P : SSetPair.{u}) :
    Function.Injective (ssetRelativeCocycleClass P 0) := by
  intro α β h
  have e := cocomplexCycleClass_zero_injective (ssetRelativeCochainComplex P) h
  exact Subtype.ext (congrArg Subtype.val e)

theorem ssetRelativeCocycleClass_coboundary (P : SSetPair.{u}) (k : ℕ)
    (γ : ssetRelativeCochains P k) :
    ssetRelativeCocycleClass P (k + 1)
      ⟨ssetRelativeCoboundary P k γ,
        ssetRelativeCoboundary_ssetRelativeCoboundary P k γ⟩ = 0 :=
  (ssetRelativeCocycleClass_eq_zero_iff_succ P k _).mpr ⟨γ, rfl⟩

/-- The canonical map from relative to absolute cohomology. -/
def ssetRelativeToAbsoluteCohomology (P : SSetPair.{u}) (k : ℕ) :
    ssetRelativeCohomology P k →ₗ[ℝ] ssetCohomology P.right k :=
  (HomologicalComplex.homologyMap (ssetRelativeCochainInclusion P) k).hom

/-- The underlying absolute cocycle of a relative cocycle. -/
def ssetRelativeCocycleInclusion (P : SSetPair.{u}) (k : ℕ) :
    (ssetRelativeCoboundary P k).ker →ₗ[ℝ] (ssetCoboundary P.right k).ker where
  toFun α := ⟨α.val.val, congrArg Subtype.val α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ssetRelativeToAbsoluteCohomology_class (P : SSetPair.{u}) (k : ℕ)
    (α : (ssetRelativeCoboundary P k).ker) :
    ssetRelativeToAbsoluteCohomology P k (ssetRelativeCocycleClass P k α) =
      ssetCocycleClass k (ssetRelativeCocycleInclusion P k α) := by
  apply (ModuleCat.mono_iff_injective ((ssetCochainComplex P.right).homologyι k)).mp inferInstance
  rw [ssetCocycleClass_homologyι]
  have h := congrArg (fun f => f (ssetRelativeCocycleClass P k α))
    (HomologicalComplex.homologyι_naturality (ssetRelativeCochainInclusion P) k)
  change _ = (HomologicalComplex.opcyclesMap (ssetRelativeCochainInclusion P) k)
    ((ssetRelativeCochainComplex P).homologyι k (ssetRelativeCocycleClass P k α)) at h
  rw [ssetRelativeCocycleClass_homologyι] at h
  exact h.trans (congrArg (fun f => f α.val)
    (HomologicalComplex.p_opcyclesMap (ssetRelativeCochainInclusion P) k))

/-- The cup product of a relative cochain with an absolute cochain is relative. -/
def ssetRelativeCupTo (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N) :
    ssetRelativeCochains P p →ₗ[ℝ] SSetCochain P.right q →ₗ[ℝ] ssetRelativeCochains P N :=
  LinearMap.mk₂ ℝ (fun f g => ⟨ssetCupTo N hN f.val g, by
    rw [mem_ssetRelativeCochains, ← ssetCupTo_ssetCochainPullback,
      (mem_ssetRelativeCochains P p f).mp f.2, map_zero, LinearMap.zero_apply]⟩)
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))

theorem ssetRelativeCupTo_coe (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (f : ssetRelativeCochains P p) (g : SSetCochain P.right q) :
    (ssetRelativeCupTo P p q N hN f g : SSetCochain P.right N) = ssetCupTo N hN f.val g := rfl

theorem ssetRelativeCoboundary_cup (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (f : ssetRelativeCochains P p) (g : SSetCochain P.right q) :
    ssetRelativeCoboundary P N (ssetRelativeCupTo P p q N hN f g) =
      ssetRelativeCupTo P (p + 1) q (N + 1) (by omega) (ssetRelativeCoboundary P p f) g +
        (-1 : ℝ) ^ p •
          ssetRelativeCupTo P p (q + 1) (N + 1) (by omega) f (ssetCoboundary P.right q g) :=
  Subtype.ext (ssetCoboundary_ssetCupTo p q N hN f.val g)

/-- The cup product of a relative cocycle and an absolute cocycle. -/
def ssetRelativeCocycleCup (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N) :
    (ssetRelativeCoboundary P p).ker →ₗ[ℝ] (ssetCoboundary P.right q).ker →ₗ[ℝ]
      (ssetRelativeCoboundary P N).ker :=
  LinearMap.mk₂ ℝ (fun α β => ⟨ssetRelativeCupTo P p q N hN α.val β.val, by
    rw [LinearMap.mem_ker, ssetRelativeCoboundary_cup, α.2, β.2]
    simp⟩)
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))

theorem ssetRelativeCocycleCup_coe (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (α : (ssetRelativeCoboundary P p).ker) (β : (ssetCoboundary P.right q).ker) :
    (ssetRelativeCocycleCup P p q N hN α β : ssetRelativeCochains P N) =
      ssetRelativeCupTo P p q N hN α.val β.val := rfl

private theorem relativeCup_class_zero_left (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (α : (ssetRelativeCoboundary P p).ker) (hα : ssetRelativeCocycleClass P p α = 0)
    (β : (ssetCoboundary P.right q).ker) :
    ssetRelativeCocycleClass P N (ssetRelativeCocycleCup P p q N hN α β) = 0 := by
  cases p with
  | zero =>
    have h0 : α = 0 := ssetRelativeCocycleClass_zero_injective P
      (hα.trans (map_zero _).symm)
    rw [h0, map_zero, LinearMap.zero_apply, map_zero]
  | succ p =>
    obtain ⟨γ, hγ⟩ := (ssetRelativeCocycleClass_eq_zero_iff_succ P p α).mp hα
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    apply (ssetRelativeCocycleClass_eq_zero_iff_succ P N' _).mpr
    refine ⟨ssetRelativeCupTo P p q N' (by omega) γ β.val, ?_⟩
    rw [ssetRelativeCoboundary_cup, β.2, hγ]
    simp only [map_zero, smul_zero, add_zero]
    rfl

private theorem relativeCup_class_zero_right (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (α : (ssetRelativeCoboundary P p).ker) (β : (ssetCoboundary P.right q).ker)
    (hβ : ssetCocycleClass q β = 0) :
    ssetRelativeCocycleClass P N (ssetRelativeCocycleCup P p q N hN α β) = 0 := by
  cases q with
  | zero =>
    have h0 : β = 0 := ssetCocycleClass_zero_injective (hβ.trans (map_zero _).symm)
    rw [h0, map_zero, map_zero]
  | succ q =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff q β 0).mp (by rw [hβ, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hβ' : β.val = ssetCoboundary P.right q γ := by
      rw [← hγ, ZeroMemClass.coe_zero, sub_zero]
    apply (ssetRelativeCocycleClass_eq_zero_iff_succ P N' _).mpr
    refine ⟨(-1 : ℝ) ^ p • ssetRelativeCupTo P p q N' (by omega) α.val γ, ?_⟩
    rw [map_smul, ssetRelativeCoboundary_cup, α.2, map_zero, LinearMap.zero_apply,
      zero_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [ssetRelativeCocycleCup_coe, hβ']

private def relativeCupDescRight (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (α : (ssetRelativeCoboundary P p).ker) :
    ssetCohomology P.right q →ₗ[ℝ] ssetRelativeCohomology P N :=
  descSurjective (ssetCocycleClass q) (ssetCocycleClass_surjective q)
    ((ssetRelativeCocycleClass P N).comp (ssetRelativeCocycleCup P p q N hN α))
    (fun β hβ => relativeCup_class_zero_right P p q N hN α β hβ)

private theorem relativeCupDescRight_class (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (α : (ssetRelativeCoboundary P p).ker) (β : (ssetCoboundary P.right q).ker) :
    relativeCupDescRight P p q N hN α (ssetCocycleClass q β) =
      ssetRelativeCocycleClass P N (ssetRelativeCocycleCup P p q N hN α β) := by
  rw [relativeCupDescRight, descSurjective_apply, LinearMap.comp_apply]

private def relativeCupDescRightLinear (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N) :
    (ssetRelativeCoboundary P p).ker →ₗ[ℝ]
      ssetCohomology P.right q →ₗ[ℝ] ssetRelativeCohomology P N where
  toFun := relativeCupDescRight P p q N hN
  map_add' α β := by
    ext x
    obtain ⟨γ, rfl⟩ := ssetCocycleClass_surjective q x
    simp only [LinearMap.add_apply, relativeCupDescRight_class, map_add]
  map_smul' c α := by
    ext x
    obtain ⟨γ, rfl⟩ := ssetCocycleClass_surjective q x
    simp only [LinearMap.smul_apply, relativeCupDescRight_class, map_smul, RingHom.id_apply]

/-- The relative–absolute cup product `Hᵖ(P; ℝ) × Hᑫ(P.right; ℝ) → Hᴺ(P; ℝ)`. -/
def ssetRelativeCohomologyCup (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N) :
    ssetRelativeCohomology P p →ₗ[ℝ]
      ssetCohomology P.right q →ₗ[ℝ] ssetRelativeCohomology P N :=
  descSurjective (ssetRelativeCocycleClass P p) (ssetRelativeCocycleClass_surjective P p)
    (relativeCupDescRightLinear P p q N hN) (fun α (hα : ssetRelativeCocycleClass P p α = 0) => by
      ext x
      obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q x
      rw [LinearMap.zero_apply]
      exact (relativeCupDescRight_class P p q N hN α β).trans
        (relativeCup_class_zero_left P p q N hN α hα β))

/-- The relative cup product is induced by the actual cup product of representative cocycles. -/
theorem ssetRelativeCohomologyCup_class (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (α : (ssetRelativeCoboundary P p).ker) (β : (ssetCoboundary P.right q).ker) :
    ssetRelativeCohomologyCup P p q N hN (ssetRelativeCocycleClass P p α)
      (ssetCocycleClass q β) =
        ssetRelativeCocycleClass P N (ssetRelativeCocycleCup P p q N hN α β) := by
  rw [ssetRelativeCohomologyCup, descSurjective_apply]
  exact relativeCupDescRight_class P p q N hN α β

/-- Forgetting the relative condition preserves the cup product. -/
theorem ssetRelativeToAbsoluteCohomology_cup (P : SSetPair.{u}) (p q N : ℕ)
    (hN : p + q = N) (x : ssetRelativeCohomology P p) (y : ssetCohomology P.right q) :
    ssetRelativeToAbsoluteCohomology P N (ssetRelativeCohomologyCup P p q N hN x y) =
      ssetCohomologyCup P.right p q N hN (ssetRelativeToAbsoluteCohomology P p x) y := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective P p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  rw [ssetRelativeCohomologyCup_class, ssetRelativeToAbsoluteCohomology_class,
    ssetRelativeToAbsoluteCohomology_class, ssetCohomologyCup_ssetCocycleClass]
  rfl

/-- The constant-one absolute class acts as a right unit on relative cohomology. -/
theorem ssetRelativeCohomologyCup_one (P : SSetPair.{u}) (p : ℕ)
    (x : ssetRelativeCohomology P p) :
    ssetRelativeCohomologyCup P p 0 p (add_zero p) x (ssetCohomologyOne P.right) = x := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective P p x
  rw [ssetCohomologyOne, ssetRelativeCohomologyCup_class]
  congr 1
  apply Subtype.ext
  exact Subtype.ext (ssetCupTo_one_right p α.val.val)

/-- Relative cohomology is a right module over the associative absolute cup product. -/
theorem ssetRelativeCohomologyCup_assoc (P : SSetPair.{u}) (p q r M₁ M₂ N : ℕ)
    (h₁ : p + q = M₁) (h₂ : q + r = M₂) (h₃ : M₁ + r = N) (h₄ : p + M₂ = N)
    (x : ssetRelativeCohomology P p) (y : ssetCohomology P.right q)
    (z : ssetCohomology P.right r) :
    ssetRelativeCohomologyCup P M₁ r N h₃ (ssetRelativeCohomologyCup P p q M₁ h₁ x y) z =
      ssetRelativeCohomologyCup P p M₂ N h₄ x (ssetCohomologyCup P.right q r M₂ h₂ y z) := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective P p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  obtain ⟨γ, rfl⟩ := ssetCocycleClass_surjective r z
  rw [ssetRelativeCohomologyCup_class, ssetRelativeCohomologyCup_class,
    ssetCohomologyCup_ssetCocycleClass, ssetRelativeCohomologyCup_class]
  congr 1
  apply Subtype.ext
  exact Subtype.ext (ssetCupTo_assoc p q r M₁ M₂ N h₁ h₂ h₃ h₄ _ _ _)

end IndexTheory.DeRham
