import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Basic.Real.Basic

/-! Representatives and a bijectivity criterion for real linear chain complexes. -/

noncomputable section
open CategoryTheory
namespace IndexTheory.DeRham

section GenericHomology

universe u

variable (C : ChainComplex (ModuleCat.{u} ℝ) ℕ)

/-- The cycles of a chain complex in degree `k`: the kernel of the outgoing differential. -/
def complexCycles (k : ℕ) : Submodule ℝ (C.X k) :=
  LinearMap.ker (C.d k ((ComplexShape.down ℕ).next k)).hom

theorem complexCycles_zero : complexCycles C 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  change (C.d 0 ((ComplexShape.down ℕ).next 0)).hom c = 0
  rw [ChainComplex.next_nat_zero, C.shape 0 0 (by simp)]
  rfl

theorem mem_complexCycles_succ {k : ℕ} {c : C.X (k + 1)} :
    c ∈ complexCycles C (k + 1) ↔ (C.d (k + 1) k).hom c = 0 := by
  change (C.d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom c = 0 ↔ _
  rw [ChainComplex.next_nat_succ]

theorem d_mem_complexCycles (k : ℕ) (c : C.X (k + 1)) :
    (C.d (k + 1) k).hom c ∈ complexCycles C k := by
  have h := congrArg (fun φ => φ.hom c) (C.d_comp_d (k + 1) k ((ComplexShape.down ℕ).next k))
  exact h

/-- The homology class of a cycle. -/
def complexCycleClass (k : ℕ) : complexCycles C k →ₗ[ℝ] C.homology k := by
  let incl : ModuleCat.of ℝ (complexCycles C k) ⟶ C.X k :=
    ModuleCat.ofHom (complexCycles C k).subtype
  have hi : incl ≫ C.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact α.property
  exact ((C.liftCycles incl _ rfl hi) ≫ C.homologyπ k).hom

theorem complexCycleClass_homologyι (k : ℕ) (α : complexCycles C k) :
    C.homologyι k (complexCycleClass C k α) = C.pOpcycles k (α : C.X k) := by
  let incl : ModuleCat.of ℝ (complexCycles C k) ⟶ C.X k :=
    ModuleCat.ofHom (complexCycles C k).subtype
  have hi : incl ≫ C.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    exact β.property
  have h : (C.liftCycles incl _ rfl hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

theorem complexCycleClass_surjective (k : ℕ) :
    Function.Surjective (complexCycleClass C k) := by
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ complexCycles C k := by
    have h := congrArg (fun f => f z) (C.iCycles_d k ((ComplexShape.down ℕ).next k))
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [complexCycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

theorem complexCycleClass_eq_iff (k : ℕ) (z w : complexCycles C k) :
    complexCycleClass C k z = complexCycleClass C k w ↔
      (z : C.X k) - w ∈ LinearMap.range (C.d (k + 1) k).hom := by
  have hinj : Function.Injective (C.homologyι k) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [complexCycleClass_homologyι, complexCycleClass_homologyι]
  change (C.sc k).pOpcycles (z : C.X k) = (C.sc k).pOpcycles (w : C.X k) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc k) _ _).trans ?_
  change (z : C.X k) - w ∈ (C.d ((ComplexShape.down ℕ).prev k) k).hom.range ↔ _
  rw [ChainComplex.prev]

theorem complexCycleClass_eq_zero_iff (k : ℕ) (z : complexCycles C k) :
    complexCycleClass C k z = 0 ↔ (z : C.X k) ∈ LinearMap.range (C.d (k + 1) k).hom := by
  rw [← map_zero (complexCycleClass C k), complexCycleClass_eq_iff]
  simp

variable {C} in
theorem complexCycles_map {D : ChainComplex (ModuleCat.{u} ℝ) ℕ} (φ : C ⟶ D) (k : ℕ)
    {z : C.X k} (hz : z ∈ complexCycles C k) : (φ.f k).hom z ∈ complexCycles D k := by
  have h : (D.d k ((ComplexShape.down ℕ).next k)).hom ((φ.f k).hom z) =
      (φ.f ((ComplexShape.down ℕ).next k)).hom ((C.d k ((ComplexShape.down ℕ).next k)).hom z) :=
    congrArg (fun ψ => ψ.hom z) (φ.comm k ((ComplexShape.down ℕ).next k))
  have h2 : (C.d k ((ComplexShape.down ℕ).next k)).hom z = 0 := hz
  change (D.d k ((ComplexShape.down ℕ).next k)).hom ((φ.f k).hom z) = 0
  rw [h, h2, map_zero]

variable {C} in
/-- The map induced on homology sends the class of a cycle to the class of its image. -/
theorem homologyMap_complexCycleClass {D : ChainComplex (ModuleCat.{u} ℝ) ℕ} (φ : C ⟶ D)
    (k : ℕ) (z : complexCycles C k) :
    HomologicalComplex.homologyMap φ k (complexCycleClass C k z) =
      complexCycleClass D k ⟨(φ.f k).hom z, complexCycles_map φ k z.2⟩ := by
  apply (ModuleCat.mono_iff_injective (D.homologyι k)).mp inferInstance
  rw [complexCycleClass_homologyι]
  have h1 := congrArg (fun ψ => ψ.hom (complexCycleClass C k z))
    (HomologicalComplex.homologyι_naturality φ k)
  have h2 := congrArg (fun ψ => ψ.hom (z : C.X k)) (HomologicalComplex.p_opcyclesMap φ k)
  change (D.homologyι k) (HomologicalComplex.homologyMap φ k (complexCycleClass C k z)) =
    (HomologicalComplex.opcyclesMap φ k) (C.homologyι k (complexCycleClass C k z)) at h1
  change (HomologicalComplex.opcyclesMap φ k) (C.pOpcycles k (z : C.X k)) =
    D.pOpcycles k ((φ.f k).hom z) at h2
  rw [h1, complexCycleClass_homologyι, h2]

variable {C} in
/-- A chain map induces a bijection on homology in degree `k` when every cycle downstairs is
homologous to the image of a cycle, and a cycle whose image bounds already bounds. -/
theorem homologyMap_bijective_of {D : ChainComplex (ModuleCat.{u} ℝ) ℕ} (φ : C ⟶ D) (k : ℕ)
    (hS : ∀ d ∈ complexCycles D k, ∃ c ∈ complexCycles C k,
      (φ.f k).hom c - d ∈ LinearMap.range (D.d (k + 1) k).hom)
    (hI : ∀ c ∈ complexCycles C k, (φ.f k).hom c ∈ LinearMap.range (D.d (k + 1) k).hom →
      c ∈ LinearMap.range (C.d (k + 1) k).hom) :
    Function.Bijective (HomologicalComplex.homologyMap φ k) := by
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := complexCycleClass_surjective C k x
    obtain ⟨w, rfl⟩ := complexCycleClass_surjective C k y
    rw [homologyMap_complexCycleClass, homologyMap_complexCycleClass,
      complexCycleClass_eq_iff] at hxy
    rw [complexCycleClass_eq_iff]
    have h1 := hI ((z : C.X k) - w) (Submodule.sub_mem _ z.2 w.2) (by rw [map_sub]; exact hxy)
    exact h1
  · intro h
    obtain ⟨d, rfl⟩ := complexCycleClass_surjective D k h
    obtain ⟨c, hc, hcd⟩ := hS d d.2
    refine ⟨complexCycleClass C k ⟨c, hc⟩, ?_⟩
    rw [homologyMap_complexCycleClass, complexCycleClass_eq_iff]
    exact hcd

end GenericHomology

end IndexTheory.DeRham
