import Continuation.DeterminantComparison.Topology.SSetCohomology
import Continuation.DeterminantComparison.Topology.LinearDescent

/-! Actual real simplicial cycles, their homology classes, and the descended Kronecker pairing. -/
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace IndexTheory.DeRham
universe u
variable {X : SSet.{u}}

variable (X) in
/-- The real simplicial `k`-cycles of `X`: the kernel of the outgoing differential. -/
def ssetCycles (k : ℕ) : Submodule ℝ ((ssetChains X).X k) :=
  LinearMap.ker ((ssetChains X).d k ((ComplexShape.down ℕ).next k)).hom

theorem ssetCycles_zero : ssetCycles X 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  change ((ssetChains X).d 0 ((ComplexShape.down ℕ).next 0)).hom c = 0
  rw [ChainComplex.next_nat_zero, (ssetChains X).shape 0 0 (by simp)]
  rfl

theorem mem_ssetCycles_succ {k : ℕ} {c : (ssetChains X).X (k + 1)} :
    c ∈ ssetCycles X (k + 1) ↔ (ssetChains X).d (k + 1) k c = 0 := by
  rw [ssetCycles, ChainComplex.next_nat_succ]
  rfl

theorem ssetChains_d_mem_ssetCycles (k : ℕ) (c : (ssetChains X).X (k + 1)) :
    (ssetChains X).d (k + 1) k c ∈ ssetCycles X k := by
  have h := congrArg (fun φ => φ.hom c)
    ((ssetChains X).d_comp_d (k + 1) k ((ComplexShape.down ℕ).next k))
  exact h

/-- The homology class of a simplicial cycle. -/
def ssetCycleClass (k : ℕ) : ssetCycles X k →ₗ[ℝ] (ssetChains X).homology k := by
  let C := ssetChains X
  let incl : ModuleCat.of ℝ (ssetCycles X k) ⟶ C.X k :=
    ModuleCat.ofHom (ssetCycles X k).subtype
  have hi : incl ≫ C.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact α.property
  exact ((C.liftCycles incl _ rfl hi) ≫ C.homologyπ k).hom

theorem ssetCycleClass_homologyι (k : ℕ) (α : ssetCycles X k) :
    (ssetChains X).homologyι k (ssetCycleClass k α) =
      (ssetChains X).pOpcycles k (α : (ssetChains X).X k) := by
  let C := ssetChains X
  let incl : ModuleCat.of ℝ (ssetCycles X k) ⟶ C.X k :=
    ModuleCat.ofHom (ssetCycles X k).subtype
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

/-- Every simplicial homology class is the class of a cycle. -/
theorem ssetCycleClass_surjective (k : ℕ) :
    Function.Surjective (ssetCycleClass (X := X) k) := by
  let C := ssetChains X
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ ssetCycles X k := by
    have h := congrArg (fun f => f z) (C.iCycles_d k ((ComplexShape.down ℕ).next k))
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [ssetCycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

/-- Two cycles have the same class exactly when they differ by a boundary. -/
theorem ssetCycleClass_eq_iff (k : ℕ) (z w : ssetCycles X k) :
    ssetCycleClass k z = ssetCycleClass k w ↔
      (z : (ssetChains X).X k) - w ∈ LinearMap.range ((ssetChains X).d (k + 1) k).hom := by
  let C := ssetChains X
  have hinj : Function.Injective (C.homologyι k) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [ssetCycleClass_homologyι, ssetCycleClass_homologyι]
  change (C.sc k).pOpcycles (z : (ssetChains X).X k) =
    (C.sc k).pOpcycles (w : (ssetChains X).X k) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc k) _ _).trans ?_
  change (z : (ssetChains X).X k) - w ∈ (C.d ((ComplexShape.down ℕ).prev k) k).hom.range ↔ _
  rw [ChainComplex.prev]

theorem ssetCycleClass_eq_zero_iff (k : ℕ) (z : ssetCycles X k) :
    ssetCycleClass k z = 0 ↔
      (z : (ssetChains X).X k) ∈ LinearMap.range ((ssetChains X).d (k + 1) k).hom := by
  rw [← map_zero (ssetCycleClass (X := X) k), ssetCycleClass_eq_iff]
  simp

theorem ssetKronecker_d_of_cocycle (k : ℕ) {f : SSetCochain X k}
    (hf : ssetCoboundary X k f = 0) (b : (ssetChains X).X (k + 1)) :
    ssetKronecker X k f ((ssetChains X).d (k + 1) k b) = 0 := by
  rw [← ssetKronecker_ssetCoboundary, hf, map_zero, LinearMap.zero_apply]

/-- A cocycle whose class vanishes pairs to zero with every cycle. -/
theorem ssetKronecker_eq_zero_of_ssetCocycleClass_eq_zero (k : ℕ)
    (f : (ssetCoboundary X k).ker) (hf : ssetCocycleClass k f = 0)
    {z : (ssetChains X).X k} (hz : z ∈ ssetCycles X k) :
    ssetKronecker X k f z = 0 := by
  cases k with
  | zero =>
    have h0 : f = 0 := ssetCocycleClass_zero_injective (hf.trans (map_zero _).symm)
    rw [h0, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | succ k =>
    obtain ⟨g, hg⟩ := (ssetCocycleClass_eq_iff k f 0).mp (hf.trans (map_zero _).symm)
    have h1 : (f : SSetCochain X (k + 1)) = ssetCoboundary X k g := by
      rw [← hg, ZeroMemClass.coe_zero, sub_zero]
    rw [h1, ssetKronecker_ssetCoboundary, mem_ssetCycles_succ.mp hz, map_zero]

/-- The Kronecker evaluation of cocycles on cycles. -/
def ssetKroneckerCocycle (k : ℕ) :
    (ssetCoboundary X k).ker →ₗ[ℝ] ssetCycles X k →ₗ[ℝ] ℝ :=
  ((ssetKronecker X k).toLinearMap.comp (ssetCoboundary X k).ker.subtype).compl₂
    (ssetCycles X k).subtype

theorem ssetKroneckerCocycle_apply (k : ℕ) (f : (ssetCoboundary X k).ker)
    (z : ssetCycles X k) : ssetKroneckerCocycle k f z = ssetKronecker X k f z :=
  rfl

theorem ssetKroneckerCocycle_eq_zero_of_ssetCycleClass_eq_zero (k : ℕ)
    (f : (ssetCoboundary X k).ker) (z : ssetCycles X k) (hz : ssetCycleClass k z = 0) :
    ssetKroneckerCocycle k f z = 0 := by
  obtain ⟨b, hb⟩ := (ssetCycleClass_eq_zero_iff k z).mp hz
  rw [ssetKroneckerCocycle_apply, ← hb]
  exact ssetKronecker_d_of_cocycle k (LinearMap.mem_ker.mp f.2) b

/-- The functional on homology defined by a cocycle. -/
def ssetKroneckerHomology (k : ℕ) (f : (ssetCoboundary X k).ker) :
    Module.Dual ℝ ((ssetChains X).homology k) :=
  descSurjective (ssetCycleClass k) (ssetCycleClass_surjective k) (ssetKroneckerCocycle k f)
    (ssetKroneckerCocycle_eq_zero_of_ssetCycleClass_eq_zero k f)

theorem ssetKroneckerHomology_apply (k : ℕ) (f : (ssetCoboundary X k).ker)
    (z : ssetCycles X k) :
    ssetKroneckerHomology k f (ssetCycleClass k z) = ssetKronecker X k f z := by
  rw [ssetKroneckerHomology, descSurjective_apply, ssetKroneckerCocycle_apply]

/-- `ssetKroneckerHomology` as a linear map in the cocycle. -/
def ssetKroneckerHomologyLinear (k : ℕ) :
    (ssetCoboundary X k).ker →ₗ[ℝ] Module.Dual ℝ ((ssetChains X).homology k) where
  toFun := ssetKroneckerHomology k
  map_add' f g := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := ssetCycleClass_surjective k h
    rw [LinearMap.add_apply, ssetKroneckerHomology_apply, ssetKroneckerHomology_apply,
      ssetKroneckerHomology_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c f := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := ssetCycleClass_surjective k h
    rw [LinearMap.smul_apply, ssetKroneckerHomology_apply, ssetKroneckerHomology_apply,
      Submodule.coe_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem ssetKroneckerHomologyLinear_eq_zero_of_ssetCocycleClass_eq_zero (k : ℕ)
    (f : (ssetCoboundary X k).ker) (hf : ssetCocycleClass k f = 0) :
    ssetKroneckerHomologyLinear k f = 0 := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨z, rfl⟩ := ssetCycleClass_surjective k h
  rw [LinearMap.zero_apply]
  exact (ssetKroneckerHomology_apply k f z).trans
    (ssetKronecker_eq_zero_of_ssetCocycleClass_eq_zero k f hf z.2)

variable (X) in
/-- **The Kronecker pairing** `H^k(X; ℝ) → (H_k(X; ℝ))^*` of simplicial cohomology with Mathlib's
simplicial homology. -/
def ssetKroneckerPairing (k : ℕ) :
    ssetCohomology X k →ₗ[ℝ] Module.Dual ℝ ((ssetChains X).homology k) :=
  descSurjective (ssetCocycleClass k) (ssetCocycleClass_surjective k)
    (ssetKroneckerHomologyLinear k)
    (ssetKroneckerHomologyLinear_eq_zero_of_ssetCocycleClass_eq_zero k)

theorem ssetKroneckerPairing_apply (k : ℕ) (f : (ssetCoboundary X k).ker)
    (z : ssetCycles X k) :
    ssetKroneckerPairing X k (ssetCocycleClass k f) (ssetCycleClass k z) =
      ssetKronecker X k f z := by
  rw [ssetKroneckerPairing, descSurjective_apply]
  exact ssetKroneckerHomology_apply k f z

end IndexTheory.DeRham
