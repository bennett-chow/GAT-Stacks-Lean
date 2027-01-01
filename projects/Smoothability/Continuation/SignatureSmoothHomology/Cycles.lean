import Continuation.SignatureSmoothHomology.Chains

/-! The canonical cycle class of a finite smooth singular cycle. -/
noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- The smooth singular `k`-cycles: the kernel of the outgoing differential. -/
def smoothCycles (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  LinearMap.ker ((smoothChainComplex I M).d k ((ComplexShape.down ℕ).next k)).hom

theorem smoothCycles_zero : smoothCycles I M 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  change ((smoothChainComplex I M).d 0 ((ComplexShape.down ℕ).next 0)).hom c = 0
  rw [ChainComplex.next_nat_zero, (smoothChainComplex I M).shape 0 0 (by simp)]
  rfl

theorem mem_smoothCycles_succ {k : ℕ} {c : SmoothChain I M (k + 1)} :
    c ∈ smoothCycles I M (k + 1) ↔ smoothBoundary k c = 0 := by
  rw [smoothCycles, ChainComplex.next_nat_succ, smoothChainComplex_d]
  rfl

theorem smoothBoundary_mem_smoothCycles (k : ℕ) (c : SmoothChain I M (k + 1)) :
    smoothBoundary k c ∈ smoothCycles I M k := by
  have h := congrArg (fun φ => φ.hom c)
    ((smoothChainComplex I M).d_comp_d (k + 1) k ((ComplexShape.down ℕ).next k))
  rw [smoothChainComplex_d] at h
  exact h

/-- The homology class of a smooth singular cycle. -/
def smoothCycleClass (k : ℕ) : smoothCycles I M k →ₗ[ℝ] smoothSingularHomology I M k := by
  let C := smoothChainComplex I M
  let incl : ModuleCat.of ℝ (smoothCycles I M k) ⟶ C.X k :=
    ModuleCat.ofHom (smoothCycles I M k).subtype
  have hi : incl ≫ C.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact α.property
  exact ((C.liftCycles incl _ rfl hi) ≫ C.homologyπ k).hom

theorem smoothCycleClass_homologyι (k : ℕ) (α : smoothCycles I M k) :
    (smoothChainComplex I M).homologyι k (smoothCycleClass k α) =
      (smoothChainComplex I M).pOpcycles k (α : SmoothChain I M k) := by
  let C := smoothChainComplex I M
  let incl : ModuleCat.of ℝ (smoothCycles I M k) ⟶ C.X k :=
    ModuleCat.ofHom (smoothCycles I M k).subtype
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

/-- Every smooth singular homology class is the class of a cycle. -/
theorem smoothCycleClass_surjective (k : ℕ) :
    Function.Surjective (smoothCycleClass (I := I) (M := M) k) := by
  let C := smoothChainComplex I M
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ smoothCycles I M k := by
    have h := congrArg (fun f => f z) (C.iCycles_d k ((ComplexShape.down ℕ).next k))
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [smoothCycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

/-- Two cycles have the same homology class exactly when they differ by a boundary. -/
theorem smoothCycleClass_eq_iff (k : ℕ) (z w : smoothCycles I M k) :
    smoothCycleClass k z = smoothCycleClass k w ↔
      (z : SmoothChain I M k) - w ∈ LinearMap.range (smoothBoundary (I := I) (M := M) k) := by
  let C := smoothChainComplex I M
  have hinj : Function.Injective (C.homologyι k) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [smoothCycleClass_homologyι, smoothCycleClass_homologyι]
  change (C.sc k).pOpcycles (z : SmoothChain I M k) =
    (C.sc k).pOpcycles (w : SmoothChain I M k) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc k) _ _).trans ?_
  change (z : SmoothChain I M k) - w ∈ (C.d ((ComplexShape.down ℕ).prev k) k).hom.range ↔ _
  rw [ChainComplex.prev, smoothChainComplex_d]
  rfl

theorem smoothCycleClass_eq_zero_iff (k : ℕ) (z : smoothCycles I M k) :
    smoothCycleClass k z = 0 ↔
      (z : SmoothChain I M k) ∈ LinearMap.range (smoothBoundary (I := I) (M := M) k) := by
  rw [← map_zero (smoothCycleClass (I := I) (M := M) k), smoothCycleClass_eq_iff]
  simp

end IndexTheory.DeRham
