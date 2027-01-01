import Continuation.SignatureSmoothHomology.Cycles
import Continuation.DeterminantComparison.Topology.LinearDescent

/-! Kronecker evaluation on the original smooth singular homology and cohomology classes. -/
noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem smoothCocycleClass_homologyι (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k (α : SmoothCochain I M k) := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree `0` a cocycle is determined by its cohomology class. -/
theorem homCocycleClass_zero_injective :
    Function.Injective (smoothCocycleClass (I := I) (M := M) 0) := by
  intro α β hαβ
  let C := smoothCochainComplex I M
  have h := congrArg (C.homologyι 0) hαβ
  rw [smoothCocycleClass_homologyι, smoothCocycleClass_homologyι] at h
  change (C.sc 0).pOpcycles (α : SmoothCochain I M 0) =
    (C.sc 0).pOpcycles (β : SmoothCochain I M 0) at h
  have h' : (α : SmoothCochain I M 0) - β ∈
      (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range :=
    (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).mp h
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h'
  exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h'))

theorem kroneckerChain_smoothCoboundary_of_mem_smoothCycles (k : ℕ) (g : SmoothCochain I M k)
    {z : SmoothChain I M (k + 1)} (hz : z ∈ smoothCycles I M (k + 1)) :
    kroneckerChain I M (k + 1) (smoothCoboundary k g) z = 0 := by
  rw [kroneckerChain_smoothCoboundary, mem_smoothCycles_succ.mp hz, map_zero]

theorem kroneckerChain_smoothBoundary_of_cocycle (k : ℕ) {f : SmoothCochain I M k}
    (hf : smoothCoboundary k f = 0) (b : SmoothChain I M (k + 1)) :
    kroneckerChain I M k f (smoothBoundary k b) = 0 := by
  rw [← kroneckerChain_smoothCoboundary, hf, map_zero, LinearMap.zero_apply]

/-- A cocycle whose class vanishes pairs to zero with every cycle. -/
theorem kroneckerChain_eq_zero_of_smoothCocycleClass_eq_zero (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) (hf : smoothCocycleClass k f = 0)
    {z : SmoothChain I M k} (hz : z ∈ smoothCycles I M k) :
    kroneckerChain I M k f z = 0 := by
  cases k with
  | zero =>
    have h0 : f = 0 := homCocycleClass_zero_injective (hf.trans (map_zero _).symm)
    rw [h0, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | succ k =>
    obtain ⟨g, hg⟩ := (smoothCocycleClass_eq_iff k f 0).mp (hf.trans (map_zero _).symm)
    have h1 : (f : SmoothCochain I M (k + 1)) = smoothCoboundary k g := by
      rw [hg, ZeroMemClass.coe_zero, sub_zero]
    rw [h1]
    exact kroneckerChain_smoothCoboundary_of_mem_smoothCycles k g hz

/-- The Kronecker evaluation of cocycles on cycles. -/
def kroneckerCocycle (k : ℕ) :
    (smoothCoboundary (I := I) (M := M) k).ker →ₗ[ℝ] smoothCycles I M k →ₗ[ℝ] ℝ :=
  ((kroneckerChain I M k).comp (smoothCoboundary k).ker.subtype).compl₂
    (smoothCycles I M k).subtype

theorem kroneckerCocycle_apply (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker)
    (z : smoothCycles I M k) : kroneckerCocycle k f z = kroneckerChain I M k f z :=
  rfl

theorem kroneckerCocycle_eq_zero_of_smoothCycleClass_eq_zero (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) (z : smoothCycles I M k)
    (hz : smoothCycleClass k z = 0) : kroneckerCocycle k f z = 0 := by
  obtain ⟨b, hb⟩ := (smoothCycleClass_eq_zero_iff k z).mp hz
  rw [kroneckerCocycle_apply, ← hb]
  exact kroneckerChain_smoothBoundary_of_cocycle k (LinearMap.mem_ker.mp f.2) b

/-- The functional on homology defined by a cocycle. -/
def kroneckerHomology (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker) :
    Module.Dual ℝ (smoothSingularHomology I M k) :=
  descSurjective (A := smoothCycles I M k) (B := smoothSingularHomology I M k) (C := ℝ)
    (smoothCycleClass k) (smoothCycleClass_surjective k) (kroneckerCocycle k f)
    (kroneckerCocycle_eq_zero_of_smoothCycleClass_eq_zero k f)

theorem kroneckerHomology_apply (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker)
    (z : smoothCycles I M k) :
    kroneckerHomology k f (smoothCycleClass k z) = kroneckerChain I M k f z := by
  rw [kroneckerHomology, descSurjective_apply, kroneckerCocycle_apply]

/-- `kroneckerHomology` as a linear map in the cocycle. -/
def kroneckerHomologyLinear (k : ℕ) :
    (smoothCoboundary (I := I) (M := M) k).ker →ₗ[ℝ]
      Module.Dual ℝ (smoothSingularHomology I M k) where
  toFun := kroneckerHomology k
  map_add' f g := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
    rw [LinearMap.add_apply, kroneckerHomology_apply, kroneckerHomology_apply,
      kroneckerHomology_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c f := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
    rw [LinearMap.smul_apply, kroneckerHomology_apply, kroneckerHomology_apply,
      Submodule.coe_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem kroneckerHomologyLinear_eq_zero_of_smoothCocycleClass_eq_zero (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) (hf : smoothCocycleClass k f = 0) :
    kroneckerHomologyLinear k f = 0 := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [LinearMap.zero_apply]
  exact (kroneckerHomology_apply k f z).trans
    (kroneckerChain_eq_zero_of_smoothCocycleClass_eq_zero k f hf z.2)

variable (I M) in
/-- **The Kronecker pairing** `H^k(M) → (H_k(M))^*` of smooth singular cohomology and homology,
`⟨[f], [z]⟩ = ∑ σ, z σ * f σ`. -/
def kroneckerPairing (k : ℕ) :
    smoothSingularCohomology I M k →ₗ[ℝ] Module.Dual ℝ (smoothSingularHomology I M k) :=
  descSurjective (A := (smoothCoboundary (I := I) (M := M) k).ker)
    (B := smoothSingularCohomology I M k) (C := Module.Dual ℝ (smoothSingularHomology I M k))
    (smoothCocycleClass k) (smoothCocycleClass_surjective k)
    (kroneckerHomologyLinear k) (kroneckerHomologyLinear_eq_zero_of_smoothCocycleClass_eq_zero k)

theorem kroneckerPairing_apply (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker)
    (z : smoothCycles I M k) :
    kroneckerPairing I M k (smoothCocycleClass k f) (smoothCycleClass k z) =
      kroneckerChain I M k f z := by
  rw [kroneckerPairing, descSurjective_apply]
  exact kroneckerHomology_apply k f z

end IndexTheory.DeRham
