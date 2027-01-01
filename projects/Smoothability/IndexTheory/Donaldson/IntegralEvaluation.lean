/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Adapted from the source recorded in source-provenance.json for the isolated
Lean 4.36 integration. The original producer file is unchanged.
-/
module

public import IndexTheory.Donaldson.BoundaryEvaluation
public import IndexTheory.Donaldson.HomologyOne
public import TauCeti.LinearAlgebra.FreeModule.PID
public import DifferentialGeometry.Topology.Homology.UniversalCoefficientsOne

/-!
# Actual integral Kronecker evaluation and degree-two universal coefficients

Evaluation is the normalized cap evaluation already used by the intersection form.
The representative calculation below identifies it with ordinary cochain evaluation.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology
universe u
variable {X : Type u} [TopologicalSpace X]

/-- The homological augmentation evaluates a zero-cycle by the sum of its coefficients. -/
theorem zeroAugmentation_class (c : (integralSingularChains X).X 0) :
    integralZeroAugmentation (integralZeroChainClass c) = integralSingularAugmentation c := by
  have h : integralZeroAugmentation.comp integralZeroChainClass =
      (integralSingularAugmentation (X := X)) := by
    apply (integralSingularChainBasis 0 X).ext
    intro σ
    rw [integralSingularChainBasis_apply, LinearMap.comp_apply,
      integralSingularAugmentation_simplex]
    simpa only [integralVertexChain, Equiv.symm_apply_apply] using
      integralZeroAugmentation_vertex (TopCat.toSSetObj₀Equiv σ)
  exact LinearMap.congr_fun h c

/-- With cap output degree zero, normalization gives literal cochain evaluation. -/
theorem augmentation_cap_chain (n : ℕ) (φ : integralSingularCochain n X)
    (c : (integralSingularChains X).X n) :
    integralSingularAugmentation (integralSingularCapProduct n 0 φ c) = (φ c).down := by
  have h : integralSingularAugmentation.comp (integralSingularCapProduct n 0 φ) =
      (ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).toLinearMap.comp φ := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    simp only [integralSingularChainBasis_apply, LinearMap.comp_apply]
    erw [integralSingularCapProduct_simplex n 0 φ σ, map_zsmul,
      integralSingularAugmentation_simplex, zsmul_eq_mul, mul_one]
    have hs : SimplexCategory.subinterval 0 n (by omega : 0 + n ≤ n) = 𝟙 ⦋n⦌ := by
      ext i
      simp [SimplexCategory.subinterval]
    rw [hs, op_id]
    erw [(TopCat.toSSet.obj (TopCat.of X)).map_id (Opposite.op ⦋n⦌)]
    rfl
  exact LinearMap.congr_fun h c

/-- On the actual categorical (co)homology classes, cap evaluation is evaluation
of the SAME cochain on the SAME chain, with no new comparison carrier. -/
theorem capEvaluation_class (n : ℕ)
    (φ : LinearMap.ker ((integralSingularCochains X).sc n).g.hom)
    (c : LinearMap.ker ((integralSingularChains X).sc n).g.hom) :
    capEvaluation n (moduleHomologyClass ((integralSingularCochains X).sc n) φ)
      (moduleHomologyClass ((integralSingularChains X).sc n) c) =
      ((show integralSingularCochain n X from φ.val) c.val).down := by
  unfold capEvaluation
  erw [integralSingularCohomologyCapProduct_class n 0 φ c]
  change integralZeroAugmentation
    (integralZeroChainClass (integralSingularCapCycleMap n 0 φ.val _ c).val) = _
  erw [integralSingularCapCycleMap_apply, zeroAugmentation_class]
  exact augmentation_cap_chain n φ.val c.val

/-- The natural evaluation map, with the integer normalization fixed by vertices. -/
def capEvaluationLinearMap (n : ℕ) : integralSingularCohomology n X →ₗ[ℤ]
    (integralSingularHomology n X →ₗ[ℤ] ℤ) where
  toFun a := integralZeroAugmentation.comp (integralSingularCohomologyCapProduct n 0 a)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp [integer_smul_linearMap_apply]

@[simp] theorem capEvaluationLinearMap_apply (n : ℕ)
    (a : integralSingularCohomology n X) (c : integralSingularHomology n X) :
    capEvaluationLinearMap n a c = capEvaluation n a c := rfl

section Splitting
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
local instance (priority := 2000) submoduleIntModule (S : _root_.Submodule ℤ A) :
    Module ℤ S := S.module

/-- A kernel splits whenever the target is a free abelian group. No finite-rank
hypothesis is made: singular chain groups have arbitrary rank. -/
theorem exists_kernel_retraction [Module.Free ℤ B] (f : A →ₗ[ℤ] B) :
    ∃ r : A →ₗ[ℤ] f.ker, ∀ z : f.ker, r z.val = z := by
  let : Module.Free ℤ f.range := Submodule.free_of_isPrincipalIdealRing f.range
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (f.surjective_rangeRestrict))
  let g : A →ₗ[ℤ] A := LinearMap.id - s.comp f.rangeRestrict
  have hg (x : A) : f (g x) = 0 := by
    have h := congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
    change f (s (f.rangeRestrict x)) = f x at h
    simp [g, map_sub, h]
  refine ⟨g.codRestrict f.ker hg, ?_⟩
  intro z
  apply Subtype.ext
  change z.val - s (f.rangeRestrict z.val) = z.val
  have hz : f.rangeRestrict z.val = 0 := Subtype.ext z.property
  rw [hz, map_zero, sub_zero]

end Splitting

/-- Every integral homology functional is represented by a cohomology class.
The proof uses an actual retraction of singular cycles, so needs no finite generation. -/
theorem capEvaluation_surjective (n : ℕ) :
    Function.Surjective (capEvaluationLinearMap (X := X) n) := by
  intro l
  let S := (integralSingularChains X).sc n
  let : Module.Free ℤ S.X₃ := integralSingularChain_free _ X
  obtain ⟨r, hr⟩ := exists_kernel_retraction S.g.hom
  let φ : integralSingularCochain n X :=
    (ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
      (l.comp ((moduleHomologyClass S).comp r))
  have hφ : integralSingularCoboundary X n (n + 1) φ = 0 := by
    apply LinearMap.ext
    intro c
    change φ ((integralSingularChains X).d (n + 1) n c) = 0
    let c' : S.X₁ := ((integralSingularChains X).xPrevIso
      (i := n + 1) (j := n) rfl).inv c
    have hc : S.f c' = (integralSingularChains X).d (n + 1) n c := by
      change (integralSingularChains X).dTo n c' = _
      rw [(integralSingularChains X).dTo_eq (i := n + 1) rfl]
      change (integralSingularChains X).d (n + 1) n
        (((integralSingularChains X).xPrevIso (i := n + 1) (j := n) rfl).hom c') = _
      congr 1
      exact ConcreteCategory.congr_hom
        ((integralSingularChains X).xPrevIso (i := n + 1) (j := n) rfl).inv_hom_id c
    let z : S.g.hom.ker := S.moduleCatToCycles c'
    have hz : r ((integralSingularChains X).d (n + 1) n c) = z := by
      rw [← hc]
      exact hr z
    have hzero : moduleHomologyClass S z = 0 :=
      (moduleHomologyClass_eq_zero_iff S z).mpr ⟨c', rfl⟩
    change ULift.up (l (moduleHomologyClass S
      (r ((integralSingularChains X).d (n + 1) n c)))) = 0
    rw [hz, hzero]
    erw [map_zero]
    rfl
  let coc : LinearMap.ker ((integralSingularCochains X).sc n).g.hom := ⟨φ, by
    change integralSingularCoboundary X n ((ComplexShape.up ℕ).next n) φ = 0
    rw [CochainComplex.next]
    exact hφ⟩
  refine ⟨moduleHomologyClass ((integralSingularCochains X).sc n) coc, ?_⟩
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective S a
  change capEvaluation n _ _ = _
  erw [capEvaluation_class n coc z]
  change l (moduleHomologyClass S (r z.val)) = l (moduleHomologyClass S z)
  rw [hr]

/-- Vanishing of actual H₁ removes the degree-two kernel of evaluation.
This is the exact topological hypothesis; no finite generation or manifold input is used. -/
theorem capEvaluation_two_injective_of_homology_one_zero
    (hH1 : ∀ a : integralSingularHomology 1 X, a = 0) :
    Function.Injective (capEvaluationLinearMap (X := X) 2) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 2) a
  have heval (z : LinearMap.ker ((integralSingularChains X).sc 2).g.hom) :
      (show integralSingularCochain 2 X from φ.val) z.val = 0 := by
    apply ULift.ext
    have h := LinearMap.congr_fun ha (moduleHomologyClass ((integralSingularChains X).sc 2) z)
    change capEvaluation 2 _ _ = 0 at h
    erw [capEvaluation_class 2 φ z] at h
    exact h
  let S := integralSingularCycles 0 X
  let : Module ℤ S := (integralSingularCycles 0 X).module
  let : Module.Free ℤ S :=
    Submodule.free_of_isPrincipalIdealRing (integralSingularCycles 0 X)
  let b := integralSingularBoundaryToCycles 0 X
  have hsurj : Function.Surjective b := by
    intro z
    exact (integralSingularCycleClass_eq_zero_iff 0 X z).mp (hH1 _)
  obtain ⟨s, hs⟩ := b.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨r, hr⟩ := exists_kernel_retraction ((integralSingularChains X).d 1 0).hom
  let ψ : integralSingularCochain 1 X :=
    (show integralSingularCochain 2 X from φ.val).comp (s.comp r)
  have hψ : integralSingularCoboundary X 1 2 ψ = φ.val := by
    apply LinearMap.ext
    intro c
    change (show integralSingularCochain 2 X from φ.val)
      (s (r ((integralSingularChains X).d 2 1 c))) =
      (show integralSingularCochain 2 X from φ.val) c
    let z : S := b c
    have hrz : r ((integralSingularChains X).d 2 1 c) = z := hr z
    rw [hrz]
    have hs' : (integralSingularChains X).d 2 1 (s z) =
        (integralSingularChains X).d 2 1 c :=
      congrArg Subtype.val (LinearMap.congr_fun hs z)
    have hcycle : (integralSingularChains X).d 2 1 (s z - c) = 0 := by
      rw [map_sub, hs', sub_self]
    have hv := heval ⟨s z - c, by
      change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) (s z - c) = 0
      rw [ChainComplex.next_nat_succ]
      exact hcycle⟩
    change (show integralSingularCochain 2 X from φ.val) (s z - c) = 0 at hv
    rw [map_sub, sub_eq_zero] at hv
    exact hv
  apply (moduleHomologyClass_eq_zero_iff ((integralSingularCochains X).sc 2) φ).mpr
  let e := (integralSingularCochains X).xPrevIso (i := 1) (j := 2) rfl
  refine ⟨e.inv ψ, ?_⟩
  change (integralSingularCochains X).dTo 2 (e.inv ψ) = φ.val
  erw [(integralSingularCochains X).dTo_eq (i := 1) rfl]
  change integralSingularCoboundary X 1 2 (e.hom (e.inv ψ)) = φ.val
  have he : e.hom (e.inv ψ) = ψ := ConcreteCategory.congr_hom e.inv_hom_id ψ
  rw [he]
  exact hψ

/-- The degree-two integral universal coefficient isomorphism uses the natural
normalized evaluation, provided actual first integral homology vanishes. -/
theorem capEvaluation_two_bijective_of_homology_one_zero
    (hH1 : ∀ a : integralSingularHomology 1 X, a = 0) :
    Function.Bijective (capEvaluationLinearMap (X := X) 2) :=
  ⟨capEvaluation_two_injective_of_homology_one_zero hH1, capEvaluation_surjective 2⟩

/-- Actual integral H² identifies with the integral dual of actual H₂. -/
def integralEvaluationTwoEquivOfH1Zero
    (hH1 : ∀ a : integralSingularHomology 1 X, a = 0) :
    IntegralH2 X ≃ₗ[ℤ] (integralSingularHomology 2 X →ₗ[ℤ] ℤ) :=
  LinearEquiv.ofBijective (capEvaluationLinearMap 2)
    (capEvaluation_two_bijective_of_homology_one_zero hH1)

@[simp] theorem integralEvaluationTwoEquivOfH1Zero_apply
    (hH1 : ∀ a : integralSingularHomology 1 X, a = 0)
    (a : IntegralH2 X) (c : integralSingularHomology 2 X) :
    integralEvaluationTwoEquivOfH1Zero hH1 a c = capEvaluation 2 a c := rfl

/-- The natural evaluation itself, rather than a chosen splitting, commutes with maps. -/
theorem capEvaluationLinearMap_natural {Y : Type u} [TopologicalSpace Y]
    (n : ℕ) (f : ContinuousMap X Y) (a : integralSingularCohomology n Y)
    (c : integralSingularHomology n X) :
    capEvaluationLinearMap n (integralSingularCohomologyMap n f a) c =
      capEvaluationLinearMap n a (integralSingularHomologyMap n f c) :=
  capEvaluation_natural n f a c

end IndexTheory.Donaldson

namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- A simply connected space has the actual natural integral degree-two UCT bijection. -/
theorem capEvaluation_two_bijective :
    Function.Bijective (capEvaluationLinearMap (X := X) 2) :=
  capEvaluation_two_bijective_of_homology_one_zero integralHomology_one_eq_zero

/-- The simply connected specialization needs no compactness or manifold hypothesis. -/
def integralEvaluationTwoEquiv :
    IntegralH2 X ≃ₗ[ℤ] (integralSingularHomology 2 X →ₗ[ℤ] ℤ) :=
  integralEvaluationTwoEquivOfH1Zero integralHomology_one_eq_zero

@[simp] theorem integralEvaluationTwoEquiv_apply (a : IntegralH2 X)
    (c : integralSingularHomology 2 X) :
    integralEvaluationTwoEquiv a c = capEvaluation 2 a c := rfl

end IndexTheory.Donaldson
