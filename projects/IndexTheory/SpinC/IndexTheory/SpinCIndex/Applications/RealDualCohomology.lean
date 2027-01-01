import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Natural real-valued cohomology of an integral short complex

For an arbitrary short complex `S` of integer modules, take actual
integer-linear functionals into the real numbers and reverse the arrows.
Evaluation gives a real-linear equivalence from the homology of this dual
complex to the real-valued integral dual of `S.homology`. Its cycle formula
and contravariant naturality use the original categorical homology classes.

The proof extends real functionals using injectivity over the integers
(divisibility and Baer's criterion). No finite generation, freeness, vanishing
of H1, topology, orientation or index hypothesis is used. This is an algebraic
support result, not the missing integral-coefficient comparison `C_REAL`.
In particular it does not identify any auxiliary cochain carrier with the
project's continuous or smooth singular cohomology without a further map.
-/

noncomputable section
open CategoryTheory
open DifferentialGeometry.Topology
namespace IndexTheory.SpinCIndex.RealDualCohomology
universe u

local instance (priority := 2000) submoduleIntModule
    {A : Type*} [AddCommGroup A] [Module ℤ A] (P : Submodule ℤ A) :
    Module ℤ P := P.module

local instance (priority := 2000) quotientIntModule
    {A : Type*} [AddCommGroup A] [Module ℤ A] (P : Submodule ℤ A) :
    Module ℤ (A ⧸ P) := Submodule.Quotient.module P

private instance : Module.Injective ℤ ℝ :=
  (Module.Baer.of_divisible ℝ).injective

private theorem factor_real_functional {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (f : A →ₗ[ℤ] B) (φ : A →ₗ[ℤ] ℝ) (h : f.ker ≤ φ.ker) :
    ∃ ψ : B →ₗ[ℤ] ℝ, ψ.comp f = φ := by
  let l : f.range →ₗ[ℤ] ℝ := (f.ker.liftQ φ h).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := Module.Injective.extension_property ℤ ℝ _ _
    f.range.subtype Subtype.val_injective l
  refine ⟨ψ, ?_⟩
  ext x
  have hx := LinearMap.congr_fun hψ ⟨f x, ⟨x, rfl⟩⟩
  change ψ (f x) = (f.ker.liftQ φ h) (f.quotKerEquivRange.symm ⟨f x, ⟨x, rfl⟩⟩) at hx
  have he : f.quotKerEquivRange.symm ⟨f x, ⟨x, rfl⟩⟩ = f.ker.mkQ x :=
    f.quotKerEquivRange.symm_apply_apply (f.ker.mkQ x)
  rw [he] at hx
  exact hx

variable (S : ShortComplex (ModuleCat.{u} ℤ))

/-- The real-valued integer-linear dual of the supplied short complex. -/
def realDual : ShortComplex (ModuleCat.{u} ℝ) :=
  ShortComplex.moduleCatMk (S.g.hom.lcomp ℝ ℝ) (S.f.hom.lcomp ℝ ℝ) (by
    ext φ x
    change φ (S.g (S.f x)) = 0
    rw [S.moduleCat_zero_apply, map_zero])

private def evalCycle (φ : LinearMap.ker (realDual S).g.hom) :
    S.homology →ₗ[ℤ] ℝ :=
  ((LinearMap.range S.moduleCatToCycles).liftQ
    (φ.val.comp S.g.hom.ker.subtype) (by
      rintro _ ⟨b, rfl⟩
      exact LinearMap.congr_fun φ.property b)).comp S.moduleCatHomologyIso.hom.hom

private theorem evalCycle_class (φ : LinearMap.ker (realDual S).g.hom)
    (z : LinearMap.ker S.g.hom) :
    evalCycle S φ (moduleHomologyClass S z) = (show S.X₂ →ₗ[ℤ] ℝ from φ.val) z.val := by
  change ((LinearMap.range S.moduleCatToCycles).liftQ
    (φ.val.comp S.g.hom.ker.subtype) (by
      rintro _ ⟨b, rfl⟩
      exact LinearMap.congr_fun φ.property b))
    (S.moduleCatHomologyIso.hom (moduleHomologyClass S z)) = _
  rw [moduleHomologyClass_quotient]
  rfl

private def evaluationOnCycles : LinearMap.ker (realDual S).g.hom →ₗ[ℝ]
    (S.homology →ₗ[ℤ] ℝ) where
  toFun := evalCycle S
  map_add' φ ψ := by
    ext a
    obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective S a
    change evalCycle S (φ + ψ) (moduleHomologyClass S z) =
      evalCycle S φ (moduleHomologyClass S z) + evalCycle S ψ (moduleHomologyClass S z)
    rw [evalCycle_class, evalCycle_class, evalCycle_class]
    rfl
  map_smul' r φ := by
    ext a
    obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective S a
    change evalCycle S (r • φ) (moduleHomologyClass S z) =
      r • evalCycle S φ (moduleHomologyClass S z)
    rw [evalCycle_class, evalCycle_class]
    rfl

private theorem evaluationOnCycles_boundary (b : (realDual S).X₁) :
    evaluationOnCycles S ((realDual S).moduleCatToCycles b) = 0 := by
  ext a
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective S a
  change evalCycle S _ _ = 0
  rw [evalCycle_class]
  change (show S.X₃ →ₗ[ℤ] ℝ from b) (S.g z.val) = 0
  rw [z.property, map_zero]

/-- Canonical evaluation on the original categorical homology objects. -/
def evaluation : (realDual S).homology →ₗ[ℝ] (S.homology →ₗ[ℤ] ℝ) :=
  ((LinearMap.range (realDual S).moduleCatToCycles).liftQ (evaluationOnCycles S)
    (by rintro _ ⟨b, rfl⟩; exact evaluationOnCycles_boundary S b)).comp
      (realDual S).moduleCatHomologyIso.hom.hom

/-- The pairing evaluates the same cocycle on the same cycle. -/
theorem evaluation_class (φ : LinearMap.ker (realDual S).g.hom)
    (z : LinearMap.ker S.g.hom) :
    evaluation S (moduleHomologyClass (realDual S) φ) (moduleHomologyClass S z) =
      (show S.X₂ →ₗ[ℤ] ℝ from φ.val) z.val := by
  change ((LinearMap.range (realDual S).moduleCatToCycles).liftQ (evaluationOnCycles S)
    (by rintro _ ⟨b, rfl⟩; exact evaluationOnCycles_boundary S b))
    ((realDual S).moduleCatHomologyIso.hom (moduleHomologyClass (realDual S) φ))
      (moduleHomologyClass S z) = _
  rw [moduleHomologyClass_quotient]
  exact evalCycle_class S φ z

/-- Every homology functional extends to an actual cocycle. -/
theorem evaluation_surjective : Function.Surjective (evaluation S) := by
  intro l
  obtain ⟨φ, hφ⟩ := Module.Injective.extension_property ℤ ℝ _ _
    S.g.hom.ker.subtype Subtype.val_injective (l.comp (moduleHomologyClass S))
  have hc : (realDual S).g φ = 0 := by
    apply LinearMap.ext
    intro b
    have h := LinearMap.congr_fun hφ (S.moduleCatToCycles b)
    have hz : moduleHomologyClass S (S.moduleCatToCycles b) = 0 :=
      (moduleHomologyClass_eq_zero_iff S _).mpr ⟨b, rfl⟩
    change φ (S.f b) = 0
    change φ (S.f b) = l (moduleHomologyClass S (S.moduleCatToCycles b)) at h
    rw [h, hz, map_zero]
  refine ⟨moduleHomologyClass (realDual S) ⟨φ, hc⟩, ?_⟩
  ext a
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective S a
  rw [evaluation_class]
  exact LinearMap.congr_fun hφ z

/-- A cocycle annihilating all cycles is an actual coboundary. -/
theorem evaluation_injective : Function.Injective (evaluation S) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective (realDual S) a
  have hker : S.g.hom.ker ≤ (show S.X₂ →ₗ[ℤ] ℝ from φ.val).ker := by
    intro x hx
    have h := LinearMap.congr_fun ha (moduleHomologyClass S ⟨x, hx⟩)
    rw [evaluation_class] at h
    exact h
  obtain ⟨ψ, hψ⟩ := factor_real_functional S.g.hom φ.val hker
  exact (moduleHomologyClass_eq_zero_iff (realDual S) φ).mpr ⟨ψ, hψ⟩

/-- Real-valued cohomology identifies with the real dual of integral homology. -/
def evaluationEquiv : (realDual S).homology ≃ₗ[ℝ] (S.homology →ₗ[ℤ] ℝ) :=
  LinearEquiv.ofBijective (evaluation S) ⟨evaluation_injective S, evaluation_surjective S⟩

/-- The equivalence retains literal representative evaluation. -/
theorem evaluationEquiv_class (φ : LinearMap.ker (realDual S).g.hom)
    (z : LinearMap.ker S.g.hom) :
    evaluationEquiv S (moduleHomologyClass (realDual S) φ) (moduleHomologyClass S z) =
      (show S.X₂ →ₗ[ℤ] ℝ from φ.val) z.val :=
  evaluation_class S φ z

variable {S} {T : ShortComplex (ModuleCat.{u} ℤ)}

/-- Precomposition by the original chain map, with the arrows reversed. -/
def realDualMap (f : S ⟶ T) : realDual T ⟶ realDual S where
  τ₁ := ModuleCat.ofHom (f.τ₃.hom.lcomp ℝ ℝ)
  τ₂ := ModuleCat.ofHom (f.τ₂.hom.lcomp ℝ ℝ)
  τ₃ := ModuleCat.ofHom (f.τ₁.hom.lcomp ℝ ℝ)
  comm₁₂ := by
    ext φ
    change ((show T.X₃ →ₗ[ℤ] ℝ from φ).comp f.τ₃.hom).comp S.g.hom =
      ((show T.X₃ →ₗ[ℤ] ℝ from φ).comp T.g.hom).comp f.τ₂.hom
    ext x
    exact congrArg (show T.X₃ →ₗ[ℤ] ℝ from φ)
      (ConcreteCategory.congr_hom f.comm₂₃ x).symm
  comm₂₃ := by
    ext φ
    change ((show T.X₂ →ₗ[ℤ] ℝ from φ).comp f.τ₂.hom).comp S.f.hom =
      ((show T.X₂ →ₗ[ℤ] ℝ from φ).comp T.f.hom).comp f.τ₁.hom
    ext x
    exact congrArg (show T.X₂ →ₗ[ℤ] ℝ from φ)
      (ConcreteCategory.congr_hom f.comm₁₂ x).symm

/-- Evaluation commutes with the supplied map on both original homology objects. -/
theorem evaluation_natural (f : S ⟶ T) (a : (realDual T).homology)
    (z : S.homology) :
    evaluation S (ShortComplex.homologyMap (realDualMap f) a) z =
      evaluation T a (ShortComplex.homologyMap f z) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective (realDual T) a
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective S z
  rw [moduleHomologyClass_map, moduleHomologyClass_map,
    evaluation_class, evaluation_class]
  rfl

end IndexTheory.SpinCIndex.RealDualCohomology
