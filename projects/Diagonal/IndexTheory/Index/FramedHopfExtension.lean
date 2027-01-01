import IndexTheory.Index.OriginalHopfClassNaturality
import Mathlib.Tactic.Linter

/-!
# The constructed Euler class of a framed circle bundle restricts to the Hopf class

Let `Y` be a principal circle space, with the original circle action, fibre bundle and
principal structure, over a compact orbit base `QuotientBase Y`. Let `σ` map the actual
reducible link `CircleQuotient K` into that base, and suppose `σ` lifts equivariantly to the
unit sphere: there is an equivariant `h : S(K) → Y` with `σ [x] = [h x]`.

Then the constructed weight-`n` Euler class of `Y` pulls back along `σ` to the original
weight-`n` Hopf class of `ℙ(K)`, transported along the actual quotient homeomorphism. The
proof is Codex's proved retained-class pullback identity; no Chern naturality is assumed.

This is the mechanism by which the circle bundle of framed configurations extends the
link's Hopf class over the moduli space. Building that bundle and its equivariant boundary
lift is not done here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.FramedHopfExtension
open Set Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient quotientHomeomorph quotientHomeomorph_mk)
open OriginalHopfConstructedClass OriginalHopfClassNaturality

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [IsCancelSMul Circle Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  [CompactSpace (QuotientBase (X := Y))]

omit [FiniteDimensional ℂ K] [IsCancelSMul Circle Y] [FiberBundle Circle (Fiber (X := Y))]
  [Bundle.IsPrincipalBundle (Fiber (X := Y))] [CompactSpace (QuotientBase (X := Y))] in
/-- A link map into the orbit base with an equivariant sphere lift factors through the
actual retained base map. -/
theorem eq_baseMap_comp_of_lift (σ : C(CircleQuotient K, QuotientBase (X := Y)))
    (h : C(UnitSphere K, Y)) (heq : ∀ (z : Circle) x, h (z • x) = z • h x)
    (hlift : ∀ x : UnitSphere K, σ (Quotient.mk _ x) = OrbitPrincipalFiber.projection (h x)) :
    σ = (baseMap h heq).comp ⟨quotientHomeomorph (E := K), (quotientHomeomorph (E := K)).continuous⟩ := by
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    change σ (Quotient.mk _ x) = HopfRestriction.baseMap h heq (quotientHomeomorph (Quotient.mk _ x))
    rw [hlift, quotientHomeomorph_mk, HopfRestriction.baseMap_projection]

/-- The constructed Euler class of `Y` pulls back to the original Hopf class along every
link map with an equivariant sphere lift. -/
theorem eulerClass_pullback_of_lift (σ : C(CircleQuotient K, QuotientBase (X := Y)))
    (h : C(UnitSphere K, Y)) (heq : ∀ (z : Circle) x, h (z • x) = z • h x)
    (hlift : ∀ x : UnitSphere K, σ (Quotient.mk _ x) = OrbitPrincipalFiber.projection (h x)) (n : ℤ) :
    integralSingularCohomologyMap 2 σ (OrbitLineConstructedEulerClass.eulerClass (X := Y) n) =
      integralSingularCohomologyMap 2 ⟨quotientHomeomorph (E := K), (quotientHomeomorph (E := K)).continuous⟩
        (projectiveClass (E := K) n) := by
  rw [eq_baseMap_comp_of_lift σ h heq hlift, integralSingularCohomologyMap_comp, LinearMap.comp_apply,
    retained_class_pullback]

end IndexTheory.Index.FramedHopfExtension
#lint- only unusedArguments simpNF checkType synTaut
