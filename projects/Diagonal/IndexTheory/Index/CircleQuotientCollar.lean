import IndexTheory.Index.OrbitPrincipalFiber
import Mathlib.Tactic.Linter

/-!
# Collars on orbit quotients from equivariant cylinder embeddings

Let `Circle` act continuously on `Y`. Let `Ψ : (0,1) × S(K) → Y` be an open embedding that
is equivariant in the sphere variable, where `S(K)` is the unit sphere of a complex normed
space `K` with its weight-one circle action.

Then `Ψ` descends to an open embedding `(0,1) × CircleQuotient K → Y / Circle`, given by
`(t, [v]) ↦ [Ψ (t, v)]`. This is how a radial collar of an orbit quotient is produced from
an equivariant radial parametrization upstairs.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.CircleQuotientCollar
open Set Topology OrbitPrincipalFiber
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
  {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousConstSMul Circle Y]

/-- The collar map `(t, [v]) ↦ [Ψ (t, v)]`. -/
def collarOf (Ψ : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y))
    (hΨ : ∀ t (z : Circle) v, Ψ (t, z • v) = z • Ψ (t, v)) :
    Ioo (0 : ℝ) 1 × CircleQuotient K → QuotientBase (X := Y) :=
  fun p => Quotient.lift (fun v => OrbitPrincipalFiber.projection (Ψ (p.1, v)))
    (fun v w (hvw : MulAction.orbitRel Circle (UnitSphere K) v w) => by
      obtain ⟨z, hz⟩ := hvw
      rw [← hz]
      change OrbitPrincipalFiber.projection (Ψ (p.1, z • w)) = _
      rw [hΨ, OrbitPrincipalFiber.projection_smul]) p.2

omit [ContinuousConstSMul Circle Y] in
theorem collarOf_mk (Ψ : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y))
    (hΨ : ∀ t (z : Circle) v, Ψ (t, z • v) = z • Ψ (t, v)) (t : Ioo (0 : ℝ) 1) (v : UnitSphere K) :
    collarOf Ψ hΨ (t, Quotient.mk _ v) = OrbitPrincipalFiber.projection (Ψ (t, v)) := rfl

/-- The product of the identity with the sphere orbit map is an open quotient map. -/
theorem isOpenQuotientMap_prod :
    IsOpenQuotientMap (Prod.map (id : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1)
      (Quotient.mk (MulAction.orbitRel Circle (UnitSphere K)))) :=
  IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk

omit [ContinuousConstSMul Circle Y] in
theorem collarOf_comp (Ψ : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y))
    (hΨ : ∀ t (z : Circle) v, Ψ (t, z • v) = z • Ψ (t, v)) :
    collarOf Ψ hΨ ∘ Prod.map id (Quotient.mk (MulAction.orbitRel Circle (UnitSphere K))) =
      OrbitPrincipalFiber.projection ∘ Ψ := by
  funext p
  rfl

omit [ContinuousConstSMul Circle Y] in
theorem continuous_collarOf (Ψ : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y))
    (hΨ : ∀ t (z : Circle) v, Ψ (t, z • v) = z • Ψ (t, v)) : Continuous (collarOf Ψ hΨ) := by
  rw [isOpenQuotientMap_prod.isQuotientMap.continuous_iff, collarOf_comp]
  exact continuous_quot_mk.comp Ψ.continuous

omit [ContinuousConstSMul Circle Y] in
theorem injective_collarOf (Ψ : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y))
    (hΨ : ∀ t (z : Circle) v, Ψ (t, z • v) = z • Ψ (t, v)) (hinj : Function.Injective Ψ) :
    Function.Injective (collarOf Ψ hΨ) := by
  rintro ⟨t, q⟩ ⟨t', q'⟩ h
  induction q using Quotient.inductionOn with
  | h v =>
  induction q' using Quotient.inductionOn with
  | h v' =>
  have h' : OrbitPrincipalFiber.projection (Ψ (t, v)) = OrbitPrincipalFiber.projection (Ψ (t', v')) := h
  obtain ⟨z, hz⟩ := Quotient.exact h'
  have hzz : Ψ (t', z • v') = Ψ (t, v) := by rw [hΨ]; exact hz
  have hp := hinj hzz
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, hv⟩ := hp
  refine Prod.ext rfl (Quotient.sound ⟨z, hv⟩)

theorem isOpenMap_collarOf (Ψ : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y))
    (hΨ : ∀ t (z : Circle) v, Ψ (t, z • v) = z • Ψ (t, v)) (hopen : IsOpenMap Ψ) :
    IsOpenMap (collarOf Ψ hΨ) := by
  rw [isOpenQuotientMap_prod.isOpenMap_iff, collarOf_comp]
  exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap.comp hopen

/-- An equivariant open embedding of the cylinder gives an open embedding of the collar. -/
theorem isOpenEmbedding_collarOf (Ψ : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y))
    (hΨ : ∀ t (z : Circle) v, Ψ (t, z • v) = z • Ψ (t, v)) (he : IsOpenEmbedding Ψ) :
    IsOpenEmbedding (collarOf Ψ hΨ) :=
  .of_continuous_injective_isOpenMap (continuous_collarOf Ψ hΨ) (injective_collarOf Ψ hΨ he.injective)
    (isOpenMap_collarOf Ψ hΨ he.isOpenMap)

end IndexTheory.Index.CircleQuotientCollar
#lint- only unusedArguments simpNF checkType synTaut
