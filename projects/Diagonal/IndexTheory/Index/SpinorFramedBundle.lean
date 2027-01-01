import IndexTheory.Index.CircleCoordinateBundle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Tactic.Linter

/-!
# A nowhere-vanishing weight-one spinor map makes a circle space principal

Let `Circle` act continuously on `X`, and let `s : X → V` be a continuous map to a complex
normed space. Suppose `s` is weight-one equivariant, `s (z • x) = z • s x`, and vanishes
nowhere. In the Seiberg–Witten model `s` is the physical spinor `u + ψ` of an irreducible
configuration.

The weight-one coordinates `ℓ ∘ s`, with `ℓ` a continuous complex functional, cover `X`
by Hahn–Banach. The existing `CircleCoordinateBundle` construction therefore gives:
- a free action;
- the orbit fibre bundle;
- the principal bundle structure.

If `X` is compact, the orbit base is compact and Hausdorff, because the action of the
compact group is proper. Hence the constructed Euler class of `X` is defined.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.SpinorFramedBundle
open Set Topology Bundle OrbitPrincipalFiber

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The weight-one coordinate `ℓ ∘ s`. -/
def spinorCoordinate (s : C(X, V)) (ℓ : V →L[ℂ] ℂ) : C(X, ℂ) := ⟨fun x => ℓ (s x), ℓ.continuous.comp s.continuous⟩

theorem spinorCoordinate_equivariant (s : C(X, V)) (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) :
    ∀ (ℓ : V →L[ℂ] ℂ) (z : Circle) x, spinorCoordinate s ℓ (z • x) = (z : ℂ) * spinorCoordinate s ℓ x := by
  intro ℓ z x
  change ℓ (s (z • x)) = (z : ℂ) * ℓ (s x)
  rw [hs, map_smul, smul_eq_mul]

omit [MulAction Circle X] in
theorem spinorCoordinate_cover (s : C(X, V)) (hne : ∀ x, s x ≠ 0) :
    ∀ x : X, ∃ ℓ : V →L[ℂ] ℂ, spinorCoordinate s ℓ x ≠ 0 := by
  intro x
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℂ (s x) (norm_ne_zero_iff.2 (hne x))
  refine ⟨ℓ, ?_⟩
  change ℓ (s x) ≠ 0
  rw [hℓ]
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne x))

/-- The action is free. -/
theorem spinorFree (s : C(X, V)) (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x)
    (hne : ∀ x, s x ≠ 0) : IsCancelSMul Circle X :=
  CircleCoordinateBundle.freeAction (spinorCoordinate s) (spinorCoordinate_equivariant s hs)
    (spinorCoordinate_cover s hne)

/-- The orbit fibre bundle. -/
@[instance_reducible] def spinorFiberBundle [ContinuousSMul Circle X] (s : C(X, V))
    (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) (hne : ∀ x, s x ≠ 0) :
    FiberBundle Circle (Fiber (X := X)) :=
  CircleCoordinateBundle.fiberBundle (spinorCoordinate s) (spinorCoordinate_equivariant s hs)
    (spinorCoordinate_cover s hne)

/-- The principal bundle structure. -/
theorem spinorPrincipal [ContinuousSMul Circle X] (s : C(X, V))
    (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) (hne : ∀ x, s x ≠ 0) :
    let := spinorFree s hs hne
    let := spinorFiberBundle s hs hne
    Bundle.IsPrincipalBundle (Fiber (X := X)) :=
  CircleCoordinateBundle.principalBundle (spinorCoordinate s) (spinorCoordinate_equivariant s hs)
    (spinorCoordinate_cover s hne)

/-- A compact circle space has a compact Hausdorff orbit base. -/
theorem compact_t2_base [ContinuousSMul Circle X] [CompactSpace X] [T2Space X] :
    CompactSpace (QuotientBase (X := X)) ∧ T2Space (QuotientBase (X := X)) := by
  have hproper : ProperSMul Circle X :=
    ⟨isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd) continuous_snd
      isProperMap_snd_of_compactSpace⟩
  exact ⟨inferInstance, inferInstance⟩

end IndexTheory.Index.SpinorFramedBundle
#lint- only unusedArguments simpNF checkType synTaut
