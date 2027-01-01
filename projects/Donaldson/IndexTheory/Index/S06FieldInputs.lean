import IndexTheory.Index.S06GlueAssembly
import Mathlib.Tactic.Linter

/-!
# S06: the generic kernel-field input

`GenericKernelFieldInput` states Air's interface `S06FieldInterface.KernelOrientationNear` at
every value, for all SW-shaped data. These are the data of the glue theorem
`S06GlueAssembly.orientableAtlasNear_of_kernelField`:
* real Banach spaces `P`, `Z`, complex Hilbert space `E`, complex Banach space `F`;
* `G x = D x.1 (u + x.2)` with `D : P → E →L[ℂ] F`, `G` smooth;
* `f1 x = B (u + x.2) (u + x.2) - (c + L x.1)` with `B` symmetric and circle-invariant.

Every hypothesis available for the literal SW maps at no cost is included, so that the input is
as weak as possible: completeness of `P`, `E`, `F`, symmetry of `B`, and a two-sided inverse
`T3` of `L` (the Coulomb inverse of the literal statement).

**Warning: as stated, `GenericKernelFieldInput` is false.** Nothing here makes the kernels of
`d(G, f1)` finite-dimensional. Take `P = Z = ℝ`, `L = T3 = id`, `c = 0`, `u = 0`, `F = 0`,
`D = 0`, `E = ℓ²(ℂ)` and `B v w = Re ⟪v, w⟫`. Then `f1 (p, v) = ‖v‖² - p` and `d(G, f1)` is
onto at every point. The circle orbit `K` of a point `(p₀, v₀)` with `v₀ ≠ 0` satisfies every
premise of `KernelOrientationNear`, but the kernel of `d(G, f1)` at `(p₀, v₀)` is
infinite-dimensional, so it has no frame `(Fin n → ℝ) ≃L[ℝ] ker`. A true generic form needs
Fredholm hypotheses (as in Codex's producer
`ActualConstructedJoinedRegularConsumer.actual_constructed_regular_orientation`: `D x` Fredholm
of constant index, and so on). Those hypotheses would become new literal obligations. The literal input
`LiteralS06FieldGlue.literalS06FieldZero` has no such problem.
-/
noncomputable section
set_option autoImplicit false

namespace IndexTheory.Index.S06FieldInputs
open IndexTheory.Index.S06FieldInterface
open scoped ContDiff

/-- **Generic kernel-field input (false as stated; see the module docstring).** For all
SW-shaped data satisfying the hypotheses of `S06GlueAssembly.orientableAtlasNear_of_kernelField`,
together with completeness, symmetry of `B` and a two-sided inverse of `L`, Air's interface
`KernelOrientationNear` holds at every value. -/
def GenericKernelFieldInput : Prop :=
  ∀ (P E F Z : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E),
    G = (fun x => D x.1 (u + x.2)) →
    f1 = (fun x => B (u + x.2) (u + x.2) - (c + L x.1)) →
    ContDiff ℝ ∞ G →
    (∀ v w, B v w = B w v) →
    (∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v) →
    ∀ T3 : Z →L[ℝ] P, L.comp T3 = ContinuousLinearMap.id ℝ Z →
      T3.comp L = ContinuousLinearMap.id ℝ P →
      ∀ η : Z, KernelOrientationNear G f1 u η

end IndexTheory.Index.S06FieldInputs

#lint- only unusedArguments simpNF checkType synTaut
