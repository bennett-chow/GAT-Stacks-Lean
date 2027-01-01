import IndexTheory.Index.S06FieldInterface
import IndexTheory.FredholmOrientation.CompactQuadraticNeighborhood
import Mathlib.Tactic.Linter

/-! Exact interface bridge to Pro's R5 revision f26e797ce. The imported Pro
interface retains every declaration body; its one supplement import is
retargeted to the identical canonical owner declaration. See INPUTS.json.
The mathematical producer is Air-owned. No Pro glue or atlas proof is edited. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.ProInterfaceBridge

open scoped ContDiff

section Interface

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The complete field packages agree definitionally, retaining the same
bundle, whole-space homeomorphism, fiber maps and orientation section. -/
theorem field_iff {B : Type} [TopologicalSpace B]
    (A : B → P × E →L[ℝ] F × Z) :
    S06FieldInterface.ContinuousKernelOrientation A ↔
      Index.S06FieldInterface.ContinuousKernelOrientation A := Iff.rfl

/-- The ambient-open neighborhood predicates also agree definitionally. -/
theorem near_iff [NormedSpace ℂ E]
    (G : P × E → F) (f : P × E → Z) (u : E) (η : Z) :
    S06FieldInterface.KernelOrientationNear G f u η ↔
      Index.S06FieldInterface.KernelOrientationNear G f u η := Iff.rfl

end Interface

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The corrected generic theorem, concluding Pro's exact compiled R5
predicate. Fredholmness and compact partial quadratic operators are genuine
analytic hypotheses. No orientation or common stabilizer is assumed. -/
theorem kernelOrientationNear
    (G : P × E → F) (f₁ : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hf₁ : f₁ = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w = B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v)
    (hD : ∀ a, (D a).IsFredholm)
    (hcompactB : ∀ v, IsCompactOperator (B v)) :
    ∀ T3 : Z →L[ℝ] P,
      L.comp T3 = ContinuousLinearMap.id ℝ Z →
      T3.comp L = ContinuousLinearMap.id ℝ P →
      ∀ η : Z, Index.S06FieldInterface.KernelOrientationNear G f₁ u η := by
  intro T3 hr hl η
  exact (near_iff G f₁ u η).mp
    (CompactQuadraticNeighborhood.kernelOrientationNear G f₁ D L B c u
      hG hf₁ hg hB hinv hD hcompactB T3 hr hl η)

end IndexTheory.FredholmOrientation.ProInterfaceBridge

#lint- only unusedArguments simpNF checkType synTaut
