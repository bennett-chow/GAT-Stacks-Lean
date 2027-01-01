import IndexTheory.Index.MetricTwoFormRange4
import Mathlib.Tactic.Module
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.MetricSelfDualProjection4
open MetricComplexTwoForm4 MetricTwoFormRange4 Spin4
open scoped ContDiff

theorem starOperator_involutive (z : C6) : starOperator (starOperator z) = z := by
  ext p
  fin_cases p <;> simp [starOperator_apply]

theorem conjugation_involutive (z : C6) : conjugation (conjugation z) = z := by
  ext p
  simp

theorem conjugation_star (z : C6) :
    conjugation (starOperator z) = starOperator (conjugation z) := by
  ext p
  fin_cases p <;> simp [starOperator_apply]

private theorem star_real_smul (r : ℝ) (z : C6) :
    starOperator (r • z) = r • starOperator z :=
  (starOperator.restrictScalars ℝ).map_smul r z

private theorem action_real_smul (g : CliffordSpinC4) (r : ℝ) (z : C6) :
    action g (r • z) = r • action g z :=
  ((action g).restrictScalars ℝ).map_smul r z

/-- Imaginary part in the SAME exterior Hermitian coefficient model. -/
def imaginaryPart : C6 →L[ℝ] C6 :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ C6 - conjugation)

theorem imaginaryPart_apply (z : C6) :
    imaginaryPart z = (1/2 : ℝ) • (z - conjugation z) := rfl

/-- Positive-star projection for the existing spin-frame orientation. -/
def selfDualPart : C6 →L[ℝ] C6 :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ C6 + starOperator.restrictScalars ℝ)

theorem selfDualPart_apply (z : C6) :
    selfDualPart z = (1/2 : ℝ) • (z + starOperator z) := rfl

theorem conjugation_imaginaryPart (z : C6) :
    conjugation (imaginaryPart z) = -imaginaryPart z := by
  simp only [imaginaryPart_apply,map_smul,map_sub,conjugation_involutive]
  module

theorem star_selfDualPart (z : C6) : starOperator (selfDualPart z) = selfDualPart z := by
  simp only [selfDualPart_apply,star_real_smul,map_add,starOperator_involutive]
  module

theorem conjugation_selfDualPart (z : C6) :
    conjugation (selfDualPart z) = selfDualPart (conjugation z) := by
  simp only [selfDualPart_apply,map_smul,map_add,conjugation_star]

/-- The actual real projection onto imaginary self-dual coefficients. -/
def projection : C6 →L[ℝ] C6 := selfDualPart.comp imaginaryPart

theorem projection_apply (z : C6) : projection z = selfDualPart (imaginaryPart z) := rfl

theorem projection_mem (z : C6) : projection z ∈ imaginarySelfDual := by
  apply (mem_imaginarySelfDual _).mpr
  refine ⟨?_,star_selfDualPart _⟩
  have h : conjugation (projection z) = -projection z := by
    rw [projection_apply,conjugation_selfDualPart,conjugation_imaginaryPart,map_neg]
  exact fun p => congrArg (fun v : C6 => v p) h

theorem imaginaryPart_eq_of_imaginary (z : C6) (hz : conjugation z = -z) :
    imaginaryPart z = z := by
  rw [imaginaryPart_apply,hz]
  module

theorem projection_eq_of_mem (z : C6) (hz : z ∈ imaginarySelfDual) : projection z = z := by
  obtain ⟨hi,hs⟩ := (mem_imaginarySelfDual z).mp hz
  have hc : conjugation z = -z := by ext p; exact hi p
  rw [projection_apply,imaginaryPart_eq_of_imaginary z hc,selfDualPart_apply,hs]
  module

theorem projection_idempotent (z : C6) : projection (projection z) = projection z :=
  projection_eq_of_mem _ (projection_mem z)

/-- On an already imaginary form, this is literally half of alpha + star alpha. -/
theorem projection_of_imaginary (z : C6) (hz : conjugation z = -z) :
    projection z = (1/2 : ℝ) • (z + starOperator z) := by
  rw [projection_apply,imaginaryPart_eq_of_imaginary z hz,selfDualPart_apply]

/-- Equivariance uses the existing genuine spin-c action and orientation. -/
theorem projection_action (g : CliffordSpinC4) (z : C6) :
    projection (action g z) = action g (projection z) := by
  simp only [projection_apply,selfDualPart_apply,imaginaryPart_apply,
    conjugation_action,starOperator_action,star_real_smul,action_real_smul,map_add,map_sub]

/-- A bounded map into precisely the previously defined closed target. -/
def toImaginarySelfDual : C6 →L[ℝ] imaginarySelfDual :=
  projection.codRestrict imaginarySelfDual projection_mem

theorem toImaginarySelfDual_coe (z : C6) :
    (toImaginarySelfDual z : C6) = projection z := rfl

theorem toImaginarySelfDual_retract (z : imaginarySelfDual) :
    toImaginarySelfDual z = z :=
  Subtype.ext (projection_eq_of_mem z z.property)

end IndexTheory.Index.MetricSelfDualProjection4
#lint- only unusedArguments simpNF synTaut
