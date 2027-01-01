import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Original integer-weight circle character used by the determinant associated line -/

noncomputable section
namespace IndexTheory.Donaldson.ComplexHopfAtlas

/-- The weight-`n` character as continuous complex-linear scalar operators.
For the upstream associated fibers of equivariant functions, weight `-1`
corresponds to the tautological convention and weight `1` to its dual. -/
def circleCharacter (n : ℤ) : ContRepresentation ℂ Circle ℂ where
  toMonoidHom :=
    { toFun := fun z => ((z : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by
        apply ContinuousLinearMap.ext
        intro w
        simp
      map_mul' := by
        intro z w
        apply ContinuousLinearMap.ext
        intro a
        simp [mul_zpow, mul_assoc] }

@[simp] theorem circleCharacter_apply (n : ℤ) (z : Circle) (a : ℂ) :
    circleCharacter n z a = ((z : ℂ) ^ n) * a := rfl

theorem continuous_circleCharacter (n : ℤ) : Continuous (circleCharacter n) := by
  exact ((show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).zpow₀ n
    (fun z => Or.inl z.coe_ne_zero)).smul continuous_const

theorem continuous_character_action (n : ℤ) :
    Continuous (fun za : Circle × ℂ =>
      ((circleCharacter n).toRepresentation : Representation ℂ Circle ℂ) za.1 za.2) :=
  ((continuous_circleCharacter n).comp continuous_fst).clm_apply continuous_snd

end IndexTheory.Donaldson.ComplexHopfAtlas
