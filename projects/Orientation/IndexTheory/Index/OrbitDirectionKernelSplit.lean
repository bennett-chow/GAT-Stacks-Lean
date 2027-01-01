import IndexTheory.Index.OrbitPhaseKernelEquiv
import Mathlib.Tactic.Linter

/-! Split the actual equation kernel into the actual oriented orbit line
and the literal phase kernel. The vertical coordinate multiplies the given
orbit vector itself, so no sign is hidden in normalizing the phase functional. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.Index.OrbitDirectionKernelSplit

open OrbitPhaseKernelEquiv

variable {X F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (A : X →L[ℝ] F) (L : X →L[ℝ] ℝ) (w : X)
  (hw : A w = 0) (hLw : L w ≠ 0)

def forward : (ℝ × (A.prod L).ker) →L[ℝ] A.ker :=
  ((((ContinuousLinearMap.fst ℝ ℝ (A.prod L).ker).smulRight w) +
    (A.prod L).ker.subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ (A.prod L).ker))).codRestrict
    A.ker (by
      intro v
      change A (v.1 • w + v.2.val) = 0
      rw [map_add, map_smul, hw, smul_zero, zero_add]
      exact congrArg Prod.fst v.2.property)

def backward : A.ker →L[ℝ] ℝ × (A.prod L).ker :=
  (((L w)⁻¹ • L).comp A.ker.subtypeL).prod
    (((phaseProjection L w).comp A.ker.subtypeL).codRestrict (A.prod L).ker (by
      intro x
      exact Prod.ext ((phaseProjection_equation A L w x.val hw).trans x.property)
        (phaseProjection_phase L w x.val hLw)))

theorem forward_apply (v : ℝ × (A.prod L).ker) :
    (forward A L w hw v).val = v.1 • w + v.2.val := rfl

theorem backward_fst (x : A.ker) :
    (backward A L w hw hLw x).1 = L x.val / L w := by
  change (L w)⁻¹ * L x.val = _
  rw [div_eq_mul_inv, mul_comm]

theorem backward_snd (x : A.ker) :
    ((backward A L w hw hLw x).2 : X) = x.val - (L x.val / L w) • w :=
  phaseProjection_apply L w x.val

def split : (ℝ × (A.prod L).ker) ≃L[ℝ] A.ker :=
  ContinuousLinearEquiv.equivOfInverse (forward A L w hw) (backward A L w hw hLw)
    (by
      intro v
      apply Prod.ext
      · rw [backward_fst, forward_apply, map_add, map_smul,
          show L v.2.val = 0 from congrArg Prod.snd v.2.property,
          add_zero, smul_eq_mul, mul_div_cancel_right₀ _ hLw]
      · apply Subtype.ext
        rw [backward_snd, forward_apply, map_add, map_smul,
          show L v.2.val = 0 from congrArg Prod.snd v.2.property,
          add_zero, smul_eq_mul, mul_div_cancel_right₀ _ hLw]
        abel)
    (by
      intro x
      apply Subtype.ext
      rw [forward_apply, backward_fst, backward_snd]
      abel)

theorem split_apply (r : ℝ) (v : (A.prod L).ker) :
    (split A L w hw hLw (r, v)).val = r • w + v.val := rfl

/-- The positive generator of the vertical real factor is exactly the
original orbit tangent, without a phase-dependent scale or sign. -/
theorem split_vertical :
    (split A L w hw hLw (1, 0)).val = w := by
  rw [split_apply]
  simp

end IndexTheory.Index.OrbitDirectionKernelSplit

#lint- only unusedArguments simpNF checkType synTaut
