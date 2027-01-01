import IndexTheory.Index.RegularPhaseSlice
import IndexTheory.Index.OriginalProductCircleAction
import Mathlib.Tactic.Linter

/-! The physical spinor supplies a globally transverse moving phase on the
nonzero locus. This avoids choosing one fixed functional around an entire
circle orbit. It uses the original inner product and original orbit vector. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.PhysicalSelfPhase

open IndexTheory.Index RegularPhaseSlice CirclePhaseSlice

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The self-phase is the imaginary pairing with the SAME physical spinor. -/
def functional (u : E) (x : P × E) : (P × E) →L[ℝ] ℝ :=
  phaseFunctional (innerSL ℂ (u + x.2))

/-- The positive generator of the original circle orbit. -/
def vector (u : E) (x : P × E) : P × E := orbitVector (x.1, u + x.2)

theorem continuous_functional (u : E) : Continuous (functional (P := P) u) := by
  have hi : Continuous (fun x : P × E => innerSL ℂ (u + x.2)) :=
    (innerSL ℂ).continuous.comp (continuous_const.add continuous_snd)
  have hr := (ContinuousLinearMap.continuous_restrictScalars ℝ).comp hi
  exact (continuous_const.clm_comp hr).clm_comp continuous_const

omit [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem continuous_vector (u : E) : Continuous (vector (P := P) u) := by
  unfold vector orbitVector
  fun_prop

/-- Its value on the positive orbit vector is positive at every original
physically nonzero configuration; no sign normalization is introduced. -/
theorem positive (u : E) (x : P × E) (hx : u + x.2 ≠ 0) :
    0 < functional u x (vector u x) := by
  rw [functional, vector, phaseFunctional_orbitVector]
  exact (re_inner_self_pos (𝕜 := ℂ)).mpr hx

/-- The moving self-phase is invariant under the literal shifted physical
base action and the original weight-one tangent rotation. -/
theorem equivariant (u : E) (z : Circle) (x v : P × E) :
    functional u (x.1, (z : ℂ) • (u + x.2) - u)
      (OriginalProductCircleAction.fixedFirst P E z v) = functional u x v := by
  change (inner ℂ (u + ((z : ℂ) • (u + x.2) - u)) ((z : ℂ) • v.2)).im =
    (inner ℂ (u + x.2) v.2).im
  have hp : u + ((z : ℂ) • (u + x.2) - u) = (z : ℂ) • (u + x.2) := by abel
  rw [hp, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp [← Complex.normSq_eq_conj_mul_self]

end IndexTheory.FredholmOrientation.PhysicalSelfPhase

#lint- only unusedArguments simpNF checkType synTaut
