import IndexTheory.FredholmOrientation.ConstantActualField
import IndexTheory.FredholmOrientation.PhysicalSelfPhase
import IndexTheory.FredholmOrientation.OrbitCancelledField
import IndexTheory.FredholmOrientation.QuotientActualField
import Mathlib.Tactic.Linter

/-! A nonempty rotating example of the entire orbit cancellation and quotient
section construction. The base is the circle itself, the equation kernel is
one complex line, and the horizontal real line rotates with the base point. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace IndexTheory.FredholmOrientation.CircleCancellationSanity

open IndexTheory.Index

abbrev ZeroSpace := Fin 0 → ℝ
abbrev Ambient := ZeroSpace × ℂ

def equation : Ambient →L[ℝ] ZeroSpace := 0

def point (z : Circle) : Ambient := (0, (z : ℂ))

def phase (z : Circle) : Ambient →L[ℝ] ℝ := PhysicalSelfPhase.functional 0 (point z)

def orbit (z : Circle) : Ambient := PhysicalSelfPhase.vector 0 (point z)

def horizontal (z : Circle) : Ambient →L[ℝ] (ZeroSpace × ℝ) := equation.prod (phase z)

theorem equation_fredholm : equation.IsFredholm := by
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := (0 : ZeroSpace →L[ℝ] Ambient))
  simp [LinearMap.IsQuasiInverse, LinearMap.IsLeftQuasiInverse, LinearMap.IsRightQuasiInverse,
    LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange]

theorem equation_surjective : Function.Surjective equation := by
  intro y
  exact ⟨0, Subsingleton.elim _ _⟩

theorem equation_index : equation.toLinearMap.index = 2 := by
  simp [LinearMap.index_eq_of_finiteDimensional, Module.finrank_prod, Complex.finrank_real_complex]

theorem source_field : RegularActualField.Exists (fun _ : Circle => equation) 2 := by
  simpa only [equation_index] using
    (ConstantActualField.of_regular (B := Circle) equation equation_fredholm equation_surjective)

theorem phase_positive (z : Circle) : 0 < phase z (orbit z) :=
  PhysicalSelfPhase.positive 0 (point z) (by simp [point])

/-- The actual horizontal rank is one, after cancelling the positive
nonzero orbit vector in the original two-dimensional real kernel. -/
theorem cancelled_field : ActualField.Exists horizontal 1 := by
  have hp : Continuous point := continuous_const.prodMk continuous_subtype_val
  have hL : Continuous phase := (PhysicalSelfPhase.continuous_functional 0).comp hp
  have hw : Continuous orbit := (PhysicalSelfPhase.continuous_vector 0).comp hp
  change ActualField.Exists (fun b => equation.prod (phase b)) 1
  simpa only [show (2 : ℤ) - 1 = 1 by norm_num] using
    (OrbitCancelledField.of_field (fun _ : Circle => equation) phase orbit
      continuous_const hL hw (fun _ => equation_fredholm) (fun _ => equation_surjective)
      (fun _ => rfl) (fun z => ne_of_gt (phase_positive z)) 2 source_field.2.2)

theorem phase_intertwines (z b : Circle) (v : Ambient) :
    horizontal (z • b) (OriginalProductCircleAction.fixedFirst ZeroSpace ℂ z v) =
      (1 : Circle →* (ZeroSpace × ℝ) ≃ₗᵢ[ℝ] (ZeroSpace × ℝ)) z (horizontal b v) := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · change phase (z * b) (OriginalProductCircleAction.fixedFirst ZeroSpace ℂ z v) = phase b v
    have h := PhysicalSelfPhase.equivariant (P := ZeroSpace) (E := ℂ) 0 z (point b) v
    simpa only [phase, point, zero_add, sub_zero,
      Circle.coe_mul, smul_eq_mul] using h

/-- A genuine continuous invariant orientation with a continuous section on
the original orbit quotient of its orientation cover; the base is nonempty. -/
theorem quotient_field : QuotientActualField.Exists horizontal 1
    (OriginalProductCircleAction.fixedFirst ZeroSpace ℂ) 1 phase_intertwines := by
  apply QuotientActualField.of_equivariant
  apply EquivariantActualField.of_field _ _ _ _ _ phase_intertwines cancelled_field
  intro v
  change Continuous (fun z : Circle => (v.1, (z : ℂ) • v.2))
  fun_prop

end IndexTheory.FredholmOrientation.CircleCancellationSanity

#lint- only unusedArguments simpNF checkType synTaut
