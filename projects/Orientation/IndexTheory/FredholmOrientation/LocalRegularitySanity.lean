import IndexTheory.FredholmOrientation.S06Sanity
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic.Linter

/-! A semantic check distinguishing regularity on K from a globally regular
value. The same zero fiber contains a regular compact circle at a = 1 and
irreducible singular points at a = 0. The R5 factory still applies near K. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.LocalRegularitySanity

open Set Topology IndexTheory.Index FiniteCurvatureData S06FieldInterface
open scoped ContDiff

def nonlinearCurvature (x : Ambient) : ℝ := x.1 ^ 2 * (x.1 - 1)

theorem smooth : ContDiff ℝ ∞ nonlinearCurvature := by
  unfold nonlinearCurvature
  fun_prop

theorem derivative (x : Ambient) :
    HasFDerivAt nonlinearCurvature
      ((3 * x.1 ^ 2 - 2 * x.1) • (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ))) x := by
  have ha : HasFDerivAt (Prod.fst : Ambient → ℝ) (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)) x :=
    (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).hasFDerivAt
  convert (ha.pow 2).mul (ha.sub_const 1) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change (3 * x.1 ^ 2 - 2 * x.1) * v.1 =
      x.1 ^ 2 * v.1 + (x.1 - 1) * ((2 • x.1 ^ (2 - 1)) * v.1)
    simp only [nsmul_eq_mul]
    ring

theorem compact_difference (x : Ambient) :
    IsCompactOperator (fderiv ℝ nonlinearCurvature x - fderiv ℝ curvature x) := by
  have hi : IsCompactOperator (id : Ambient → Ambient) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  simpa only [Function.comp_id] using
    hi.continuous_comp (fderiv ℝ nonlinearCurvature x - fderiv ℝ curvature x).continuous

theorem neighborhoods (η : ℝ) : KernelOrientationNear equation nonlinearCurvature 0 η := by
  refine S06Neighborhood.kernelOrientationNear equation (fun _ => dirac) 0
    nonlinearCurvature curvature (ContinuousLinearMap.id ℝ ℝ) equation.contDiff
    ?_ (fun _ => dirac_fredholm) curvature_derivative 1 (fun _ => dirac_index)
    (ContinuousLinearMap.id ℝ ℝ) (by simp) (by simp) smooth curvature.contDiff
    ?_ compact_difference S06Sanity.equation_circle (fun _ _ => rfl) η
  · intro x _ _
    refine ⟨equation.contDiff, dirac_slice x, equationInverse, ?_⟩
    rw [equation.fderiv]
    exact equation_split
  · intro x _ _
    exact ⟨restricted_fredholm x, by simpa using restricted_index x⟩

/-- An irreducible singular point in the SAME zero fiber. -/
theorem singular_point :
    let x : Ambient := (0, (1, 0))
    x ∈ equationFiber equation nonlinearCurvature 0 ∧ x.2 ≠ 0 ∧
      ¬ Function.Surjective ((fderiv ℝ equation x).prod (fderiv ℝ nonlinearCurvature x)) := by
  intro x
  refine ⟨⟨rfl, by norm_num [nonlinearCurvature, x]⟩, by simp [x], ?_⟩
  intro hs
  obtain ⟨v, hv⟩ := hs (0, 1)
  have h := congrArg Prod.snd hv
  rw [(derivative x).fderiv] at h
  norm_num [x] at h

/-- The regular compact circle has an actual neighborhood field even though
the curvature value is not globally regular on the irreducible fiber. -/
theorem regular_orbit_neighborhood :
    ∃ O : Set Ambient, IsOpen O ∧ range (S06Sanity.orbit (-1)) ⊆ O ∧
      (O ∩ equationFiber equation nonlinearCurvature 0).Nonempty ∧
      ContinuousKernelOrientation
        (fun x : ↥(O ∩ equationFiber equation nonlinearCurvature 0) =>
          (fderiv ℝ equation x.val).prod (fderiv ℝ nonlinearCurvature x.val)) := by
  have hc : IsCompact (range (S06Sanity.orbit (-1))) := isCompact_range (by
    unfold S06Sanity.orbit
    fun_prop)
  have hf : range (S06Sanity.orbit (-1)) ⊆ equationFiber equation nonlinearCurvature 0 := by
    rintro x ⟨z, rfl⟩
    exact ⟨rfl, by norm_num [nonlinearCurvature, S06Sanity.orbit]⟩
  have hn : ∀ x ∈ range (S06Sanity.orbit (-1)), (0 : ℂ × ℂ) + x.2 ≠ 0 := by
    rintro x ⟨z, rfl⟩ hz
    apply Circle.coe_ne_zero z
    simpa [S06Sanity.orbit] using congrArg Prod.fst hz
  have hi : ∀ (z : Circle) x, x ∈ range (S06Sanity.orbit (-1)) →
      UniversalCircle4.shiftCircle 0 z x ∈ range (S06Sanity.orbit (-1)) := by
    rintro z x ⟨t, rfl⟩
    exact ⟨z * t, S06Sanity.orbit_shift (-1) z t⟩
  have hr : ∀ x ∈ range (S06Sanity.orbit (-1)),
      Function.Surjective ((fderiv ℝ equation x).prod (fderiv ℝ nonlinearCurvature x)) := by
    rintro x ⟨z, rfl⟩ y
    refine ⟨(y.2, (0, y.1)), ?_⟩
    rw [equation.fderiv, (derivative _).fderiv]
    apply Prod.ext
    · rfl
    · norm_num [S06Sanity.orbit]
  obtain ⟨O, hO, hKO, _, _, hfield⟩ :=
    neighborhoods 0 (range (S06Sanity.orbit (-1))) hc hf hn hi hr
  exact ⟨O, hO, hKO,
    ⟨S06Sanity.orbit (-1) 1, hKO (mem_range_self 1), hf (mem_range_self 1)⟩, hfield⟩

end IndexTheory.FredholmOrientation.LocalRegularitySanity

#lint- only unusedArguments simpNF checkType synTaut
