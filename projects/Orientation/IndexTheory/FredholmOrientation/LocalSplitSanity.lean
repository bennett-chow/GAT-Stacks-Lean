import IndexTheory.FredholmOrientation.SWLocalNeighborhood
import IndexTheory.FredholmOrientation.S06Sanity
import Mathlib.Tactic.Linter

/-! A nonempty R5 example with no global splitting of dG on the irreducible
Dirac zero locus. Here G(a,z₁,z₂)=a z₂, f₁=f₂=-a. The complex Dirac family
is Fredholm everywhere, including a=0, where dG vanishes at (0,1,0).
The full new producer nevertheless constructs the actual field near the
regular compact circle a=1, z₁∈S¹, z₂=0. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.LocalSplitSanity

open Set Topology IndexTheory.Index FiniteCurvatureData S06FieldInterface
open scoped ContDiff

def family (a : ℝ) : (ℂ × ℂ) →L[ℂ] ℂ := a • dirac

def scaledEquation (x : Ambient) : ℂ := x.1 • equation x

theorem smooth : ContDiff ℝ ∞ scaledEquation := by
  unfold scaledEquation
  fun_prop

theorem family_fredholm (a : ℝ) : (family a).IsFredholm := by
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := (0 : ℂ →L[ℂ] ℂ × ℂ))
  simp [LinearMap.IsQuasiInverse, LinearMap.IsLeftQuasiInverse, LinearMap.IsRightQuasiInverse,
    LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange]

theorem derivative (x : Ambient) :
    HasFDerivAt scaledEquation
      (x.1 • equation + (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).smulRight (equation x)) x := by
  exact (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).hasFDerivAt.smul equation.hasFDerivAt

/-- No splitting or restricted-curvature-index premise is supplied. -/
theorem neighborhoods (η : ℝ) : KernelOrientationNear scaledEquation curvature 0 η := by
  refine SWLocalNeighborhood.kernelOrientationNear scaledEquation curvature curvature family
    (ContinuousLinearMap.id ℝ ℝ) 0 0 0 ?_ ?_ smooth ?_ family_fredholm
    curvature_derivative curvature.contDiff ?_
    (ContinuousLinearMap.id ℝ ℝ) (by simp) (by simp) η
  · funext x
    simp [scaledEquation, family, equation, dirac]
  · funext x
    simp [curvature]
  · intro z v
    simp
  · intro x
    simpa using (isCompactOperator_zero : IsCompactOperator (0 : Ambient →L[ℝ] ℝ))

/-- At this irreducible Dirac zero, dG is zero and has no right inverse. -/
theorem no_global_splitting :
    let x : Ambient := (0, (1, 0))
    x.2 ≠ 0 ∧ scaledEquation x = 0 ∧
      ¬ ∃ R : ℂ →L[ℝ] Ambient,
        (fderiv ℝ scaledEquation x).comp R = ContinuousLinearMap.id ℝ ℂ := by
  intro x
  refine ⟨by simp [x], by simp [scaledEquation, x], ?_⟩
  rintro ⟨R, hR⟩
  have h := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hR
  rw [(derivative x).fderiv] at h
  norm_num [x, equation, dirac] at h

/-- The original regular compact circle obtains a nonempty ambient-open
neighborhood with the genuine continuous orientation field. -/
theorem regular_orbit_neighborhood :
    ∃ O : Set Ambient, IsOpen O ∧ range (S06Sanity.orbit (-1)) ⊆ O ∧
      (O ∩ equationFiber scaledEquation curvature (-1)).Nonempty ∧
      ContinuousKernelOrientation
        (fun x : ↥(O ∩ equationFiber scaledEquation curvature (-1)) =>
          (fderiv ℝ scaledEquation x.val).prod (fderiv ℝ curvature x.val)) := by
  have hc : IsCompact (range (S06Sanity.orbit (-1))) := isCompact_range (by
    unfold S06Sanity.orbit
    fun_prop)
  have hf : range (S06Sanity.orbit (-1)) ⊆ equationFiber scaledEquation curvature (-1) := by
    rintro x ⟨z, rfl⟩
    constructor
    · simp [scaledEquation, S06Sanity.orbit, equation, dirac]
    · norm_num [curvature, S06Sanity.orbit]
  have hn : ∀ x ∈ range (S06Sanity.orbit (-1)), (0 : ℂ × ℂ) + x.2 ≠ 0 := by
    rintro x ⟨z, rfl⟩ hz
    apply Circle.coe_ne_zero z
    simpa [S06Sanity.orbit] using congrArg Prod.fst hz
  have hi : ∀ (z : Circle) x, x ∈ range (S06Sanity.orbit (-1)) →
      UniversalCircle4.shiftCircle 0 z x ∈ range (S06Sanity.orbit (-1)) := by
    rintro z x ⟨t, rfl⟩
    exact ⟨z * t, S06Sanity.orbit_shift (-1) z t⟩
  have hr : ∀ x ∈ range (S06Sanity.orbit (-1)),
      Function.Surjective ((fderiv ℝ scaledEquation x).prod (fderiv ℝ curvature x)) := by
    rintro x ⟨z, rfl⟩ y
    refine ⟨(-y.2, (0, y.1)), ?_⟩
    rw [(derivative _).fderiv, curvature.fderiv]
    apply Prod.ext
    · simp [S06Sanity.orbit, equation, dirac]
    · exact neg_neg y.2
  obtain ⟨O, hO, hKO, _, _, hfield⟩ :=
    neighborhoods (-1) (range (S06Sanity.orbit (-1))) hc hf hn hi hr
  exact ⟨O, hO, hKO,
    ⟨S06Sanity.orbit (-1) 1, hKO (mem_range_self 1), hf (mem_range_self 1)⟩, hfield⟩

end IndexTheory.FredholmOrientation.LocalSplitSanity

#lint- only unusedArguments simpNF checkType synTaut
