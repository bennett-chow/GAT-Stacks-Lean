import IndexTheory.FredholmOrientation.S06Neighborhood
import IndexTheory.FredholmOrientation.FiniteCurvatureData
import Mathlib.Tactic.Linter

/-! Nonempty end-to-end test of the exact R5 handoff. This applies the
neighborhood factory to an explicit compact physical circle orbit. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.S06Sanity

open Set Topology IndexTheory.Index FiniteCurvatureData S06FieldInterface

theorem equation_circle (z : Circle) (x : Ambient) :
    equation (UniversalCircle4.shiftCircle 0 z x) = (z : ℂ) • equation x := by
  simp [equation, dirac, UniversalCircle4.shiftCircle]

theorem curvature_circle (z : Circle) (x : Ambient) :
    curvature (UniversalCircle4.shiftCircle 0 z x) = curvature x := rfl

/-- The full factory applies with the genuine complex Dirac index one. -/
theorem neighborhoods (η : ℝ) : KernelOrientationNear equation curvature 0 η := by
  refine S06Neighborhood.kernelOrientationNear equation (fun _ => dirac) 0
    curvature curvature (ContinuousLinearMap.id ℝ ℝ) equation.contDiff
    ?_ (fun _ => dirac_fredholm) curvature_derivative 1 (fun _ => dirac_index)
    (ContinuousLinearMap.id ℝ ℝ) (by simp) (by simp) curvature.contDiff curvature.contDiff
    ?_ ?_ equation_circle curvature_circle η
  · intro x _ _
    refine ⟨equation.contDiff, dirac_slice x, equationInverse, ?_⟩
    rw [equation.fderiv]
    exact equation_split
  · intro x _ _
    exact ⟨restricted_fredholm x, by simpa using restricted_index x⟩
  · intro x
    simpa using (isCompactOperator_zero : IsCompactOperator (0 : Ambient →L[ℝ] ℝ))

def orbit (η : ℝ) (z : Circle) : Ambient := (-η, ((z : ℂ), 0))

theorem orbit_shift (η : ℝ) (z t : Circle) :
    orbit η (z * t) = UniversalCircle4.shiftCircle 0 z (orbit η t) := by
  simp [orbit, UniversalCircle4.shiftCircle, Circle.coe_mul, smul_eq_mul]

/-- An actual nonempty open-neighborhood output at every curvature value.
In particular, the main theorem is exercised on a nonempty compact K. -/
theorem exists_open_nonempty (η : ℝ) :
    ∃ O : Set Ambient, IsOpen O ∧ range (orbit η) ⊆ O ∧
      (O ∩ equationFiber equation curvature η).Nonempty ∧
      (∀ x ∈ O ∩ equationFiber equation curvature η, (0 : ℂ × ℂ) + x.2 ≠ 0) ∧
      (∀ (z : Circle) x, x ∈ O ∩ equationFiber equation curvature η →
        UniversalCircle4.shiftCircle 0 z x ∈ O) ∧
      ContinuousKernelOrientation
        (fun x : ↥(O ∩ equationFiber equation curvature η) =>
          (fderiv ℝ equation x.val).prod (fderiv ℝ curvature x.val)) := by
  have hcompact : IsCompact (range (orbit η)) := isCompact_range (by
    unfold orbit
    fun_prop)
  have hfiber : range (orbit η) ⊆ equationFiber equation curvature η := by
    rintro x ⟨z, rfl⟩
    exact ⟨rfl, neg_neg η⟩
  have hn : ∀ x ∈ range (orbit η), (0 : ℂ × ℂ) + x.2 ≠ 0 := by
    rintro x ⟨z, rfl⟩
    intro hz
    apply Circle.coe_ne_zero z
    simpa [orbit] using congrArg Prod.fst hz
  have hinv : ∀ (z : Circle) x, x ∈ range (orbit η) →
      UniversalCircle4.shiftCircle 0 z x ∈ range (orbit η) := by
    rintro z x ⟨t, rfl⟩
    exact ⟨z * t, orbit_shift η z t⟩
  have hreg : ∀ x ∈ range (orbit η),
      Function.Surjective ((fderiv ℝ equation x).prod (fderiv ℝ curvature x)) := by
    intro x _ y
    refine ⟨(-y.2, (0, y.1)), ?_⟩
    rw [equation.fderiv, curvature.fderiv]
    change (y.1, -(-y.2)) = y
    simp
  obtain ⟨O, hO, hKO, hnonzero, hinvariant, hfield⟩ :=
    neighborhoods η (range (orbit η)) hcompact hfiber hn hinv hreg
  exact ⟨O, hO, hKO, ⟨orbit η 1, hKO (mem_range_self 1), hfiber (mem_range_self 1)⟩,
    hnonzero, hinvariant, hfield⟩

end IndexTheory.FredholmOrientation.S06Sanity

#lint- only unusedArguments simpNF checkType synTaut
