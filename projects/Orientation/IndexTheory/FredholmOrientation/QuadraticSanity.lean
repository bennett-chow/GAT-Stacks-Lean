import IndexTheory.FredholmOrientation.CompactQuadraticNeighborhood
import IndexTheory.FredholmOrientation.S06Sanity
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linter

/-! A nonzero quadratic example of the preferred corrected R5 factory.
On R × (C × C), take G(a,z₁,z₂)=z₂ and f₁(a,z₁,z₂)=|z₁|²-a.
The compact quadratic correction is genuinely present. Every value has a
nonempty compact irreducible circle with a continuous actual kernel field
on an ambient open neighborhood. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.QuadraticSanity

open Set Topology IndexTheory.Index FiniteCurvatureData S06FieldInterface
open scoped ContDiff

def polarization : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ ℂ ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ)

def quadraticCurvature (x : Ambient) : ℝ := polarization x.2 x.2 - x.1

theorem polarization_apply (v w : ℂ × ℂ) :
    polarization v w = inner ℝ v.1 w.1 := rfl

private theorem symmetric (v w : ℂ × ℂ) : polarization v w = polarization w v := by
  simpa only [polarization_apply] using (real_inner_comm w.1 v.1)

private theorem circle (z : Circle) (v : ℂ × ℂ) :
    polarization ((z : ℂ) • v) ((z : ℂ) • v) = polarization v v := by
  simp only [polarization_apply, Prod.smul_fst, real_inner_self_eq_norm_sq, norm_smul]
  simp

theorem neighborhoods (η : ℝ) : KernelOrientationNear equation quadraticCurvature 0 η := by
  refine CompactQuadraticNeighborhood.kernelOrientationNear equation quadraticCurvature
    (fun _ => dirac) (ContinuousLinearMap.id ℝ ℝ) polarization 0 0
    ?_ ?_ equation.contDiff symmetric circle (fun _ => dirac_fredholm)
    (fun v => isCompactOperator_of_locallyCompactSpace_rng (polarization v))
    (ContinuousLinearMap.id ℝ ℝ) (by simp) (by simp) η
  · funext x
    simp [equation]
  · funext x
    simp [quadraticCurvature]

private theorem derivative (x : Ambient) :
    HasFDerivAt quadraticCurvature
      (((2 : ℝ) • polarization x.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)) -
        ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)) x := by
  exact ((QuadraticBilinearCalculus.hasFDerivAt_diagonal polarization symmetric x.2).comp x
    (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)).hasFDerivAt).sub
      (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ)).hasFDerivAt

/-- The quadratic term is nonzero on the circle used below. -/
theorem quadratic_nonzero : polarization (1, 0) (1, 0) = 1 := by
  simp [polarization_apply]

/-- The compact physical circle a=1-η, z₁∈S¹, z₂=0 obtains the exact R5 field. -/
theorem regular_orbit_neighborhood (η : ℝ) :
    ∃ O : Set Ambient, IsOpen O ∧ range (S06Sanity.orbit (η - 1)) ⊆ O ∧
      (O ∩ equationFiber equation quadraticCurvature η).Nonempty ∧
      ContinuousKernelOrientation
        (fun x : ↥(O ∩ equationFiber equation quadraticCurvature η) =>
          (fderiv ℝ equation x.val).prod (fderiv ℝ quadraticCurvature x.val)) := by
  have hc : IsCompact (range (S06Sanity.orbit (η - 1))) := isCompact_range (by
    unfold S06Sanity.orbit
    fun_prop)
  have hf : range (S06Sanity.orbit (η - 1)) ⊆
      equationFiber equation quadraticCurvature η := by
    rintro x ⟨z, rfl⟩
    constructor
    · rfl
    · simp [quadraticCurvature, polarization_apply, S06Sanity.orbit]
  have hn : ∀ x ∈ range (S06Sanity.orbit (η - 1)), (0 : ℂ × ℂ) + x.2 ≠ 0 := by
    rintro x ⟨z, rfl⟩ hz
    apply Circle.coe_ne_zero z
    simpa [S06Sanity.orbit] using congrArg Prod.fst hz
  have hi : ∀ (z : Circle) x, x ∈ range (S06Sanity.orbit (η - 1)) →
      UniversalCircle4.shiftCircle 0 z x ∈ range (S06Sanity.orbit (η - 1)) := by
    rintro z x ⟨t, rfl⟩
    exact ⟨z * t, S06Sanity.orbit_shift (η - 1) z t⟩
  have hr : ∀ x ∈ range (S06Sanity.orbit (η - 1)),
      Function.Surjective ((fderiv ℝ equation x).prod (fderiv ℝ quadraticCurvature x)) := by
    rintro x ⟨z, rfl⟩ y
    refine ⟨(-y.2, (0, y.1)), ?_⟩
    rw [equation.fderiv, (derivative _).fderiv]
    apply Prod.ext
    · rfl
    · simp [polarization, S06Sanity.orbit]
  obtain ⟨O, hO, hKO, _, _, hfield⟩ :=
    neighborhoods η (range (S06Sanity.orbit (η - 1))) hc hf hn hi hr
  exact ⟨O, hO, hKO, ⟨S06Sanity.orbit (η - 1) 1,
    hKO (mem_range_self 1), hf (mem_range_self 1)⟩, hfield⟩

end IndexTheory.FredholmOrientation.QuadraticSanity

#lint- only unusedArguments simpNF checkType synTaut
