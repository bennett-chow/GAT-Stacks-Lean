import IndexTheory.Index.LevelSetFredholmCriticalValues
import IndexTheory.Index.FiniteComplexStabilizer
import Mathlib.Tactic.Linter

/-! A nonempty finite-dimensional model of the actual curvature/Dirac
contracts: G(a,z₁,z₂)=z₂ and f₁=f₂=-a. The joint kernel has real dimension
two, and the Dirac operator has complex index one. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.FiniteCurvatureData

open Module IndexTheory.Index LevelSetFredholmCriticalValues
open scoped ContDiff

abbrev Ambient := ℝ × (ℂ × ℂ)

def dirac : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ

def equation : Ambient →L[ℝ] ℂ :=
  (dirac.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))

def curvature : Ambient →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ))

def equationInverse : ℂ →L[ℝ] Ambient :=
  (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)

private theorem finite_fredholm {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (T : X →L[𝕜] Y) : T.IsFredholm := by
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := (0 : Y →L[𝕜] X))
  simp [LinearMap.IsQuasiInverse, LinearMap.IsLeftQuasiInverse, LinearMap.IsRightQuasiInverse,
    LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange]

theorem equation_split : equation.comp equationInverse = ContinuousLinearMap.id ℝ ℂ := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

theorem dirac_slice (x : Ambient) :
    (fderiv ℝ equation x).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)) =
      dirac.restrictScalars ℝ := by
  rw [equation.fderiv]
  apply ContinuousLinearMap.ext
  intro z
  rfl

theorem curvature_derivative (x : Ambient) :
    HasFDerivAt curvature
      (-(ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ))) x := by
  simpa only [ContinuousLinearMap.id_comp, curvature] using curvature.hasFDerivAt

theorem dirac_fredholm : dirac.IsFredholm := finite_fredholm dirac

theorem dirac_index : dirac.toLinearMap.index = 1 := by
  simp [LinearMap.index_eq_of_finiteDimensional, finrank_prod]

theorem equation_surjective : Function.Surjective equation := fun z =>
  ⟨equationInverse z, congrArg (fun T : ℂ →L[ℝ] ℂ => T z) equation_split⟩

theorem equation_kernel_rank (x : Ambient) : finrank ℝ (fderiv ℝ equation x).ker = 3 := by
  rw [equation.fderiv]
  have hi : equation.toLinearMap.index = 3 := by
    simp [LinearMap.index_eq_of_finiteDimensional, finrank_prod, Complex.finrank_real_complex]
  have hk := (LinearMap.index_of_surjective equation_surjective).symm.trans hi
  exact_mod_cast hk

theorem restricted_fredholm (x : Ambient) : (restrictedDerivative equation curvature x).IsFredholm :=
  finite_fredholm _

theorem restricted_index (x : Ambient) : (restrictedDerivative equation curvature x).toLinearMap.index = 2 := by
  rw [LinearMap.index_eq_of_finiteDimensional, equation_kernel_rank]
  simp

theorem restricted_surjective (x : Ambient) : Function.Surjective (restrictedDerivative equation curvature x) := by
  intro r
  refine ⟨⟨(-r, (0, 0)), ?_⟩, ?_⟩
  · change fderiv ℝ equation x (-r, (0, 0)) = 0
    rw [equation.fderiv]
    rfl
  · change fderiv ℝ curvature x (-r, (0, 0)) = r
    rw [curvature.fderiv]
    exact neg_neg r

theorem regular_value (η : ℝ) : η ∈ regularValuesWithin equation curvature Set.univ 0 := by
  intro x _ _ _
  exact restricted_surjective x

end IndexTheory.FredholmOrientation.FiniteCurvatureData

#lint- only unusedArguments simpNF checkType synTaut
