import Continuation.DiracComplexGauge.ComplexLift

/-! Smooth complex-linear maps representing a prescribed real germ. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ContinuousLinearMap
variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A smooth family of real maps that is complex-linear near a point has a smooth
complex-linear representative with exactly the prescribed real germ. -/
theorem exists_contDiffAt_complexLinearMap [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {A : V → E →L[ℝ] F} {x : V} {n : ℕ∞ω} (hA : ContDiffAt ℝ n A x)
    (hcomplex : ∀ᶠ y in 𝓝 x, ∃ C : E →L[ℂ] F, C.restrictScalars ℝ = A y) :
    ∃ C : V → E →L[ℂ] F, ContDiffAt ℝ n C x ∧
      ∀ᶠ y in 𝓝 x, (C y).restrictScalars ℝ = A y := by
  let A₁ : V → ℝ →L[ℝ] E →L[ℝ] F :=
    fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (A y)
  have hA₁ : ContDiffAt ℝ n A₁ x := contDiffAt_const.smulRight hA
  have hc₁ : ∀ᶠ y in 𝓝 x, ∀ r : ℝ, ∃ D : E →L[ℂ] F,
      D.restrictScalars ℝ = A₁ y r := by
    filter_upwards [hcomplex] with y hy
    obtain ⟨C, hC⟩ := hy
    intro r
    refine ⟨r • C, ?_⟩
    apply ContinuousLinearMap.ext
    intro u
    change r • C u = r • A y u
    exact congrArg (r • ·) (congrArg (fun T : E →L[ℝ] F => T u) hC)
  obtain ⟨D, hD, heq⟩ := exists_contDiffAt_complex_oneForm hA₁ hc₁
  refine ⟨fun y => D y 1, hD.clm_apply contDiffAt_const, ?_⟩
  filter_upwards [heq] with y hy
  simpa only [A₁, smulRight_apply, id_apply, one_smul] using hy 1

end ContinuousLinearMap
