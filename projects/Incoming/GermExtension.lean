/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import AnalyticLine
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # A smooth representative of a nonzero analytic germ

Cut off inside the ball of analyticity. On a smaller ball the cutoff
is identically one, so the germ retains its original order along each line.
-/

noncomputable section
open Filter Metric
open scoped Topology ContDiff

namespace MMPCheck

private theorem smooth_germ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (ha : AnalyticAt ℝ f x) :
    ∃ F : E → ℝ, HasCompactSupport F ∧ ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, hf⟩ := ha.exists_ball_analyticOnNhd
  let b : ContDiffBump x :=
    ⟨r / 2 / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  refine ⟨(b : E → ℝ) * f, b.hasCompactSupport.mul_right, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball x r
    · exact b.contDiffAt.mul (hf y hy).contDiffAt
    have he : b.rOut < dist y x := (half_lt_self hr).trans_le (le_of_not_gt hy)
    have hv : ∀ᶠ z in 𝓝 y, b.rOut < dist z x :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).eventually_mem he
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hv] with z hz
    rw [Pi.mul_apply, b.zero_of_le_dist hz.le, zero_mul]
  · filter_upwards [b.eventuallyEq_one] with z hz
    change b z = 1 at hz
    rw [Pi.mul_apply, hz, one_mul]

/-- A smooth function agreeing with the real analytic germ and having a
nonvanishing iterated derivative in some fixed direction. -/
theorem germ_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (ha : AnalyticAt ℝ f x)
    (hn : ¬ f =ᶠ[𝓝 x] (fun _ => 0)) :
    ∃ (F : E → ℝ) (v : E) (n : ℕ), ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 x] f ∧ jetDir n v F x ≠ 0 := by
  obtain ⟨F, -, hF, he⟩ := smooth_germ ha
  obtain ⟨v, n, h⟩ := analytic_line (ha.congr he.symm) (fun hz => hn (he.symm.trans hz))
  exact ⟨F, v, n, hF, he, h⟩

/-- One real component of a nonzero holomorphic germ is nonzero as a
germ. Its square is bounded by the squared norm of the holomorphic function. -/
theorem complex_germ_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {f : E → ℂ} {x : E} (ha : AnalyticAt ℂ f x)
    (hn : ¬ f =ᶠ[𝓝 x] (fun _ => 0)) :
    ∃ (F : E → ℝ) (v : E) (n : ℕ), ContDiff ℝ ∞ F ∧
      (∀ᶠ z in 𝓝 x, F z ^ 2 ≤ ‖f z‖ ^ 2) ∧ jetDir n v F x ≠ 0 := by
  have hr : AnalyticAt ℝ f x := ha.restrictScalars
  have hc : ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ (¬ g =ᶠ[𝓝 x] (fun _ => 0)) ∧
      ∀ z, g z ^ 2 ≤ ‖f z‖ ^ 2 := by
    by_cases he : Complex.reCLM ∘ f =ᶠ[𝓝 x] (fun _ => 0)
    · refine ⟨Complex.imCLM ∘ f, (Complex.imCLM.analyticAt _).comp hr, ?_, ?_⟩
      · intro hi
        apply hn
        filter_upwards [he, hi] with z hz hw
        exact Complex.ext hz hw
      · intro z
        rw [pow_two, ← Complex.normSq_eq_norm_sq]
        exact Complex.im_sq_le_normSq (f z)
    · refine ⟨Complex.reCLM ∘ f, (Complex.reCLM.analyticAt _).comp hr, he, ?_⟩
      intro z
      rw [pow_two, ← Complex.normSq_eq_norm_sq]
      exact Complex.re_sq_le_normSq (f z)
  obtain ⟨g, hg, hn', hle⟩ := hc
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  obtain ⟨F, v, n, hF, he, hj⟩ := germ_extension hg hn'
  refine ⟨F, v, n, hF, ?_, hj⟩
  filter_upwards [he] with z hz
  rw [hz]
  exact hle z

end MMPCheck
end
