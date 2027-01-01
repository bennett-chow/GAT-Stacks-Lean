/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CommutatorPath
import RicciFlow.Geometry.LieGroup.ExponentialPathLifting

/-! # Small logarithms of actual group commutators

Lift the literal commutator path through the genuine exponential, starting at
zero. The bilinear speed estimate provides the compact continuation budget and
the norm of the endpoint. Neither exponential injectivity nor simple
connectedness is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Two small exponential elements have an actual commutator logarithm in the
same ball, with a bilinear bound in the original model norm. -/
theorem exists_exp_commutator_log {r : ℝ} (hr0 : 0 < r)
    (hr : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 64)
    (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ∃ z : E, ‖z‖ < r ∧
      exp (I := I) (G := G) z = exp (I := I) (G := G) x * exp (I := I) (G := G) y *
        (exp (I := I) (G := G) x)⁻¹ * (exp (I := I) (G := G) y)⁻¹ ∧
      ‖z‖ ≤ 8 * ‖tangentBracket (I := I) (G := G)‖ * ‖x‖ * ‖y‖ := by
  let k := ‖tangentBracket (I := I) (G := G)‖
  let C := 4 * k * ‖x‖ * ‖y‖
  let β : ℝ → G := oneParameterCurve (I := I) (G := G) y
  let γ : ℝ → G := fun t => exp (I := I) (G := G) x * β t *
    (exp (I := I) (G := G) x)⁻¹ * (β t)⁻¹
  have hk : 0 ≤ k := norm_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hx' : k * ‖x‖ ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_left hx hk).trans hr
  have hy' : k * ‖y‖ ≤ 1 / 4 := by
    have hh := (mul_le_mul_of_nonneg_left hy hk).trans hr
    linarith
  have hbudget : 2 * C < r := by
    have hh := mul_le_mul_of_nonneg_right hx' (norm_nonneg y)
    dsimp only [C]
    nlinarith
  have hβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β := contMDiff_oneParameterCurve y
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    ((contMDiff_const.mul hβ).mul contMDiff_const).mul hβ.inv
  obtain ⟨η, hη, _, hdist⟩ := exists_exp_lift_of_integral_lt
    (I := I) (G := G) (γ := γ) (v := fun _ => C) (x₀ := (0 : E))
    (show (0 : ℝ) ≤ 1 by norm_num) (show k * r ≤ 1 / 4 by linarith)
    (hγ.of_le (by norm_num)).contMDiffOn intervalIntegrable_const
    (fun _ _ => hC)
    (fun t ht => norm_leftTrivializedDifferential_commutator_exp_le (I := I) (G := G)
      x y (by change k * ‖x‖ ≤ _; linarith) hy' ⟨ht.1.le, ht.2.le⟩)
    (show exp (I := I) (G := G) (0 : E) = γ 0 by
      simp only [γ, β, exp_zero, oneParameterCurve_zero, mul_one, mul_inv_cancel,
        inv_one])
    (by simpa only [norm_zero, zero_add, intervalIntegral.integral_const,
      sub_zero, one_smul] using hbudget)
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, le_rfl⟩
  refine ⟨η 1, ?_, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right] using (hη.2.2 1 h1).1
  · exact (hη.2.2 1 h1).2
  · have hd := hdist 1 h1
    simp only [sub_zero, intervalIntegral.integral_const, one_smul] at hd
    exact hd.trans_eq (by dsimp only [C, k]; ring)

end LieGroup
