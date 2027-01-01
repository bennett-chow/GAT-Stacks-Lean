import IndexTheory.Geometry.MetricCoordinateDerivatives
import IndexTheory.Analysis.IteratedDerivativeConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Exterior decay of the actual metric coordinate derivatives -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry Manifold
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance (k : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ)) := by
  exact ContinuousMultilinearMap.normedAddCommGroup' (𝕜 := ℝ) (G' := E)
    (G := E →L[ℝ] E →L[ℝ] ℝ) (ι := Fin k)

omit [FiniteDimensional ℝ E] in
private theorem multilinear_bilinear_component_le {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) (E →L[ℝ] E →L[ℝ] ℝ))
    (v : Fin k → E) (w z : E) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, ‖v i‖ ≤ B) (hw : ‖w‖ ≤ B) (hz : ‖z‖ ≤ B) :
    |T v w z| ≤ ‖T‖ * B ^ (k + 2) := by
  have hp : (∏ i, ‖v i‖) ≤ B ^ k := by
    calc
      (∏ i, ‖v i‖) ≤ ∏ _i : Fin k, B :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)
      _ = B ^ k := by simp
  calc
    |T v w z| ≤ ‖T v‖ * ‖w‖ * ‖z‖ := (T v).le_opNorm₂ w z
    _ ≤ (‖T‖ * B ^ k) * B * B :=
      mul_le_mul (mul_le_mul ((T.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) hw (norm_nonneg _) (by positivity))
        hz (norm_nonneg _) (by positivity)
    _ = ‖T‖ * B ^ (k + 2) := by rw [pow_add]; ring

/-- Operator-norm decay through order two gives decay of the actual first and
second coordinate derivatives, with one constant independent of point and chart.
No orthonormality of the fixed coordinate basis is needed. -/
theorem exists_coordinate_metric_derivative_decay
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {C τ R₀ : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y - B) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ α x : U, R₀ ≤ ‖(x : E)‖ →
      (∀ d i j, |partialDeriv d (chartGramOnE g α i j) x| ≤
        D * ‖(x : E)‖ ^ (-τ - 1)) ∧
      (∀ d e i j, |partialDeriv d (partialDeriv e (chartGramOnE g α i j)) x| ≤
        D * ‖(x : E)‖ ^ (-τ - 2)) := by
  classical
  let b := chartModelBasis E
  let A : ℝ := 1 + ∑ i, ‖b i‖
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hA₀ : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 1).trans hA
  have hb (i) : ‖b i‖ ≤ A := by
    have hh : ‖b i‖ ≤ ∑ j, ‖b j‖ := Finset.single_le_sum
      (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
    dsimp only [A]
    linarith
  refine ⟨C * A ^ 4,mul_nonneg hC (pow_nonneg hA₀ _),fun α x hx => ?_⟩
  have hd (k : ℕ) (hk : k ≤ 1) (s : Fin (k + 1) → Fin (Module.finrank ℝ E)) (i j) :
      |iteratedFDeriv ℝ (k + 1) (metricCoefficientsOnOpen U g) x
        (fun d => b (s d)) (b i) (b j)| ≤
        (C * A ^ 4) * ‖(x : E)‖ ^ (-τ - ((k + 1 : ℕ) : ℝ)) := by
    have hdec := hdecay (k+1) (by omega) x hx
    rw [iteratedFDeriv_succ_sub_const] at hdec
    have hr : 0 ≤ ‖(x : E)‖ ^ (-τ - ((k + 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (norm_nonneg _) _
    calc
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) (metricCoefficientsOnOpen U g) x‖ * A ^ (k + 1 + 2) :=
        multilinear_bilinear_component_le _ _ _ _ hA₀ (fun d => hb (s d)) (hb i) (hb j)
      _ ≤ (C * ‖(x : E)‖ ^ (-τ - ((k + 1 : ℕ) : ℝ))) * A ^ 4 :=
        mul_le_mul hdec (pow_le_pow_right₀ hA (by omega)) (by positivity) (mul_nonneg hC hr)
      _ = _ := by ring
  constructor
  · intro d i j
    rw [partialDeriv_chartGramOnE_eq_coefficient_derivative]
    have hv : (fun t : Fin 1 => b (![d] t)) = ![b d] := by funext t; fin_cases t; rfl
    have hh := hd 0 (by omega) ![d] i j
    rw [hv] at hh
    simpa only [Nat.reduceAdd,Nat.cast_one,b] using hh
  · intro d e i j
    rw [partialDeriv_partialDeriv_chartGramOnE_eq_coefficient_derivative]
    have hv : (fun t : Fin 2 => b (![d,e] t)) = ![b d,b e] := by funext t; fin_cases t <;> rfl
    have hh := hd 1 (by omega) ![d,e] i j
    rw [hv] at hh
    simpa only [Nat.reduceAdd,Nat.cast_ofNat,b] using hh

end IndexTheory
