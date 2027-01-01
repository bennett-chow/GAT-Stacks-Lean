import IndexTheory.Geometry.ExteriorInverseGramBounds
import IndexTheory.Geometry.MetricCoordinateDecay
import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelBounds

/-! # Exterior connection and inverse-metric derivative decay -/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Actual C² metric decay yields a common late-radius constant for the inverse
metric derivative, connection, and first connection derivative. -/
theorem exists_late_connection_decay_of_coefficient_decay
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧
      ∀ α x : U, R₁ ≤ ‖(x : E)‖ →
      (∀ d i j, |partialDeriv d (chartInvGramOnE g α i j) x| ≤
        D * ‖(x : E)‖ ^ (-τ-1)) ∧
      (∀ i j k, |chartChristoffel g α i j k x| ≤ D * ‖(x : E)‖ ^ (-τ-1)) ∧
      (∀ d i j k, |partialDeriv d (chartChristoffel g α i j k) x| ≤
        D * ‖(x : E)‖ ^ (-τ-2)) := by
  have hz (x : U) (hx : R₀ ≤ ‖(x : E)‖) :
      ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : E)‖ ^ (-τ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hdecay 0 (by omega) x hx
  obtain ⟨R,A,hR,hA,hinv⟩ := exists_late_inverseGram_bound_of_coefficient_decay U g hτ hz
  obtain ⟨D,hD,hder⟩ := exists_coordinate_metric_derivative_decay U g
    (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) hC hdecay
  let n : ℝ := Module.finrank ℝ E
  let K₁ := n^2*A^2*D
  let K₂ := (3/2)*n*A*D
  let K₃ := (3/2)*n^3*A^2*D^2+(3/2)*n*A*D
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  refine ⟨max R 1,K₁+K₂+K₃,hR.trans (le_max_left _ _),le_max_right _ _,
    by positivity,fun α x hx => ?_⟩
  have hxR : R ≤ ‖(x : E)‖ := (le_max_left _ _).trans hx
  have hx₀ := hR.trans hxR
  have hx₁ : 1 ≤ ‖(x : E)‖ := (le_max_right _ _).trans hx
  have htarget := mem_interior_extChartAt_opens_target U α x
  let q := D * ‖(x : E)‖ ^ (-τ-1)
  let s := D * ‖(x : E)‖ ^ (-τ-2)
  have hq : 0 ≤ q := mul_nonneg hD (Real.rpow_nonneg (norm_nonneg _) _)
  have hbr := chartChristoffelBracket_abs_le g α (x : E) (hder α x hx₀).1
  have hdbr := chartChristoffelBracketDeriv_abs_le g α (x : E) (hder α x hx₀).2
  have hdInv := invGramD_abs_le g α htarget hA (hinv α x hxR) (hder α x hx₀).1
  constructor
  · intro d i j
    calc
      _ ≤ n^2*A^2*q := hdInv d i j
      _ = K₁*‖(x : E)‖^(-τ-1) := by dsimp [K₁,q]; ring
      _ ≤ (K₁+K₂+K₃)*‖(x : E)‖^(-τ-1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  constructor
  · intro i j k
    have hh := christoffel_abs_le g α (x : E) i j k hA (hinv α x hxR k) (hbr i j)
    calc
      _ ≤ (1/2)*n*A*(3*q) := hh
      _ = K₂*‖(x : E)‖^(-τ-1) := by dsimp [K₂,q]; ring
      _ ≤ (K₁+K₂+K₃)*‖(x : E)‖^(-τ-1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · intro d i j k
    have hh := christoffelD_abs_le g α htarget d i j k hA (by positivity)
      (hinv α x hxR k) (hdInv d k) (hbr i j) (hdbr d i j)
    have hp : (‖(x : E)‖^(-τ-1))^2 ≤ ‖(x : E)‖^(-τ-2) := by
      rw [← Real.rpow_mul_natCast (norm_nonneg _)]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num; linarith)
    have hp' := mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (3/2 : ℝ)*n^3*A^2*D^2)
    calc
      _ ≤ (1/2)*n*(n^2*A^2*q*(3*q)+A*(3*s)) := hh
      _ ≤ K₃*‖(x : E)‖^(-τ-2) := by dsimp only [K₃,q,s] at *; nlinarith [hp']
      _ ≤ (K₁+K₂+K₃)*‖(x : E)‖^(-τ-2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end IndexTheory
