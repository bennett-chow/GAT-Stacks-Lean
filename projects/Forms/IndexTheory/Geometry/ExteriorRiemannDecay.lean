import IndexTheory.Geometry.ExteriorCoordinateCurvatureDecay
import IndexTheory.Geometry.CoordinateCurvatureNormBounds
import IndexTheory.Geometry.ExteriorInverseGramBounds

/-! # Intrinsic full Riemann norm decay from exterior C² coefficients -/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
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

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- C² asymptotic Euclidean metric decay produces the actual full tensor
squared-curvature decay, with a single constant beyond a single late radius. -/
theorem exists_late_normSq_metricRm04At_decay_of_coefficient_decay
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧
      ∀ x : U, R₁ ≤ ‖(x : E)‖ →
      normSq0S g x 4 (metricRm04At g x) ≤ D * ‖(x : E)‖ ^ (-2*τ-4) := by
  classical
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hz (x : U) (hx : R₀ ≤ ‖(x : E)‖) :
      ‖metricCoefficientsOnOpen U g x - B‖ ≤ C * ‖(x : E)‖ ^ (-τ) := by
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hdecay 0 (by omega) x hx
  obtain ⟨R,Q,hR,hR₁,hQ,hRm⟩ :=
    exists_late_chartRiemannTensor_decay_of_coefficient_decay U g hC hτ hdecay
  obtain ⟨S,A,_,hA,hinv⟩ := exists_late_inverseGram_bound_of_coefficient_decay U g hτ hz
  let b := chartModelBasis E
  let B₀ : ℝ := 1 + ∑ i, ‖b i‖
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hb (i) : ‖b i‖ ≤ B₀ := by
    have hh : ‖b i‖ ≤ ∑ j, ‖b j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
    dsimp only [B₀]
    linarith
  let G := (C + ‖B‖) * B₀ ^ 2
  have hG : 0 ≤ G := mul_nonneg (add_nonneg hC (norm_nonneg _)) (sq_nonneg _)
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨max R S,n^10*A^4*G^2*Q^2,hR.trans (le_max_left _ _),
    hR₁.trans (le_max_left _ _),by positivity,fun x hx => ?_⟩
  have hxR : R ≤ ‖(x : E)‖ := (le_max_left _ _).trans hx
  have hxS : S ≤ ‖(x : E)‖ := (le_max_right _ _).trans hx
  have hx₀ := hR.trans hxR
  have hx₁ := hR₁.trans hxR
  have hc : ‖metricCoefficientsOnOpen U g x‖ ≤ C + ‖B‖ := by
    calc
      _ = ‖(metricCoefficientsOnOpen U g x-B)+B‖ := by rw [sub_add_cancel]
      _ ≤ ‖metricCoefficientsOnOpen U g x-B‖ + ‖B‖ := norm_add_le _ _
      _ ≤ C * ‖(x : E)‖ ^ (-τ) + ‖B‖ := add_le_add (hz x hx₀) le_rfl
      _ ≤ C*1+‖B‖ := add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hx₁ (show -τ ≤ 0 by linarith)) hC) le_rfl
      _ = C+‖B‖ := by ring
  have hg (i j) : |metricCoefficientsOnOpen U g x (b i) (b j)| ≤ G := by
    calc
      _ ≤ ‖metricCoefficientsOnOpen U g x‖ * ‖b i‖ * ‖b j‖ :=
        (metricCoefficientsOnOpen U g x).le_opNorm₂ _ _
      _ ≤ (C+‖B‖)*B₀*B₀ := mul_le_mul
        (mul_le_mul hc (hb i) (norm_nonneg _) (add_nonneg hC (norm_nonneg _)))
        (hb j) (norm_nonneg _) (mul_nonneg (add_nonneg hC (norm_nonneg _)) hB₀)
      _ = G := by dsimp only [G]; ring
  have h := normSq_metricRm04At_le_of_coordinate_bounds U g x hA hG
    (mul_nonneg hQ (Real.rpow_nonneg (norm_nonneg _) _)) (hinv x x hxS) hg (hRm x x hxR)
  refine h.trans_eq ?_
  rw [mul_pow Q _,← Real.rpow_mul_natCast (norm_nonneg _)]
  have he : (-τ-2)*(2 : ℕ) = -2*τ-4 := by norm_num; ring
  rw [he]
  dsimp only [n]
  ring

end IndexTheory
