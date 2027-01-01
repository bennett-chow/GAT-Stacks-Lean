/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.Subcritical
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianNorm
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalTrace

/-! # All moments of the Poisson Hessian in dimension at most one -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Geometry.Riemannian
  Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimensions zero and one the magnitude of the full Hessian equals the magnitude
of its trace pointwise. -/
theorem hessianNorm_eq_abs_laplacian_of_dim_le_one
    (hn : Module.finrank ℝ E ≤ 1) (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) {x : M} (hx : x ∈ U) :
    Real.sqrt (normSq0S g x 2 (hessTensorAt g u x)) = |laplacian (LeviCivita g) g u x| := by
  rcases (show Module.finrank ℝ E = 0 ∨ Module.finrank ℝ E = 1 by omega) with hd|hd
  · have hb : ∃ B : Module.Basis (Fin 0) ℝ (TangentSpace I x),
        ∀ i j, g.inner x (B i) (B j) = if i = j then (1:ℝ) else 0 := by
      rw [← hd]; exact exists_orthonormal_basis g x
    obtain ⟨B,hB⟩ := hb
    rw [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis g u x B hB,
      laplacian_eq_sum_hessFun_of_contMDiffOn g hU hu hx B hB]
    simp
  · have hb : ∃ B : Module.Basis (Fin 1) ℝ (TangentSpace I x),
        ∀ i j, g.inner x (B i) (B j) = if i = j then (1:ℝ) else 0 := by
      rw [← hd]; exact exists_orthonormal_basis g x
    obtain ⟨B,hB⟩ := hb
    rw [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis g u x B hB,
      laplacian_eq_sum_hessFun_of_contMDiffOn g hU hu hx B hB]
    simp only [Fin.sum_univ_one,Real.sqrt_sq_eq_abs]

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every nonnegative real exponent has mean at most one in these dimensions. -/
theorem unit_mean_hessian_le_one_of_dim_le_one
    (hn : Module.finrank ℝ E ≤ 1) {g : SmoothRiemannianMetric I M}
    (p : M) {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) ∞ u (riemannianBallOf g p 2))
    (hΔ : ∀ x ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g u x| ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) :
    (⨍ x in riemannianBallOf g p 1,
      Real.sqrt (normSq0S g x 2 (hessTensorAt g u x)) ^ q ∂riemannianVolumeMeasure I M g) ≤ 1 := by
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g p 1
  let U := riemannianBallOf g p 2
  let Q (x : M) := Real.sqrt (normSq0S g x 2 (hessTensorAt g u x)) ^ q
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hBU : B ⊆ U := riemannianBallOf_mono g p (by norm_num)
  have hb (x : M) (hx : x ∈ B) : ‖Q x‖ ≤ 1 := by
    change ‖Real.sqrt _ ^ q‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
      hessianNorm_eq_abs_laplacian_of_dim_le_one hn g hU hu (hBU hx)]
    exact Real.rpow_le_one (abs_nonneg _) (hΔ x (hBU hx)) hq
  rw [setAverage_eq,smul_eq_mul]
  change (μ.real B)⁻¹ * (∫ x in B, Q x ∂μ) ≤ 1
  by_cases hzero : μ.real B = 0
  · simp [hzero]
  · have hv : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hzero)
    have hh := norm_setIntegral_le_of_norm_le_const (f := Q)
      (ENNReal.toReal_pos_iff.mp hv).2 hb
    rw [← div_eq_inv_mul]
    apply (div_le_one hv).mpr
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,one_mul] using hh)

end DifferentialGeometry.PoissonHessian
