/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PowerGradientKato
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Positive powers of the actual harmonic-gradient norm satisfy weak Kato inequalities. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison

/-- Nonnegative powers of square-root regularizations converge against compact continuous tests,
with a locally finite measure and no finite-total-mass assumption. -/
theorem tendsto_integral_sqrt_add_rpow_mul
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {e f : X → ℝ} (he : Continuous e) (hf : Continuous f) (hfc : HasCompactSupport f)
    {β : ℝ} (hβ : 0 ≤ β) {ε : ℕ → ℝ} (hε : ∀ i, ε i ≤ 1)
    (hεzero : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, Real.sqrt (ε i + e x) ^ β * f x ∂μ) atTop
      (𝓝 (∫ x, Real.sqrt (e x) ^ β * f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => Real.sqrt (1 + e x) ^ β * |f x|)
  · exact Eventually.of_forall fun i =>
      ((((continuous_const.add he).sqrt).rpow_const
        (fun _ => Or.inr hβ)).mul hf).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) β)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt (by linarith [hε i])) hβ) (abs_nonneg _)
  · exact ((((continuous_const.add he).sqrt).rpow_const
      (fun _ => Or.inr hβ)).mul hf.abs).integrable_of_hasCompactSupport
      hfc.abs.mul_left
  · exact Eventually.of_forall fun x => by
      have hh := (Real.continuous_sqrt.tendsto (0 + e x)).comp (hεzero.add_const (e x))
      simpa only [zero_add, Function.comp_apply] using
        ((Real.continuous_rpow_const hβ).tendsto _ |>.comp hh).mul_const (f x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The beta power of the actual gradient length has distributional Laplacian
at least minus beta times kappa times that power. Critical
points are retained; no smoothness of the unregularized norm is asserted. -/
theorem neg_gradient_power_isLaplacianLEDistributionalOn_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U : Set M} (hU : IsOpen U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hκ : 0 ≤ κ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hcoef : 0 ≤ 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ricciBoundedBelowOn g U (-κ)) :
    IsLaplacianLEDistributionalOn g (fun x => -(Real.sqrt (normGradSqFun g u x) ^ β))
      (fun x => (β * κ) * Real.sqrt (normGradSqFun g u x) ^ β) U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let e := normGradSqFun g u
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := normGradSqFun_contMDiff g hu
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    dsimp only [ε]
    exact inv_le_one_of_one_le₀ (by have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hεzero : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let q := fun i x => Real.sqrt (ε i + e x) ^ β
  have hsq (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.sqrt (ε i + e x)) :=
    contMDiff_sqrt_pos_add e he (normGradSqFun_nonneg g u) (hε i)
  have hq (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q i) := by
    intro x
    have hp : 0 < Real.sqrt (ε i + e x) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hε i) (normGradSqFun_nonneg g u x))
    exact (Real.contDiffAt_rpow_const_of_ne hp.ne').contMDiffAt.comp x (hsq i).contMDiffAt
  have hweak (i : ℕ) : IsLaplacianLEDistributionalOn g (fun x => -q i x)
      (fun x => (β * κ) * q i x) U := by
    apply IsLaplacianLEDistributionalOn.of_smooth g hU (hq i).neg
      ((continuous_const.mul (hq i).continuous).continuousOn.locallyIntegrableOn hU.measurableSet)
    intro x hx
    have hb := laplacian_regularized_gradient_power_ge_hessian_of_harmonic
      g hu hU hharm hκ (hε i) hβ0 hβ1 hRic hx
    have hW : 0 ≤ (β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
        (Module.finrank ℝ E : ℝ)) * normSq0S g x 2 (hessTensorAt g u x) *
          Real.sqrt (ε i + normGradSqFun g u x) ^ (β - 2) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hβ0 hcoef) (Nat.cast_nonneg _))
        (normSq0S_nonneg g x 2 _)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    rw [Δ_g_neg (g := g) (hq i), ← laplacian_levi_eq g (hq i)]
    change -laplacian (LeviCivita g) g (q i) x ≤ (β * κ) * q i x
    change _ - (β * κ) * q i x ≤ laplacian (LeviCivita g) g (q i) x at hb
    linarith only [hb, hW]
  have hc := he.continuous.sqrt.rpow_const (fun _ => Or.inr hβ0)
  refine ⟨hU, hc.neg.continuousOn.locallyIntegrableOn hU.measurableSet,
    (continuous_const.mul hc).continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro φ hφc hφU hφ0
  have hleft := tendsto_integral_sqrt_add_rpow_mul (μ := μ) he.continuous
    (Δ_g_contMDiff g φ).continuous
    (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφc)) hβ0 hε1 hεzero
  have hright := tendsto_integral_sqrt_add_rpow_mul (μ := μ) he.continuous
    φ.contMDiff.continuous hφc hβ0 hε1 hεzero
  have hb (i : ℕ) := (hweak i).test_le φ hφc hφU hφ0
  simp only [neg_mul, integral_neg, mul_assoc, integral_const_mul] at hb ⊢
  exact le_of_tendsto_of_tendsto hleft.neg ((hright.const_mul κ).const_mul β)
    (Eventually.of_forall hb)

end DifferentialGeometry
