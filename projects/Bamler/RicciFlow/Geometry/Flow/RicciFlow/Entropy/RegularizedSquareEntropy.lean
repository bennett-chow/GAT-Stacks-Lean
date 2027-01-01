/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.RegularizedSquareFisher
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityNashFormula

/-!
# Perelman and Nash entropy of a regularized square

A smooth function may vanish or change sign. Adding a positive constant to
its square and normalizing by the actual Riemannian-volume integral gives
a positive probability density. The Fisher estimate yields an upper bound
for `W + N` retaining the full scalar-curvature integral.

The scalar integral must be retained over the whole manifold while the
regularizer is positive. A local scalar upper bound on a cutoff ball can
only be used after the exterior regularization term has vanished.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [Nonempty M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized regularized square has a `W + N` upper bound.
The original function need not be positive or nonzero. All scalar curvature,
including the contribution outside any proposed cutoff support, is retained.
The entropy integral has its required coefficient `2`. -/
theorem regularized_square_W_add_N_le
    (g : SmoothRiemannianMetric I M) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let c := ∫ x, h x ^ 2 + ε ∂μ
    let v := fun x => (h x ^ 2 + ε) / c
    densityWEntropy g τ v + densityNashEntropy g τ v ≤
      (4 * τ / c) * (∫ x, normGradSqFun g h x ∂μ) +
        (τ / c) * (∫ x, metricScalarAt g x * (h x ^ 2 + ε) ∂μ) -
        (2 / c) * (∫ x, (h x ^ 2 + ε) * Real.log (h x ^ 2 + ε) ∂μ) +
        2 * Real.log c - (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * τ) -
        3 * (Module.finrank ℝ E : ℝ) / 2 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let q : M → ℝ := fun x => h x ^ 2 + ε
  let c := ∫ x, q x ∂μ
  let v : M → ℝ := fun x => q x / c
  have hq : ContMDiff I 𝓘(ℝ) ∞ q := (hh.pow 2).add contMDiff_const
  have hqp (x : M) : 0 < q x := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hiq : Integrable q μ :=
    hq.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : 0 < c := by
    obtain ⟨x⟩ := ‹Nonempty M›
    exact integral_pos_of_integrable_nonneg_nonzero hq.continuous hiq
      (fun y => (hqp y).le) (hqp x).ne'
  have hv : ContMDiff I 𝓘(ℝ) ∞ v := hq.div_const c
  have hvp (x : M) : 0 < v x := div_pos (hqp x) hc
  have hiv : Integrable v μ :=
    hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hunit : (∫ x, v x ∂μ) = 1 := by
    rw [show v = fun x => q x / c from rfl, integral_div, div_self hc.ne']
  let f := perelmanPotential (Module.finrank ℝ E) τ v
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hv hvp
  have hig : Integrable (fun x => normGradSqFun g h x) μ :=
    (normGradSqFun_contMDiff g hh).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hif : Integrable (fun x => v x * normGradSqFun g f x) μ :=
    (hv.mul (normGradSqFun_contMDiff g hf)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (fun x => v x * metricScalarAt g x) μ :=
    (hv.mul (metricScalar_smooth g)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR :
      (∫ x, v x * metricScalarAt g x ∂μ) =
        (1 / c) * ∫ x, metricScalarAt g x * q x ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [v]
    ring
  have hF :
      (∫ x, v x * normGradSqFun g f x ∂μ) ≤
        (4 / c) * ∫ x, normGradSqFun g h x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hif (hig.const_mul _)
      (regularized_square_potential_energy_le g (Module.finrank ℝ E) hh hε hc hτ)
  have henergy :
      densityPerelmanEnergy g τ v ≤
        (4 / c) * (∫ x, normGradSqFun g h x ∂μ) +
          (1 / c) * ∫ x, metricScalarAt g x * q x ∂μ := by
    unfold densityPerelmanEnergy
    change (∫ x, v x * (normGradSqFun g f x + metricScalarAt g x) ∂μ) ≤ _
    simp_rw [mul_add]
    rw [integral_add hif hiR, hR]
    exact add_le_add hF le_rfl
  have hiH : Integrable (fun x => Real.negMulLog (q x)) μ :=
    (Real.continuous_negMulLog.comp hq.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hH :
      (∫ x, Real.negMulLog (v x) ∂μ) =
        (1 / c) * (∫ x, Real.negMulLog (q x) ∂μ) + Real.log c := by
    have he (x : M) :
        Real.negMulLog (v x) =
          (1 / c) * Real.negMulLog (q x) + v x * Real.log c := by
      dsimp only [v]
      simp only [Real.negMulLog_def]
      rw [Real.log_div (hqp x).ne' hc.ne']
      ring
    simp_rw [he]
    rw [integral_add (hiH.const_mul _) (hiv.mul_const _), integral_const_mul,
      integral_mul_const, hunit, one_mul]
  have hN := densityNashEntropy_eq_integral_negMulLog_of_integral_eq_one
    g hτ hv.continuous hunit
  change densityNashEntropy g τ v = _ at hN
  rw [hH] at hN
  have hneg :
      (∫ x, Real.negMulLog (q x) ∂μ) = -(∫ x, q x * Real.log (q x) ∂μ) := by
    simp only [Real.negMulLog_eq_neg, integral_neg]
  rw [hneg] at hN
  have hW := densityWEntropy_eq g hτ hv hvp hunit
  have hb := mul_le_mul_of_nonneg_left henergy hτ.le
  change densityWEntropy g τ v + densityNashEntropy g τ v ≤ _
  dsimp only [q] at hN hb
  simp only [div_eq_mul_inv] at hN hW hb ⊢
  nlinarith only [hN, hW, hb]

end DifferentialGeometry.PDE.RicciFlow.Entropy
