/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.BochnerRicciFlux
import DifferentialGeometry.Geometry.Metric.Evaluation

/-!
# Energy of the scalar Bochner flux

Bounded profile and gradient produce actual flux integrability from the
squared-gradient derivative and Laplacian energies. The measure is any
Borel measure and need not have finite total mass.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
/-- Bounded profile and gradient give finite Bochner flux energy from two scalar energies. -/
theorem integrable_bochnerRicciFlux_energy
    (g : SmoothRiemannianMetric I M) (w X : C^∞⟮I, M; ℝ⟯) (μ : Measure M)
    {W A : ℝ} (hw : ∀ x, |w x| ≤ W)
    (hX : ∀ x, g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2)
    (hu : Integrable (fun x => g.inner x (gradientFun g (normGradSqFun g X) x)
      (gradientFun g (normGradSqFun g X) x)) μ)
    (hell : Integrable (fun x => (ΔG g X x) ^ 2) μ) :
    Integrable (fun x => g.inner x (bochnerRicciFlux g w X x)
      (bochnerRicciFlux g w X x)) μ ∧
    (∫ x, g.inner x (bochnerRicciFlux g w X x) (bochnerRicciFlux g w X x) ∂μ) ≤
      W ^ 2 / 2 * (∫ x, g.inner x (gradientFun g (normGradSqFun g X) x)
        (gradientFun g (normGradSqFun g X) x) ∂μ) +
      2 * W ^ 2 * A ^ 2 * (∫ x, (ΔG g X x) ^ 2 ∂μ) := by
  let F := bochnerRicciFlux g w X
  have hb (x : M) : g.inner x (F x) (F x) ≤
      W ^ 2 / 2 * g.inner x (gradientFun g (normGradSqFun g X) x)
        (gradientFun g (normGradSqFun g X) x) +
      2 * W ^ 2 * A ^ 2 * (ΔG g X x) ^ 2 := by
    let U := gradientFun g (normGradSqFun g X) x
    let B := gradientFun g X x
    let V := (w x / 2) • U
    let Z := (w x * ΔG g X x) • B
    have hp := metric_inner_self_nonneg g x (V + Z)
    have hid : g.inner x (V - Z) (V - Z) + g.inner x (V + Z) (V + Z) =
        2 * (g.inner x V V + g.inner x Z Z) := by
      simp only [map_add, add_apply, map_sub, sub_apply]
      ring
    have hs : w x ^ 2 ≤ W ^ 2 := by nlinarith [hw x, sq_abs (w x), abs_nonneg (w x)]
    have hv : g.inner x V V ≤ W ^ 2 / 4 * g.inner x U U := by
      change g.inner x ((w x / 2) • U) ((w x / 2) • U) ≤ _
      rw [g.metric_inner_smul_self]
      nlinarith [mul_le_mul_of_nonneg_right hs (metric_inner_self_nonneg g x U)]
    have hz : g.inner x Z Z ≤ W ^ 2 * A ^ 2 * (ΔG g X x) ^ 2 := by
      change g.inner x ((w x * ΔG g X x) • B) ((w x * ΔG g X x) • B) ≤ _
      rw [g.metric_inner_smul_self, mul_pow]
      calc
        _ ≤ w x ^ 2 * (ΔG g X x) ^ 2 * A ^ 2 :=
          mul_le_mul_of_nonneg_left (hX x)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ ≤ W ^ 2 * (ΔG g X x) ^ 2 * A ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring
    have hf : F x = V - Z := bochnerRicciFlux_apply g w X x
    rw [hf]
    change g.inner x (V - Z) (V - Z) ≤
      W ^ 2 / 2 * g.inner x U U + 2 * W ^ 2 * A ^ 2 * (ΔG g X x) ^ 2
    nlinarith
  have hd := (hu.const_mul (W ^ 2 / 2)).add (hell.const_mul (2 * W ^ 2 * A ^ 2))
  simp only [Pi.add_def] at hd
  have hi : Integrable (fun x => g.inner x (F x) (F x)) μ := by
    apply hd.mono' (contMDiff_metric_inner g F F).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x (F x))]
        using hb x
  refine ⟨hi, ?_⟩
  have hbound := integral_mono hi hd hb
  rw [integral_add (hu.const_mul (W ^ 2 / 2))
    (hell.const_mul (2 * W ^ 2 * A ^ 2)), integral_const_mul, integral_const_mul] at hbound
  exact hbound
end DifferentialGeometry.Geometry.Operator

