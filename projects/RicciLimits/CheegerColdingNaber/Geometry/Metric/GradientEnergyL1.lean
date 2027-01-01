/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.EnergyDifference
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Sharp actual energy and Dirichlet pairings give strong gradient recovery. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Vanishing actual gradient difference and bounded reference energy imply
L1 convergence of the actual energy densities, with the original source measures. -/
theorem tendsto_integral_abs_gradient_energy_sub
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    (e : ∀ i, X i → M i) (u v : ∀ i, M i → ℝ)
    (hu : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x)) (gradFun (g i) (u i) (e i x))) (μ i))
    (hv : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (gradFun (g i) (v i) (e i x)) (gradFun (g i) (v i) (e i x))) (μ i))
    (huv : ∀ i, Integrable (fun x => (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x)) (gradFun (g i) (v i) (e i x))) (μ i))
    (hreference : ∃ B : ℝ, ∀ᶠ i in atTop,
      (∫ x, (g i).inner (e i x) (gradFun (g i) (v i) (e i x))
        (gradFun (g i) (v i) (e i x)) ∂μ i) ≤ B)
    (hdifference : Tendsto (fun i => ∫ x, (g i).inner (e i x)
      (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x))
      (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x)) ∂μ i)
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, |(g i).inner (e i x)
      (gradFun (g i) (u i) (e i x)) (gradFun (g i) (u i) (e i x)) -
      (g i).inner (e i x) (gradFun (g i) (v i) (e i x))
        (gradFun (g i) (v i) (e i x))| ∂μ i) atTop (𝓝 0) := by
  let U := fun i (x : X i) => (g i).inner (e i x)
    (gradFun (g i) (u i) (e i x)) (gradFun (g i) (u i) (e i x))
  let V := fun i (x : X i) => (g i).inner (e i x)
    (gradFun (g i) (v i) (e i x)) (gradFun (g i) (v i) (e i x))
  let D := fun i (x : X i) => (g i).inner (e i x)
    (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x))
    (gradFun (g i) (u i) (e i x) - gradFun (g i) (v i) (e i x))
  have hD (i : ℕ) : Integrable (D i) (μ i) := by
    apply ((hu i).add (hv i) |>.sub ((huv i).const_mul 2)).congr
    apply Eventually.of_forall
    intro x
    dsimp only [D, Pi.add_apply, Pi.sub_apply]
    simp only [map_sub, _root_.sub_apply,
      (g i).symm (e i x) (gradFun (g i) (v i) (e i x))]
    ring
  have hbound (i : ℕ) {t : ℝ} (ht : 0 < t) :
      (∫ x, |U i x - V i x| ∂μ i) ≤
        (1 + 1 / t) * (∫ x, D i x ∂μ i) + t * (∫ x, V i x ∂μ i) := by
    calc
      _ ≤ ∫ x, (1 + 1 / t) * D i x + t * V i x ∂μ i := by
        apply integral_mono ((hu i).sub (hv i)).abs
          (((hD i).const_mul (1 + 1 / t)).add ((hv i).const_mul t))
        intro x
        exact abs_metric_energy_sub_le (g i) (e i x) _ _ ht
      _ = _ := by
        rw [integral_add, integral_const_mul, integral_const_mul]
        · exact (hD i).const_mul (1 + 1 / t)
        · exact (hv i).const_mul t
  obtain ⟨B, hB⟩ := hreference
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun i => hl.trans_le (integral_nonneg fun _ => abs_nonneg _)
  · intro ε hε
    let t := ε / (2 * (|B| + 1))
    have ht : 0 < t := by dsimp only [t]; positivity
    have htB : t * (|B| + 1) = ε / 2 := by dsimp only [t]; field_simp
    have hC : 0 < 1 + 1 / t := by positivity
    have hsmall := hdifference.eventually (gt_mem_nhds
      (show (0 : ℝ) < ε / (2 * (1 + 1 / t)) by positivity))
    filter_upwards [hB, hsmall] with i hi hdi
    change (∫ x, D i x ∂μ i) < ε / (2 * (1 + 1 / t)) at hdi
    have hCd : (1 + 1 / t) * (∫ x, D i x ∂μ i) < ε / 2 := by
      apply (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
      apply (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hC)).mp at hdi
      nlinarith
    have hV : t * (∫ x, V i x ∂μ i) ≤ ε / 2 := by
      calc
        _ ≤ t * (|B| + 1) := mul_le_mul_of_nonneg_left
          (hi.trans ((le_abs_self B).trans (by linarith))) ht.le
        _ = _ := htB
    exact (hbound i ht).trans_lt (by linarith)
end DifferentialGeometry
