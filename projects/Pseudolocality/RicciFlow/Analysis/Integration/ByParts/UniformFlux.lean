/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.WeightedFlux
import RicciFlow.Analysis.Integration.ByParts.IntegrableWeightFlux

/-! # Uniform vanishing of actual first-order cutoff fluxes -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform L1 control of the actual solution gradient makes the first-order
flux vanish for one common sequence with uniformly vanishing cutoff gradients. -/
theorem tendstoUniformlyOn_weighted_gradient_flux
    {ι : Type*} (g : ι → SmoothRiemannianMetric I M) (J : Set ι)
    (χ : ℕ → M → ℝ) (h u : ι → M → ℝ) {a : ℕ → ℝ} {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ n, 0 ≤ a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hh : ∀ t ∈ J, AEStronglyMeasurable (h t) (riemannianVolumeMeasure I M (g t)))
    (hhB : ∀ t ∈ J, ∀ x, |h t x| ≤ B)
    (hχ : ∀ n t, t ∈ J → ∀ x,
      (g t).inner x (gradientFun (g t) (χ n) x) (gradientFun (g t) (χ n) x) ≤
        (A * a n) ^ 2)
    (hu : ∀ t ∈ J, Integrable (fun x => Real.sqrt ((g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)))
        (riemannianVolumeMeasure I M (g t)))
    (huC : ∀ t ∈ J, (∫ x, Real.sqrt ((g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
        ∂riemannianVolumeMeasure I M (g t)) ≤ C) :
    TendstoUniformlyOn (fun n t => ∫ x, h t x * (g t).inner x
      (gradientFun (g t) (χ n) x) (gradientFun (g t) (u t) x)
        ∂riemannianVolumeMeasure I M (g t)) (fun _ => 0) atTop J := by
  have hlim : Tendsto (fun n => B * A * C * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha0.const_mul (B * A * C)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [Real.dist_eq, zero_sub, abs_neg]
  apply (integrable_weighted_gradient_pairing_and_bound (g t) (mul_nonneg hA (ha n))
    hB (hh t ht) (hhB t ht) (hχ n t ht) (hu t ht)).2.trans_lt
  apply lt_of_le_of_lt _ hn
  calc
    _ ≤ (B * (A * a n)) * C := mul_le_mul_of_nonneg_left (huC t ht)
      (mul_nonneg hB (mul_nonneg hA (ha n)))
    _ = B * A * C * a n := by ring

/-- A signed L1 weight and a uniformly bounded actual test gradient make the
mixed first-order cutoff flux uniformly vanish along the same sequence. -/
theorem tendstoUniformlyOn_integrable_weight_flux
    {ι : Type*} (g : ι → SmoothRiemannianMetric I M) (J : Set ι)
    (χ : ℕ → M → ℝ) (h v : ι → M → ℝ) {a : ℕ → ℝ} {A G C : ℝ}
    (hA : 0 ≤ A) (hG : 0 ≤ G) (ha : ∀ n, 0 ≤ a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hχ : ∀ n t, t ∈ J → ∀ x,
      (g t).inner x (gradientFun (g t) (χ n) x) (gradientFun (g t) (χ n) x) ≤
        (A * a n) ^ 2)
    (hh : ∀ t ∈ J, ∀ x,
      (g t).inner x (gradientFun (g t) (h t) x) (gradientFun (g t) (h t) x) ≤ G ^ 2)
    (hv : ∀ t ∈ J, Integrable (v t) (riemannianVolumeMeasure I M (g t)))
    (hvC : ∀ t ∈ J, (∫ x, |v t x| ∂riemannianVolumeMeasure I M (g t)) ≤ C) :
    TendstoUniformlyOn (fun n t => ∫ x, v t x * (g t).inner x
      (gradientFun (g t) (χ n) x) (gradientFun (g t) (h t) x)
        ∂riemannianVolumeMeasure I M (g t)) (fun _ => 0) atTop J := by
  have hlim : Tendsto (fun n => A * G * C * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha0.const_mul (A * G * C)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [Real.dist_eq, zero_sub, abs_neg]
  apply (integrable_weight_flux_bound (g t) (mul_nonneg hA (ha n)) hG
    (hχ n t ht) (hh t ht) (hv t ht)).2.trans_lt
  apply lt_of_le_of_lt _ hn
  calc
    _ ≤ ((A * a n) * G) * C := mul_le_mul_of_nonneg_left (hvC t ht)
      (mul_nonneg (mul_nonneg hA (ha n)) hG)
    _ = A * G * C * a n := by ring

end RicciFlow.Analysis.Integration.ByParts
