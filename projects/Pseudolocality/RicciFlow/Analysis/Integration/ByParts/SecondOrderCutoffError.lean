/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ByParts.IntegrableWeightFlux
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Actual second-order cutoff errors for integrable signed densities -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.ByParts
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A two-sided actual cutoff Laplacian bound controls its flux against an
integrable signed density and a bounded measurable weight. -/
theorem integrable_weight_laplacian_flux_bound
    (g : SmoothRiemannianMetric I M) {χ h v : M → ℝ} {B L : ℝ}
    (hB : 0 ≤ B) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hh : AEStronglyMeasurable h (riemannianVolumeMeasure I M g))
    (hhB : ∀ x, |h x| ≤ B)
    (hΔ : ∀ x, |laplacian (LeviCivita g) g χ x| ≤ L)
    (hv : Integrable v (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => v x * (h x * laplacian (LeviCivita g) g χ x)) μ ∧
    |∫ x, v x * (h x * laplacian (LeviCivita g) g χ x) ∂μ| ≤
      (B * L) * ∫ x, |v x| ∂μ := by
  let μ := riemannianVolumeMeasure I M g
  have hb (x : M) : |v x * (h x * laplacian (LeviCivita g) g χ x)| ≤
      (B * L) * |v x| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (hhB x) (hΔ x) (abs_nonneg _) hB) (abs_nonneg _)).trans_eq
        (mul_comm _ _)
  have hm := hv.aestronglyMeasurable.mul
    (hh.mul (contMDiff_laplacian_leviCivita g hχ).continuous.aestronglyMeasurable)
  have hi := (hv.abs.const_mul (B * L)).mono' hm
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hb x)
  refine ⟨hi, ?_⟩
  have hbint := integral_mono_ae hi.abs (hv.abs.const_mul (B * L))
    (Eventually.of_forall hb)
  rw [integral_const_mul] at hbint
  exact abs_integral_le_integral_abs.trans hbint

/-- The literal second-order entropy boundary term is integrable and has an
explicit bound using only L1 density control, bounded heat weight and gradient,
and two-sided cutoff Laplacian and gradient bounds. -/
theorem integrable_second_order_cutoff_error_bound
    (g : SmoothRiemannianMetric I M) {χ h v : M → ℝ} {A B G L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hh : AEStronglyMeasurable h (riemannianVolumeMeasure I M g))
    (hhB : ∀ x, |h x| ≤ B)
    (hgradχ : ∀ x, g.inner x (gradientFun g χ x) (gradientFun g χ x) ≤ A ^ 2)
    (hgradh : ∀ x, g.inner x (gradientFun g h x) (gradientFun g h x) ≤ G ^ 2)
    (hΔ : ∀ x, |laplacian (LeviCivita g) g χ x| ≤ L)
    (hv : Integrable v (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => v x * (h x * laplacian (LeviCivita g) g χ x +
      2 * g.inner x (gradientFun g χ x) (gradientFun g h x))) μ ∧
    |∫ x, v x * (h x * laplacian (LeviCivita g) g χ x +
      2 * g.inner x (gradientFun g χ x) (gradientFun g h x)) ∂μ| ≤
      (B * L + 2 * A * G) * ∫ x, |v x| ∂μ := by
  obtain ⟨hi₁, hb₁⟩ := integrable_weight_laplacian_flux_bound g hB hχ hh hhB hΔ hv
  obtain ⟨hi₂, hb₂⟩ := integrable_weight_flux_bound g hA hG hgradχ hgradh hv
  have heq : (fun x => v x * (h x * laplacian (LeviCivita g) g χ x +
      2 * g.inner x (gradientFun g χ x) (gradientFun g h x))) =
      (fun x => v x * (h x * laplacian (LeviCivita g) g χ x) +
        2 * (v x * g.inner x (gradientFun g χ x) (gradientFun g h x))) := by
    funext x
    ring
  rw [heq]
  refine ⟨hi₁.add (hi₂.const_mul 2), ?_⟩
  rw [integral_add hi₁ (hi₂.const_mul 2), integral_const_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-- One common cutoff sequence has uniformly vanishing literal second-order
boundary errors for a family of metrics, weights and signed L1 densities.
The geometric cutoff derivative bounds are explicit hypotheses, not an
asserted construction of a smooth Hessian-controlled exhaustion. -/
theorem tendstoUniformlyOn_second_order_cutoff_error
    {ι : Type*} (g : ι → SmoothRiemannianMetric I M) (J : Set ι)
    (χ : ℕ → M → ℝ) (h v : ι → M → ℝ) {a : ℕ → ℝ} {A B G L C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (ha : ∀ n, 0 ≤ a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hχ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (χ n))
    (hh : ∀ t ∈ J, AEStronglyMeasurable (h t) (riemannianVolumeMeasure I M (g t)))
    (hhB : ∀ t ∈ J, ∀ x, |h t x| ≤ B)
    (hgradχ : ∀ n t, t ∈ J → ∀ x,
      (g t).inner x (gradientFun (g t) (χ n) x) (gradientFun (g t) (χ n) x) ≤
        (A * a n) ^ 2)
    (hgradh : ∀ t ∈ J, ∀ x,
      (g t).inner x (gradientFun (g t) (h t) x) (gradientFun (g t) (h t) x) ≤ G ^ 2)
    (hΔ : ∀ n t, t ∈ J → ∀ x, |laplacian (LeviCivita (g t)) (g t) (χ n) x| ≤ L * a n)
    (hv : ∀ t ∈ J, Integrable (v t) (riemannianVolumeMeasure I M (g t)))
    (hvC : ∀ t ∈ J, (∫ x, |v t x| ∂riemannianVolumeMeasure I M (g t)) ≤ C) :
    TendstoUniformlyOn (fun n t => ∫ x, v t x *
      (h t x * laplacian (LeviCivita (g t)) (g t) (χ n) x +
        2 * (g t).inner x (gradientFun (g t) (χ n) x) (gradientFun (g t) (h t) x))
          ∂riemannianVolumeMeasure I M (g t)) (fun _ => 0) atTop J := by
  have hlim : Tendsto (fun n => (B * L + 2 * A * G) * C * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha0.const_mul ((B * L + 2 * A * G) * C)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [Real.dist_eq, zero_sub, abs_neg]
  have hb := (integrable_second_order_cutoff_error_bound (g t) (mul_nonneg hA (ha n))
    hB hG (hχ n) (hh t ht) (hhB t ht) (hgradχ n t ht)
    (hgradh t ht) (hΔ n t ht) (hv t ht)).2
  apply hb.trans_lt
  have han := ha n
  calc
    (B * (L * a n) + 2 * (A * a n) * G) *
        (∫ x, |v t x| ∂riemannianVolumeMeasure I M (g t)) ≤
        (B * (L * a n) + 2 * (A * a n) * G) * C :=
      mul_le_mul_of_nonneg_left (hvC t ht) (by positivity)
    _ = (B * L + 2 * A * G) * C * a n := by ring
    _ < ε := hn

end RicciFlow.Analysis.Integration.ByParts
