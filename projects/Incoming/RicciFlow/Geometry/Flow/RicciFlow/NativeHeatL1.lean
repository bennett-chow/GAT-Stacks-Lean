/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatRowLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Source integration for completed probabilities -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Physical evaluation at a completed target, for an actual source function. -/
def nativeRowEval (μ : Measure U) {X : Type*} (k : X → Lp ℝ 2 μ) (f : U → ℝ) (z : X) : ℝ :=
  ∫ x, k z x * f x ∂μ

/-- Every integrable datum gives a bounded continuous evaluation and the same
source approximation works simultaneously at all completed points. -/
def nativeHeatL1Contract (μ : Measure U) {G X : Type*} [MetricSpace X] (i : G → X) : Prop :=
  ∀ (K q : ℝ) (P : G → (U →ᵇ ℝ) → ℝ) (k : X → Lp ℝ 2 μ), 0 ≤ K →
    nativeHeatRowFamily μ i K q P k →
    ∀ f : U → ℝ, Integrable f μ →
      Continuous (nativeRowEval μ k f) ∧
      (∀ z, Integrable (fun x => k z x * f x) μ ∧
        |nativeRowEval μ k f z| ≤ K * ∫ x, |f x| ∂μ) ∧
      ∀ g : U → ℝ, Integrable g μ → ∀ z,
        |nativeRowEval μ k f z - nativeRowEval μ k g z| ≤ K * ∫ x, |f x - g x| ∂μ

variable {μ : Measure U} {X : Type*}

omit [TopologicalSpace U] [BorelSpace U] in
private lemma eval_bound {K : ℝ} {k : X → Lp ℝ 2 μ}
    (h : ∀ z, ∀ᵐ x ∂μ, 0 ≤ k z x ∧ k z x ≤ K)
    {f : U → ℝ} (hf : Integrable f μ) (z : X) :
    Integrable (fun x => k z x * f x) μ ∧
      |nativeRowEval μ k f z| ≤ K * ∫ x, |f x| ∂μ := by
  have hk : ∀ᵐ x ∂μ, ‖k z x‖ ≤ K := (h z).mono fun x hx =>
    (abs_of_nonneg hx.1).trans_le hx.2
  refine ⟨hf.bdd_mul (Lp.aestronglyMeasurable _) hk, ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun x => k z x * f x) (hf.abs.const_mul K) (by
    filter_upwards [hk] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))

omit [TopologicalSpace U] [BorelSpace U] in
private lemma eval_error {K : ℝ} {k : X → Lp ℝ 2 μ}
    (h : ∀ z, ∀ᵐ x ∂μ, 0 ≤ k z x ∧ k z x ≤ K)
    {f g : U → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (z : X) :
    |nativeRowEval μ k f z - nativeRowEval μ k g z| ≤ K * ∫ x, |f x - g x| ∂μ := by
  unfold nativeRowEval
  rw [← integral_sub (eval_bound h hf z).1 (eval_bound h hg z).1]
  simp_rw [← mul_sub]
  exact (eval_bound h (hf.sub hg) z).2

omit [TopologicalSpace U] [BorelSpace U] in
private lemma mass_error [IsFiniteMeasure μ] (k : X → Lp ℝ 2 μ) (z : X)
    (hp : ∀ᵐ x ∂μ, 0 ≤ k z x) (hm : (∫ x, k z x ∂μ) = 1)
    {f g : U → ℝ} (hf : Integrable (fun x => k z x * f x) μ)
    (hg : Integrable (fun x => k z x * g x) μ) {d : ℝ} (hd : ∀ x, |f x - g x| ≤ d) :
    |nativeRowEval μ k f z - nativeRowEval μ k g z| ≤ d := by
  have hi : Integrable (k z) μ := (Lp.memLp _).integrable (by norm_num)
  unfold nativeRowEval
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const d) ?_).trans_eq ?_
  · filter_upwards [hp] with x hx
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (hd x) hx
  rw [integral_mul_const, hm, one_mul]

variable [NormalSpace U]

private lemma approx_test [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {f : U → ℝ} (hf : Integrable f μ) {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ g : U →ᵇ ℝ, Integrable g μ ∧ A * (∫ x, |f x - g x| ∂μ) < ε := by
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
  have hp : 0 < A + 1 := by positivity
  obtain ⟨g, hg⟩ := hd.exists_dist_lt (hf.toL1 f) (div_pos he hp)
  have heq : (∫ x, |f x - g x| ∂μ) =
      dist (hf.toL1 f) (BoundedContinuousFunction.toLp 1 μ ℝ g) := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toL1, BoundedContinuousFunction.coeFn_toLp 1 μ ℝ g]
      with x hx hy
    rw [Real.dist_eq, hx, hy]
  refine ⟨g, (integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    (ae_of_all _ g.norm_coe_le_norm), ?_⟩
  rw [heq]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    dist_nonneg).trans_lt ((lt_div_iff₀' hp).mp hg)

/-- The supremum error is controlled by the original physical L¹ error. -/
theorem native_heat_l1 (μ : Measure U) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {G X : Type*} [MetricSpace X] (i : G → X) : nativeHeatL1Contract μ i := by
  intro K q P k hk h f hf
  have he (z) := (h.1 z).1
  refine ⟨?_, eval_bound he hf, fun _ hg => eval_error he hf hg⟩
  apply continuous_of_uniform_approx_of_continuous
  intro V hv
  obtain ⟨ε, he', hb⟩ := Metric.mem_uniformity_dist.mp hv
  obtain ⟨g, hg, hsmall⟩ := approx_test hf hk he'
  refine ⟨nativeRowEval μ k g, (h.2.1 g).1, fun z => hb ?_⟩
  rw [Real.dist_eq]
  exact (eval_error he hf hg z).trans_lt hsmall

end DifferentialGeometry.PDE.RicciFlow
end
