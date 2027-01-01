/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSolitonAction

/-! # The physical entropy rate under spatial exhaustion -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Forward physical time rate of the compact entropy, including volume variation. -/
def nativeEntropyRate (g : SmoothRiemannianMetric I M) (ρ χ : Sc) (x : M) : ℝ :=
  χ x ^ 2 * (metricScalarAt g x * ρ x - Real.log (ρ x) * ΔG g ρ x)

/-- The estimate uses only the unweighted cutoff energy and the Fisher integral.
The constant can be fixed before the metric and row vary on a proper interval. -/
def nativeEntropyRateContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ρ : Sc) (C : ℝ), (∀ x, 0 < ρ x) → 0 ≤ C → (∀ x, ρ x * Real.log (ρ x) ^ 2 ≤ C) →
    let F := rowFisherDensity g ρ
    let G := fun x => F x + ρ x * metricScalarAt g x
    Integrable F μ → Integrable G μ →
    ∀ (χ : ℕ → Sc) (a : ℕ → ℝ), (∀ j, HasCompactSupport (χ j)) →
    (∀ j x, χ j x ∈ Icc 0 1) → (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) →
    Tendsto a atTop (𝓝 0) →
    (∀ j, (∫ x, normGradSqFun g (χ j) x ∂μ) ≤ a j) →
    (∀ j, Integrable (nativeEntropyRate g ρ (χ j)) μ) →
    let R := fun j => ∫ x, nativeEntropyRate g ρ (χ j) x ∂μ
    Tendsto R atTop (𝓝 (∫ x, G x ∂μ)) ∧
      ∀ j, |R j| ≤ (∫ x, |G x| ∂μ) + (∫ x, F x ∂μ) + C * a j

open DifferentialGeometry.Analysis
open private integral_pairing_bound pointwise_quadratic from
  RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair
open private cutoff_integrable fisher_spatial from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma rate_quadratic (g : SmoothRiemannianMetric I M)
    (ρ χ : C^∞⟮I, M; ℝ⟯) (hr : ∀ x, 0 < ρ x)
    (hl : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (ρ y)))
    (x : M) (C : ℝ) (hC : ρ x * Real.log (ρ x) ^ 2 ≤ C) (r : ℝ) :
    0 ≤ χ x ^ 2 * rowFisherDensity g ρ x * (r * r) +
      (g.inner x (gradFun g ρ x)
        (gradFun g (fun y => χ y * χ y * Real.log (ρ y)) x) -
        χ x ^ 2 * rowFisherDensity g ρ x) * (2 * r) +
      4 * C * g.inner x (gradFun g χ x) (gradFun g χ x) := by
  have hχ := χ.contMDiff.mdifferentiable (by simp) x
  have hχ2 : MDifferentiableAt I 𝓘(ℝ) (fun y => χ y * χ y) x := hχ.mul hχ
  have hlog := Real.hasDerivAt_log (hr x).ne'
  have he : gradFun g (fun y => Real.log (ρ y)) x = (ρ x)⁻¹ • gradFun g ρ x := by
    rw [gradFun_comp g hlog.differentiableAt (ρ.contMDiff.mdifferentiable (by simp) x),
      hlog.deriv]
  rw [Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hχ2
    (hl.mdifferentiable (by simp) x), he,
    Sobolev.EquivalenceReverse.gradFun_mul_pointwise g hχ hχ]
  let u := gradFun g ρ x
  let v := gradFun g χ x
  have hq := pointwise_quadratic g x (χ x • u) ((2 * ρ x * Real.log (ρ x)) • v)
    (ρ x)⁻¹ r (inv_pos.mpr (hr x))
  have hm := mul_le_mul_of_nonneg_right hC (metric_inner_self_nonneg g x v)
  simp only [map_smul, smul_apply, smul_eq_mul, u, v] at hq hm
  simp only [map_add, map_smul, smul_eq_mul, rowFisherDensity]
  have hrx := hr x
  field_simp at hq ⊢
  linarith only [hq, mul_le_mul_of_nonneg_left hm hrx.le]

private lemma flux_bound (g : SmoothRiemannianMetric I M) (ρ χ : Sc)
    (hr : ∀ x, 0 < ρ x) (hs : HasCompactSupport χ) (hu : ∀ x, χ x ∈ Icc 0 1)
    {C a : ℝ} (hC : 0 ≤ C) (hlb : ∀ x, ρ x * Real.log (ρ x) ^ 2 ≤ C) :
    let μ := riemannianVolumeMeasure I M g
    let F := rowFisherDensity g ρ
    let G := fun x => F x + ρ x * metricScalarAt g x
    let D := nativeEntropyRate g ρ χ
    let Y := fun x => χ x ^ 2 * G x
    Integrable F μ → Integrable D μ → Integrable Y μ →
    (∫ x, normGradSqFun g χ x ∂μ) ≤ a →
    ((∫ x, D x ∂μ) - ∫ x, Y x ∂μ) ^ 2 ≤ (∫ x, F x ∂μ) * (4 * C * a) := by
  intro μ F G D Y hF hi hy ha
  have hl : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.log (ρ y)) :=
    fun y => (Real.contDiffAt_log.mpr (hr y).ne').contMDiffAt.comp y (ρ.contMDiff y)
  let h : C^∞⟮I, M; ℝ⟯ := ⟨fun x => χ x * χ x * Real.log (ρ x),
    (χ.contMDiff.mul χ.contMDiff).mul hl⟩
  have hh : HasCompactSupport h := (hs.mul_right (f' := (χ : M → ℝ))).mul_right
  let p := fun x => g.inner x (gradFun g ρ x) (gradFun g h x)
  let b := fun x => h x * ΔG g ρ x
  let e := fun x => g.inner x (gradFun g χ x) (gradFun g χ x)
  obtain ⟨hp, hb, hg⟩ : Integrable p μ ∧ Integrable b μ ∧
      (∫ x, p x ∂μ) = -(∫ x, b x ∂μ) := compact_scalar_green g (gradG g ρ) h hh
  have he : Integrable e μ := cutoff_integrable g χ hs
  let L := fun x => χ x ^ 2 * F x
  obtain ⟨_, hn, hhL⟩ := fisher_spatial g ρ hr (fun _ => χ) (fun _ => hs)
  have hL : Integrable L μ := hhL 0
  have hq := integral_pairing_bound L (fun x => 4 * C * e x) (fun x => p x - L x)
    hL (he.const_mul _) (hp.sub hL) (fun r x => rate_quadratic g ρ χ hr hl x C (hlb x) r)
  have hsub : (fun x => D x - Y x) = (fun x => -b x - L x) := by
    funext x
    change χ x ^ 2 * (metricScalarAt g x * ρ x - Real.log (ρ x) * ΔG g ρ x) -
      χ x ^ 2 * (F x + ρ x * metricScalarAt g x) =
      -(χ x * χ x * Real.log (ρ x) * ΔG g ρ x) - χ x ^ 2 * F x
    ring
  rw [integral_sub hp hL, hg, integral_const_mul] at hq
  have hb' : Integrable (fun x => -b x) μ := hb.neg
  rw [← integral_sub hi hy, hsub, integral_sub hb' hL, integral_neg]
  apply hq.trans
  apply mul_le_mul _ (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_nonneg (by positivity) (integral_nonneg (fun x => metric_inner_self_nonneg g x _)))
    (integral_nonneg hn)
  apply integral_mono hL hF
  intro x
  exact mul_le_of_le_one_left (hn x) (by nlinarith [(hu x).1, (hu x).2])

/-- Compact rates converge to the signed scalar plus Fisher integral. -/
theorem native_entropy_rate (g : SmoothRiemannianMetric I M) :
    nativeEntropyRateContract g := by
  unfold nativeEntropyRateContract
  intro μ ρ C hr hC hl F G hF hG χ a hs hu ht ha he hd R
  let Y := fun j x => χ j x ^ 2 * G x
  let J := fun j => ∫ x, Y j x ∂μ
  let A := ∫ x, F x ∂μ
  have hb (j x) : ‖Y j x‖ ≤ |G x| := by
    rw [Real.norm_eq_abs, show Y j x = χ j x ^ 2 * G x from rfl, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [(hu j x).1, (hu j x).2])
  have hm (j) : AEStronglyMeasurable (Y j) μ :=
    ((χ j).contMDiff.continuous.pow 2).aestronglyMeasurable.mul hG.aestronglyMeasurable
  have hi (j) : Integrable (Y j) μ := hG.abs.mono' (hm j) (ae_of_all _ (hb j))
  have hq (j) : (R j - J j) ^ 2 ≤ A * (4 * C * a j) :=
    flux_bound g ρ (χ j) hr (hs j) (hu j) hC hl hF (hd j) (hi j) (he j)
  constructor
  · have hlim : Tendsto J atTop (𝓝 (∫ x, G x ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence _ hm hG.abs
        (fun j => ae_of_all _ (hb j))
      filter_upwards [] with x
      simpa only [Y, one_pow, one_mul] using ((ht x).pow 2).mul_const (G x)
    have hzero : Tendsto (fun j => (R j - J j) ^ 2) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => sq_nonneg _) hq
      simpa only [mul_zero] using (ha.const_mul (4 * C)).const_mul A
    have hz : Tendsto (fun j => R j - J j) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hzero.sqrt
    simpa only [sub_add_cancel, zero_add] using hz.add hlim
  · intro j
    have hmj : |J j| ≤ ∫ x, |G x| ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hG.abs (ae_of_all _ (hb j))
    have hj : |R j - J j| ≤ A + C * a j := by
      nlinarith only [hq j, sq_abs (R j - J j), sq_nonneg (A - C * a j),
        integral_nonneg (μ := μ) (f := F) (fisher_spatial g ρ hr χ hs).2.1,
        mul_nonneg hC ((integral_nonneg (fun x => metric_inner_self_nonneg g x _)).trans
          (he j)), abs_nonneg (R j - J j)]
    change |R j| ≤ (∫ x, |G x| ∂μ) + A + C * a j
    linarith only [hj, hmj, abs_sub_abs_le_abs_sub (R j) (J j)]

end DifferentialGeometry.PDE.RicciFlow
end
