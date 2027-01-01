/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePointedLimit

/-! # Weighted cutoff passage for pointed variance -/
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

/-- Smooth approximations are controlled only on the support of each
cutoff. The energy cost of cutting off is measured in the source volume. -/
def nativeSlopeCore (g : SmoothRiemannianMetric I M) (f τ : M → ℝ) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  Integrable τ μ ∧ (∀ᵐ x ∂μ, 0 ≤ τ x) ∧
    ∃ χ : ℕ → C^∞⟮I, M; ℝ⟯,
      (∀ j, HasCompactSupport (χ j) ∧ ∀ x, χ j x ∈ Icc 0 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1)) ∧
      Tendsto (fun j => ∫ x, normGradSqFun g (χ j) x ∂μ) atTop (𝓝 0) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (B : ℝ) (v : ℕ → C^∞⟮I, M; ℝ⟯), 0 ≤ B ∧
        (∀ᵐ x ∂μ, Tendsto (fun j => v j x) atTop (𝓝 (f x))) ∧
        ∀ j, ∀ᵐ x ∂μ, x ∈ tsupport (χ j) →
          |v j x| ≤ B ∧ normGradSqFun g (v j) x ≤ (1 + ε) ^ 2 * τ x

/-- A finite cap is only used after the gap and the row have been fixed. -/
def nativeCutoffVarianceContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ν : Measure M) (K q : ℝ), IsFiniteMeasure ν → ν ≤ ENNReal.ofReal K • μ →
    (∀ h : C^∞⟮I, M; ℝ⟯, HasCompactSupport h →
      ((∫ x, h x ^ 2 ∂ν) - (∫ x, h x ∂ν) ^ 2) / (2 * q) ≤ ∫ x, normGradSqFun g h x ∂ν) →
    ∀ f τ, nativeSlopeCore g f τ →
      ((∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * q) ≤ ∫ x, τ x ∂ν

open DifferentialGeometry.Analysis
open private cutoff_integrable from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher

local notation "Sc" => C^∞⟮I, M; ℝ⟯

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma young_product (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x) {ε : ℝ} (he : 0 < ε) :
    g.inner x (a + b) (a + b) ≤
      (1 + ε) * g.inner x a a + (1 + ε⁻¹) * g.inner x b b := by
  have h := metric_inner_self_nonneg g x (ε • a - b)
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, g.symm x b a] at h
  simp only [map_add, add_apply, g.symm x b a]
  field_simp
  linarith only [h]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma cutoff_product (g : SmoothRiemannianMetric I M) (χ v : Sc) (x : M)
    {ε B t : ℝ} (he : 0 < ε) (hb : 0 ≤ B) (ht : 0 ≤ t) (hc : χ x ∈ Icc 0 1)
    (hv : x ∈ tsupport χ → |v x| ≤ B ∧ normGradSqFun g v x ≤ (1 + ε) ^ 2 * t) :
    |(χ * v) x| ≤ B ∧ normGradSqFun g (χ * v) x ≤
      (1 + ε) ^ 3 * t + ((1 + ε⁻¹) * B ^ 2) * normGradSqFun g χ x := by
  by_cases hx : x ∈ tsupport χ
  · obtain ⟨hB, hE⟩ := hv hx
    constructor
    · change |χ x * v x| ≤ B
      rw [abs_mul, abs_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hB
    change normGradSqFun g (fun y => χ y * v y) x ≤ _
    rw [normGradSqFun_def, Sobolev.EquivalenceReverse.gradFun_mul_pointwise g
      (χ.contMDiff.mdifferentiable (by simp) x) (v.contMDiff.mdifferentiable (by simp) x)]
    refine (young_product g x _ _ he).trans (add_le_add ?_ ?_)
    · have hχ : χ x ^ 2 ≤ 1 := by nlinarith only [hc.1, hc.2]
      have h := (mul_le_of_le_one_left (normGradSqFun_nonneg g v x) hχ).trans hE
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [show (1 + ε) ^ 3 * t = (1 + ε) * ((1 + ε) ^ 2 * t) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [sq, mul_assoc, normGradSqFun_def] using h
    have h := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at h
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [mul_assoc (1 + ε⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sq, mul_assoc, normGradSqFun_def] using
      mul_le_mul_of_nonneg_right h (normGradSqFun_nonneg g χ x)
  have hz := notMem_tsupport_iff_eventuallyEq.mp hx
  have hz' : (⇑(χ * v)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hz] with y hy
    exact (congrArg (· * v y) hy).trans (zero_mul _)
  rw [hz'.self_of_nhds, abs_zero, normGradSqFun_def]
  have hz'' : ((χ : M → ℝ) * v) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hz'
  rw [gradFun_eq_zero_of_eventuallyEq_zero g hz'']
  have h := normGradSqFun_nonneg g χ x
  rw [map_zero]
  exact ⟨hb, by positivity⟩

private lemma energy_under_cap (g : SmoothRiemannianMetric I M)
    (ν : Measure M) {K : ℝ} (hc : ν ≤ ENNReal.ofReal K • riemannianVolumeMeasure I M g)
    (h : Sc) (hh : HasCompactSupport h) :
    Integrable (normGradSqFun g h) ν ∧
    (∫ x, normGradSqFun g h x ∂ν) ≤
      (ENNReal.ofReal K).toReal * ∫ x, normGradSqFun g h x ∂riemannianVolumeMeasure I M g := by
  have hi : Integrable (normGradSqFun g h) (riemannianVolumeMeasure I M g) :=
    cutoff_integrable g h hh
  have hj := hi.smul_measure (ENNReal.ofReal_ne_top (r := K))
  refine ⟨hj.mono_measure hc, ?_⟩
  rw [← smul_eq_mul, ← integral_smul_measure]
  exact integral_mono_measure hc (ae_of_all _ (normGradSqFun_nonneg g h)) hj

private lemma cut_variance_limit (g : SmoothRiemannianMetric I M) (ν : Measure M)
    [IsFiniteMeasure ν] {K q : ℝ} (hc : ν ≤ ENNReal.ofReal K • riemannianVolumeMeasure I M g)
    (hp : ∀ h : Sc, HasCompactSupport h →
      ((∫ x, h x ^ 2 ∂ν) - (∫ x, h x ∂ν) ^ 2) / (2 * q) ≤ ∫ x, normGradSqFun g h x ∂ν)
    (f τ : M → ℝ) (hi : Integrable τ ν) (h : ℕ → Sc) (hs : ∀ j, HasCompactSupport (h j))
    (ht : ∀ᵐ x ∂ν, Tendsto (fun j => h j x) atTop (𝓝 (f x))) (B L C : ℝ)
    (d : ℕ → M → ℝ) (hd : ∀ j, Integrable (d j) ν)
    (he : Tendsto (fun j => ∫ x, d j x ∂ν) atTop (𝓝 0))
    (ha : ∀ j, ∀ᵐ x ∂ν, |h j x| ≤ B ∧ normGradSqFun g (h j) x ≤ L * τ x + C * d j x) :
    ((∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * q) ≤ L * ∫ x, τ x ∂ν := by
  have ht₁ : Tendsto (fun j => ∫ x, h j x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (h j).contMDiff.continuous.aestronglyMeasurable) (integrable_const _)
      (fun j => (ha j).mono fun _ hx => hx.1) ht
  have ht₂ : Tendsto (fun j => ∫ x, h j x ^ 2 ∂ν) atTop (𝓝 (∫ x, f x ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun j => ((h j).contMDiff.continuous.pow 2).aestronglyMeasurable) (integrable_const _)
    · intro j
      filter_upwards [ha j] with x hx
      change ‖h j x ^ 2‖ ≤ B ^ 2
      rw [norm_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx.1 2
    exact ht.mono fun _ hx => hx.pow 2
  have hu : Tendsto (fun j => L * (∫ x, τ x ∂ν) + C * ∫ x, d j x ∂ν) atTop
      (𝓝 (L * ∫ x, τ x ∂ν)) := by
    simpa only [mul_zero, add_zero] using (he.const_mul C).const_add (L * ∫ x, τ x ∂ν)
  apply le_of_tendsto_of_tendsto ((ht₂.sub (ht₁.pow 2)).div_const (2 * q)) hu
  filter_upwards [] with j
  refine (hp (h j) (hs j)).trans ?_
  have h' := integral_mono_ae (energy_under_cap g ν hc (h j) (hs j)).1
    ((hi.const_mul L).add ((hd j).const_mul C)) ((ha j).mono fun _ hx => hx.2)
  simp only [Pi.add_apply] at h'
  simpa only [integral_add (hi.const_mul L) ((hd j).const_mul C), integral_const_mul] using h'

/-- Remove the cutoffs separately for each fixed slope error and
density cap. Only then let the slope error tend to zero. -/
theorem native_cutoff_variance (g : SmoothRiemannianMetric I M) :
    nativeCutoffVarianceContract g := by
  unfold nativeCutoffVarianceContract
  intro μ ν K q hν hc hp f τ h
  obtain ⟨hi, hn, χ, hχ, hlim, heng, hv⟩ := h
  have hd : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hc
  have hi' := (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure hc
  let d := fun j => normGradSqFun g (χ j)
  have ha (j : ℕ) := energy_under_cap g ν hc (χ j) (hχ j).1
  have hcost : Tendsto (fun j => ∫ x, d j x ∂ν) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => integral_nonneg (normGradSqFun_nonneg g (χ j)))
      (fun j => (ha j).2) ?_
    simpa only [mul_zero] using heng.const_mul (ENNReal.ofReal K).toReal
  have ht : Tendsto (fun ε : ℝ => (1 + ε) ^ 3 * ∫ x, τ x ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, τ x ∂ν)) := by
    have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero, one_pow, one_mul] using
      ((hz.const_add 1).pow 3).mul_const (∫ x, τ x ∂ν)
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε he
  obtain ⟨B, v, hB, ht', hh⟩ := hv ε he
  let r := fun j => χ j * v j
  refine cut_variance_limit g ν hc hp f τ hi' r (fun j => (hχ j).1.mul_right) ?_
    B ((1 + ε) ^ 3) ((1 + ε⁻¹) * B ^ 2) d (fun j => (ha j).1) hcost ?_
  · apply Eventually.filter_mono hd.ae_le
    filter_upwards [hlim, ht'] with x hx hy
    simpa only [one_mul] using! hx.mul hy
  intro j
  apply Eventually.filter_mono hd.ae_le
  filter_upwards [hh j, hn] with x hx hy
  exact cutoff_product g (χ j) (v j) x he.1 hB hy ((hχ j).2 x) hx

end DifferentialGeometry.PDE.RicciFlow
end
