/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

/-! # The divergence of the actual adjoint at finite Fisher clocks -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

/-- Spatial cutoff exhaustion with vanishing Dirichlet energy for this row. -/
def hasRowCutoffs (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∃ χ : ℕ → C^∞⟮I, M; ℝ⟯, (∀ j, HasCompactSupport (χ j)) ∧
    (∀ j x, χ j x ∈ Icc 0 1) ∧ (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) ∧
    Tendsto (fun j => ∫ x, ρ x * g.inner x (gradFun g (χ j) x) (gradFun g (χ j) x) ∂μ)
      atTop (𝓝 0)

/-- The weighted divergence bound for the same density and divided adjoint field. -/
def rowAdjointDivergenceContract (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let f := fun x => (ρ x)⁻¹ * g.inner x (gradFun g ρ x) (gradFun g ρ x)
  ∀ W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    let X := fun x => (ρ x)⁻¹ • W x
    let d := rowAdjointDivergence g ρ W
    let e := fun x => ρ x * ambientGradientSquare g X x
    (∀ x, g.inner x (X x) (X x) ≤ 1) →
    (∀ x, ρ x * d x ^ 2 ≤ 2 * (Module.finrank ℝ E : ℝ) * e x + 2 * f x) ∧
    (Integrable e μ → Integrable f μ →
      Integrable (fun x => ρ x * d x ^ 2) μ ∧
      (∫ x, ρ x * d x ^ 2 ∂μ) ≤
        2 * (Module.finrank ℝ E : ℝ) * (∫ x, e x ∂μ) + 2 * ∫ x, f x ∂μ ∧
      (Integrable ρ μ → hasRowCutoffs g ρ →
        Integrable (fun x => ρ x * d x) μ ∧ (∫ x, ρ x * d x ∂μ) = 0))

open private integral_pairing_bound pointwise_quadratic from
  RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
open private compact_scalar_green from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGradientPair

private lemma split_square {a b d n e f : ℝ} (ha : 0 < a) (hd : d ^ 2 ≤ n * e)
    (hb : b ^ 2 ≤ f) :
    a * (a⁻¹ * (a * d + b)) ^ 2 ≤ 2 * n * (a * e) + 2 * (a⁻¹ * f) := by
  have h := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ha.le)
  have ht := mul_le_mul_of_nonneg_left hd ha.le
  have he : a * (a⁻¹ * (a * d + b)) ^ 2 =
      2 * (a * d ^ 2) + 2 * (a⁻¹ * b ^ 2) - a⁻¹ * (a * d - b) ^ 2 := by
    field_simp
    ring
  rw [he]
  linarith only [h, ht, mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg (a * d - b))]

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M] in
private lemma test_square (g : SmoothRiemannianMetric I M) (x : M) (v u : TangentSpace I x)
    (hv : g.inner x v v ≤ 1) : g.inner x v u ^ 2 ≤ g.inner x u u := by
  have h := pointwise_quadratic g x v u 1 (-(g.inner x v u)) one_pos
  linarith only [h, mul_le_mul_of_nonneg_right hv (sq_nonneg (g.inner x v u))]

omit [SigmaCompactSpace M] in
private lemma density_square (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hr : ∀ x, 0 < ρ x) (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (hu : g.inner x ((ρ x)⁻¹ • W x) ((ρ x)⁻¹ • W x) ≤ 1) :
    ρ x * rowAdjointDivergence g ρ W x ^ 2 ≤ 2 * (Module.finrank ℝ E : ℝ) *
      (ρ x * ambientGradientSquare g (fun y => (ρ y)⁻¹ • W y) x) +
      2 * ((ρ x)⁻¹ * g.inner x (gradFun g ρ x) (gradFun g ρ x)) := by
  let X := smoothSmul (fun y => (ρ y)⁻¹) (ρ.contMDiff.inv₀ (fun y => (hr y).ne')) W
  have he : smoothSmul ρ ρ.contMDiff X = W := by
    apply ContMDiffSection.ext
    intro y
    exact smul_inv_smul₀ (hr y).ne' (W y)
  have hd := divergence_g_smoothSmul g ρ ρ.contMDiff X x
  rw [he, tangentSectionAction_eq_inner_grad_g g ρ X x] at hd
  unfold rowAdjointDivergence
  rw [hd]
  exact split_square (hr x) (divergence_sq_le_covariant_energy g X x)
    (test_square g x (X x) (gradFun g ρ x) hu)

private lemma flux_bound (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hr : ∀ x, 0 < ρ x) (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hu : ∀ x, g.inner x ((ρ x)⁻¹ • W x) ((ρ x)⁻¹ • W x) ≤ 1)
    (hi : Integrable ρ (riemannianVolumeMeasure I M g))
    (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, h x * divergenceG g W x ∂μ) ^ 2 ≤ (∫ x, ρ x ∂μ) *
      ∫ x, ρ x * g.inner x (gradFun g h x) (gradFun g h x) ∂μ := by
  intro μ
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let b := fun x => ρ x * g.inner x (gradFun g h x) (gradFun g h x)
  have hb : Integrable b μ := by
    have hc : Continuous b := ρ.contMDiff.continuous.mul
      (contMDiff_g_inner_of_smooth_sections g (gradG g h) (gradG g h)).continuous
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hh : IsCompact (tsupport h))
    intro x hx
    apply support_gradFun_subset g h
    intro hz
    change gradFun g h x = 0 at hz
    exact hx (by simp only [b, hz, map_zero, mul_zero])
  obtain ⟨hp, _, he⟩ := compact_scalar_green g W h hh
  have hq := integral_pairing_bound ρ b _ hi hb hp
  rw [he, neg_sq] at hq
  apply hq
  intro r x
  let v := (ρ x)⁻¹ • W x
  let u := gradFun g h x
  have hquad := pointwise_quadratic g x v u (ρ x) r (hr x)
  have hm : ρ x * g.inner x v u = g.inner x (W x) u := by
    simp only [v, map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hr x).ne']
  rw [hm] at hquad
  refine hquad.trans (add_le_add_left (add_le_add_left ?_ _) _)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hr x).le (hu x)) (mul_self_nonneg r)

private lemma mean_zero (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hr : ∀ x, 0 < ρ x) (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hu : ∀ x, g.inner x ((ρ x)⁻¹ • W x) ((ρ x)⁻¹ • W x) ≤ 1)
    (hi : Integrable ρ (riemannianVolumeMeasure I M g))
    (hc : hasRowCutoffs g ρ)
    (hd : Integrable (divergenceG g W) (riemannianVolumeMeasure I M g)) :
    (∫ x, divergenceG g W x ∂riemannianVolumeMeasure I M g) = 0 := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨χ, hs, hb, ht, hg⟩ := hc
  have hlim : Tendsto (fun j => ∫ x, χ j x * divergenceG g W x ∂μ) atTop
      (𝓝 (∫ x, divergenceG g W x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖divergenceG g W x‖)
      (fun j => (compact_scalar_green g W _ (hs j)).2.1.aestronglyMeasurable) hd.norm
    · intro j
      filter_upwards [] with x
      rw [norm_mul, Real.norm_eq_abs (χ j x), abs_of_nonneg (hb j x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb j x).2
    · filter_upwards [] with x
      simpa only [one_mul] using (ht x).mul_const (divergenceG g W x)
  have hz := le_of_tendsto_of_tendsto' (hlim.pow 2) (hg.const_mul (∫ x, ρ x ∂μ))
    (fun j => flux_bound g ρ hr W hu hi _ (hs j))
  rw [mul_zero] at hz
  exact sq_eq_zero_iff.mp (hz.antisymm (sq_nonneg _))

/-- Weighted square bound and zero total divergence via the original row cutoffs. -/
theorem row_adjoint_divergence (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hr : ∀ x, 0 < ρ x) : rowAdjointDivergenceContract g ρ := by
  unfold rowAdjointDivergenceContract
  intro μ f W X d e hu
  have hpt := fun x => density_square g ρ hr W x (hu x)
  refine ⟨hpt, ?_⟩
  intro he hf
  let C := 2 * (Module.finrank ℝ E : ℝ)
  have hb : Integrable (fun x => C * e x + 2 * f x) μ :=
    (he.const_mul C).add (hf.const_mul 2)
  have hd : Continuous d :=
    (ρ.contMDiff.continuous.inv₀ (fun x => (hr x).ne')).mul (divergence_g_contMDiff g W).continuous
  have hs : Integrable (fun x => ρ x * d x ^ 2) μ := by
    apply hb.mono' (ρ.contMDiff.continuous.mul (hd.pow 2)).aestronglyMeasurable
    filter_upwards [] with x
    change ‖ρ x * d x ^ 2‖ ≤ C * e x + 2 * f x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr x).le (sq_nonneg _))]
    exact hpt x
  refine ⟨hs, ?_, ?_⟩
  · have h := integral_mono hs hb hpt
    rw [integral_add (he.const_mul C) (hf.const_mul 2), integral_const_mul,
      integral_const_mul] at h
    exact h
  intro hi hc
  have hd1 : Integrable (fun x => ρ x * d x) μ := by
    apply (hi.add hs).mono' (ρ.contMDiff.continuous.mul hd).aestronglyMeasurable
    filter_upwards [] with x
    change ‖ρ x * d x‖ ≤ ρ x + ρ x * d x ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hr x)]
    have hh : |d x| ≤ 1 + d x ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (d x - 1), sq_nonneg (d x + 1)]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hh (hr x).le
  have hdiv : (fun x => ρ x * d x) = divergenceG g W := by
    funext x
    exact mul_inv_cancel_left₀ (hr x).ne' _
  refine ⟨hd1, ?_⟩
  rw [hdiv] at hd1 ⊢
  exact mean_zero g ρ hr W hu hi hc hd1

end DifferentialGeometry.PDE.RicciFlow
end
