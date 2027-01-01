/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.SupportedLimit
import RicciFlow.Geometry.Operator.Gradient.Support
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Smooth multiplication of one common-support strong approximation

The same sequence and compact support give convergence of the actual gradient
errors after multiplication by a fixed smooth function. Bounds are required only
on that compact support and are derived from smoothness. No second approximation
sequence, normalization or bound on the total mass is introduced.
-/
set_option autoImplicit false
noncomputable section
open Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth multiplication preserves strong convergence of actual gradients for
one uniformly convergent sequence with common compact support. -/
theorem integral_gradient_error_mul_tendsto_zero
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    {v : ℕ → M → ℝ} {u w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hvc : ∀ j, Continuous (v j)) (huc : Continuous u)
    (hvs : ∀ j, tsupport (v j) ⊆ K) (hus : tsupport u ⊆ K)
    (hvd : ∀ j, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (v j) x)
    (hud : ∀ᵐ x ∂riemannianVolumeMeasure I M g, MDifferentiableAt I 𝓘(ℝ, ℝ) u x)
    (hlim : TendstoUniformly v u atTop)
    (hei : ∀ j, Integrable (fun x => g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)) (riemannianVolumeMeasure I M g))
    (hel : Tendsto (fun j => ∫ x, g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0)) :
    (∀ j, Integrable (fun x => g.inner x
      (gradientFun g (fun y => w y * v j y) x - gradientFun g (fun y => w y * u y) x)
      (gradientFun g (fun y => w y * v j y) x - gradientFun g (fun y => w y * u y) x))
      (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun j => ∫ x, g.inner x
      (gradientFun g (fun y => w y * v j y) x - gradientFun g (fun y => w y * u y) x)
      (gradientFun g (fun y => w y * v j y) x - gradientFun g (fun y => w y * u y) x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let q : ℕ → M → ℝ := fun j x => v j x - u x
  let e : ℕ → M → ℝ := fun j x => g.inner x
    (gradientFun g (v j) x - gradientFun g u x)
    (gradientFun g (v j) x - gradientFun g u x)
  let a : ℕ → M → ℝ := fun j x => w x ^ 2 * e j x
  let b : ℕ → M → ℝ := fun j x =>
    g.inner x (gradientFun g w x) (gradientFun g w x) * q j x ^ 2
  let p : ℕ → M → ℝ := fun j x => g.inner x
    (gradientFun g (fun y => w y * v j y) x - gradientFun g (fun y => w y * u y) x)
    (gradientFun g (fun y => w y * v j y) x - gradientFun g (fun y => w y * u y) x)
  have hq0 (j : ℕ) (x : M) (hx : x ∉ K) : q j x = 0 := by
    dsimp only [q]
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hvs j h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hus h)), sub_self]
  have he0 (j : ℕ) (x : M) (hx : x ∉ K) : e j x = 0 := by
    dsimp only [e]
    rw [gradientFun_eq_zero_of_notMem_tsupport g (fun h => hx (hvs j h)),
      gradientFun_eq_zero_of_notMem_tsupport g (fun h => hx (hus h)), sub_self, map_zero]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.continuous.pow 2).continuousOn
  obtain ⟨hai, hal⟩ := Integration.Integral.integral_weight_mul_tendsto_zero_of_common_support
    (μ := μ) (f := e) (w := fun x => w x ^ 2) (hw.continuous.pow 2).aestronglyMeasurable hC hei
    (fun j => Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
    (fun j => Eventually.of_forall fun x => he0 j x) hel
  have hqc (j : ℕ) : Continuous (q j) := (hvc j).sub huc
  have hql : TendstoUniformly q (fun _ => 0) atTop := by
    rw [Metric.tendstoUniformly_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with j hj x
    simpa only [q, dist_zero_left, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using hj x
  have hwi : IntegrableOn (fun x => g.inner x (gradientFun g w x) (gradientFun g w x)) K μ :=
    (normGradSqFun_continuous g hw).continuousOn.integrableOn_compact hK
  obtain ⟨hbiK, hblK⟩ := Integration.Integral.integral_weight_mul_sq_tendsto_zero_of_uniform
    hwi (fun j => (hqc j).aestronglyMeasurable)
    (fun j => by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hqc j).continuousOn
      exact ⟨B, (ae_restrict_mem hK.measurableSet).mono (fun x hx => hB x hx)⟩) hql
  have hb0 (j : ℕ) (x : M) (hx : x ∉ K) : b j x = 0 := by
    simp only [b, hq0 j x hx, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hbi (j : ℕ) : Integrable (b j) μ :=
    (show IntegrableOn (b j) K μ from hbiK j).integrable_of_forall_notMem_eq_zero (hb0 j)
  have hbl : Tendsto (fun j => ∫ x, b j x ∂μ) atTop (𝓝 0) :=
    hblK.congr' (Eventually.of_forall fun j =>
      setIntegral_eq_integral_of_forall_compl_eq_zero (hb0 j))
  have hpm (j : ℕ) : AEStronglyMeasurable (p j) μ := by
    let V : M → ℝ := fun y => w y * v j y
    let U : M → ℝ := fun y => w y * u y
    have h := ((((measurable_inner_gradientFun g V V).aestronglyMeasurable (μ := μ)).sub
      (measurable_inner_gradientFun g U V).aestronglyMeasurable).sub
      ((measurable_inner_gradientFun g V U).aestronglyMeasurable.sub
      (measurable_inner_gradientFun g U U).aestronglyMeasurable))
    change AEStronglyMeasurable (fun x =>
      g.inner x (gradientFun g V x) (gradientFun g V x) -
      g.inner x (gradientFun g U x) (gradientFun g V x) -
      (g.inner x (gradientFun g V x) (gradientFun g U x) -
      g.inner x (gradientFun g U x) (gradientFun g U x))) μ at h
    simpa only [p, V, U, map_sub, sub_apply] using h
  have hp0 (j : ℕ) (x : M) : 0 ≤ p j x := metric_inner_self_nonneg g x _
  have hpb (j : ℕ) : ∀ᵐ x ∂μ, p j x ≤ 2 * (a j x + b j x) := by
    filter_upwards [hvd j, hud] with x hxv hxu
    have hprod : gradientFun g (fun y => w y * v j y) x -
        gradientFun g (fun y => w y * u y) x =
        w x • (gradientFun g (v j) x - gradientFun g u x) + q j x • gradientFun g w x := by
      rw [gradientFun_mul g (hw.mdifferentiable (by simp) x) hxv,
        gradientFun_mul g (hw.mdifferentiable (by simp) x) hxu]
      dsimp only [q]
      module
    let X := w x • (gradientFun g (v j) x - gradientFun g u x)
    let Y := q j x • gradientFun g w x
    have hpos := metric_inner_self_nonneg g x (X - Y)
    have hx : g.inner x X X = a j x := by
      dsimp only [X, a, e]
      exact SmoothRiemannianMetric.metric_inner_smul_self g x (w x) _
    have hy : g.inner x Y Y = b j x := by
      dsimp only [Y, b]
      rw [SmoothRiemannianMetric.metric_inner_smul_self]
      ring
    change g.inner x _ _ ≤ _
    rw [hprod]
    change g.inner x (X + Y) (X + Y) ≤ _
    simp only [map_sub, sub_apply] at hpos
    simp only [map_add, add_apply]
    rw [hx, hy] at hpos ⊢
    linarith only [hpos]
  have hpi (j : ℕ) : Integrable (p j) μ :=
    (((hai j).add (hbi j)).const_mul 2).mono' (hpm j) (by
      filter_upwards [hpb j] with x hx
      change ‖p j x‖ ≤ 2 * (a j x + b j x)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hp0 j x)] using hx)
  refine ⟨hpi, ?_⟩
  have hbound (j : ℕ) : (∫ x, p j x ∂μ) ≤ 2 * ((∫ x, a j x ∂μ) + (∫ x, b j x ∂μ)) := by
    apply (integral_mono_ae (hpi j) (((hai j).add (hbi j)).const_mul 2) (hpb j)).trans_eq
    rw [integral_const_mul]
    congr 1
    exact integral_add (hai j) (hbi j)
  apply squeeze_zero (fun j => integral_nonneg (hp0 j)) hbound
  simpa only [add_zero, mul_zero] using (hal.add hbl).const_mul 2

end RicciFlow.Analysis.Sobolev
