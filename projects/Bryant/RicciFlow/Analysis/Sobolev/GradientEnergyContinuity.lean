/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.SqrtProduct
import RicciFlow.Analysis.Integration.Integral.SupportedLimit
import RicciFlow.Geometry.Operator.Gradient.Support
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.MeasureTheory.Integral.Bochner.Set
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.Integration.Measure.GradientPairing
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Continuity of actual weighted gradient energy

Strong convergence of the actual metric gradients implies convergence of their
weighted energies. Integrability is part of the conclusion. All pairings use
the same smooth metric and its Riemannian volume; no ambient compactness or
completeness is required.
-/
set_option autoImplicit false
noncomputable section
open Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth compactly supported function has integrable actual gradient energy
against every continuous weight; no ambient volume bound is needed. -/
theorem integrable_weighted_gradient_energy_of_smooth_compactSupport
    (g : SmoothRiemannianMetric I M) {v w : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hvc : HasCompactSupport v) (hw : Continuous w) :
    Integrable (fun x => w x * g.inner x (gradientFun g v x) (gradientFun g v x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hs : HasCompactSupport (fun x => g.inner x (gradientFun g v x) (gradientFun g v x)) :=
    hvc.of_isClosed_subset (isClosed_tsupport _)
      (RicciFlow.Geometry.Operator.tsupport_inner_gradientFun_self_subset g v)
  exact (hw.mul (normGradSqFun_continuous g hv)).integrable_of_hasCompactSupport hs.mul_left

/-- Finite energy of one comparison function and its actual gradient error imply
finite energy of the limit function, for the same nonnegative measurable weight. -/
theorem integrable_weighted_gradient_energy_of_integrable_error
    (g : SmoothRiemannianMetric I M) {u v w : M → ℝ}
    (hw : AEStronglyMeasurable w (riemannianVolumeMeasure I M g))
    (hw0 : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ w x)
    (hv : Integrable (fun x => w x * g.inner x (gradientFun g v x) (gradientFun g v x))
      (riemannianVolumeMeasure I M g))
    (he : Integrable (fun x => w x * g.inner x
      (gradientFun g v x - gradientFun g u x)
      (gradientFun g v x - gradientFun g u x)) (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => w x * g.inner x (gradientFun g u x) (gradientFun g u x))
      (riemannianVolumeMeasure I M g) := by
  apply ((hv.add he).const_mul 2).mono'
    (hw.mul (measurable_inner_gradientFun g u u).aestronglyMeasurable)
  filter_upwards [hw0] with x hx
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (metric_inner_self_nonneg g x _))]
  have hpos := metric_inner_self_nonneg g x ((2 : ℝ) • gradientFun g v x - gradientFun g u x)
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hpos ⊢
  rw [g.symm x (gradientFun g v x) (gradientFun g u x)] at hpos ⊢
  nlinarith only [mul_nonneg hx hpos]

/-- Strong weighted convergence of actual gradient differences passes their
quadratic energies to the limit, with integrability of every approximant energy. -/
theorem integral_weighted_gradient_energy_tendsto
    (g : SmoothRiemannianMetric I M) {v : ℕ → M → ℝ} {u w : M → ℝ}
    (hw : AEStronglyMeasurable w (riemannianVolumeMeasure I M g))
    (hw0 : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ w x)
    (hu : Integrable (fun x => w x * g.inner x (gradientFun g u x) (gradientFun g u x))
      (riemannianVolumeMeasure I M g))
    (he : ∀ j, Integrable (fun x => w x * g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)) (riemannianVolumeMeasure I M g))
    (hl : Tendsto (fun j => ∫ x, w x * g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0)) :
    (∀ j, Integrable (fun x => w x * g.inner x
      (gradientFun g (v j) x) (gradientFun g (v j) x)) (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun j => ∫ x, w x * g.inner x
      (gradientFun g (v j) x) (gradientFun g (v j) x)
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, w x * g.inner x (gradientFun g u x) (gradientFun g u x)
        ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let A : M → ℝ := fun x => w x * g.inner x (gradientFun g u x) (gradientFun g u x)
  let B : ℕ → M → ℝ := fun j x => w x * g.inner x
    (gradientFun g (v j) x - gradientFun g u x)
    (gradientFun g (v j) x - gradientFun g u x)
  let C : ℕ → M → ℝ := fun j x => w x * g.inner x
    (gradientFun g u x) (gradientFun g (v j) x - gradientFun g u x)
  have hA0 : ∀ᵐ x ∂μ, 0 ≤ A x := hw0.mono fun x hx =>
    mul_nonneg hx (metric_inner_self_nonneg g x _)
  have hB0 (j : ℕ) : ∀ᵐ x ∂μ, 0 ≤ B j x := hw0.mono fun x hx =>
    mul_nonneg hx (metric_inner_self_nonneg g x _)
  have hCm (j : ℕ) : AEStronglyMeasurable (C j) μ := by
    have h := hw.mul ((measurable_inner_gradientFun g u (v j)).aestronglyMeasurable.sub
      (measurable_inner_gradientFun g u u).aestronglyMeasurable)
    change AEStronglyMeasurable (fun x => w x *
      (g.inner x (gradientFun g u x) (gradientFun g (v j) x) -
        g.inner x (gradientFun g u x) (gradientFun g u x))) μ at h
    simpa only [C, map_sub] using h
  have hCb (j : ℕ) : ∀ᵐ x ∂μ, C j x ^ 2 ≤ A x * B j x :=
    Eventually.of_forall fun x => by
      have h := mul_le_mul_of_nonneg_left
        (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
          (gradientFun g u x) (gradientFun g (v j) x - gradientFun g u x)) (sq_nonneg (w x))
      dsimp only [A, B, C]
      nlinarith only [h]
  have hC (j : ℕ) := Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul
    hu (he j) hA0 (hB0 j) (hCm j) (hCb j)
  have hCl : Tendsto (fun j => ∫ x, C j x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using (hC j).2)
    simpa only [Real.sqrt_zero, mul_zero] using
      hl.sqrt.const_mul (Real.sqrt (∫ x, A x ∂μ))
  have hid (j : ℕ) (x : M) : w x * g.inner x
      (gradientFun g (v j) x) (gradientFun g (v j) x) = A x + 2 * C j x + B j x := by
    dsimp only [A, B, C]
    simp only [map_sub, sub_apply]
    rw [g.symm x (gradientFun g (v j) x) (gradientFun g u x)]
    ring
  have hi (j : ℕ) : Integrable (fun x => A x + 2 * C j x + B j x) μ :=
    (hu.add ((hC j).1.const_mul 2)).add (he j)
  refine ⟨fun j => (hi j).congr (Eventually.of_forall fun x => (hid j x).symm), ?_⟩
  have ht := ((tendsto_const_nhds (x := ∫ x, A x ∂μ)).add (hCl.const_mul 2)).add hl
  simp only [mul_zero, add_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  symm
  calc
    _ = ∫ x, A x + 2 * C j x + B j x ∂μ :=
      integral_congr_ae (Eventually.of_forall (hid j))
    _ = (∫ x, A x ∂μ) + 2 * (∫ x, C j x ∂μ) + (∫ x, B j x ∂μ) := by
      rw [integral_add (f := fun x => A x + 2 * C j x) (g := B j)
        (hu.add ((hC j).1.const_mul 2)) (he j),
        integral_add (f := A) (g := fun x => 2 * C j x) hu ((hC j).1.const_mul 2),
        integral_const_mul]

/-- Common compact support turns unweighted strong gradient convergence into
convergence of energies with a continuous nonnegative coefficient. Integrability
of the limit energy is proved using the first smooth approximant. -/
theorem integral_weighted_gradient_energy_tendsto_of_common_support
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    {v : ℕ → M → ℝ} {u w : M → ℝ}
    (hw : Continuous w) (hw0 : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ w x)
    (hv : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v j))
    (hvs : ∀ j, tsupport (v j) ⊆ K) (hus : tsupport u ⊆ K)
    (hei : ∀ j, Integrable (fun x => g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)) (riemannianVolumeMeasure I M g))
    (hel : Tendsto (fun j => ∫ x, g.inner x
      (gradientFun g (v j) x - gradientFun g u x)
      (gradientFun g (v j) x - gradientFun g u x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0)) :
    Integrable (fun x => w x * g.inner x (gradientFun g u x) (gradientFun g u x))
      (riemannianVolumeMeasure I M g) ∧
    (∀ j, Integrable (fun x => w x * g.inner x
      (gradientFun g (v j) x) (gradientFun g (v j) x)) (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun j => ∫ x, w x * g.inner x
      (gradientFun g (v j) x) (gradientFun g (v j) x)
      ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (∫ x, w x * g.inner x (gradientFun g u x) (gradientFun g u x)
        ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let e : ℕ → M → ℝ := fun j x => g.inner x
    (gradientFun g (v j) x - gradientFun g u x)
    (gradientFun g (v j) x - gradientFun g u x)
  have he0 (j : ℕ) (x : M) (hx : x ∉ K) : e j x = 0 := by
    dsimp only [e]
    rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g
      (fun h => hx (hvs j h)),
      RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g
      (fun h => hx (hus h)), sub_self, map_zero]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨hwei, hwel⟩ := Integration.Integral.integral_weight_mul_tendsto_zero_of_common_support
    (μ := μ) (f := e) hw.aestronglyMeasurable hC hei
    (fun j => Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
    (fun j => Eventually.of_forall fun x => he0 j x) hel
  have hv0 := integrable_weighted_gradient_energy_of_smooth_compactSupport g (hv 0)
    (hK.of_isClosed_subset (isClosed_tsupport _) (hvs 0)) hw
  have hui := integrable_weighted_gradient_energy_of_integrable_error g
    hw.aestronglyMeasurable hw0 hv0 (hwei 0)
  exact ⟨hui, integral_weighted_gradient_energy_tendsto g hw.aestronglyMeasurable hw0
    hui hwei hwel⟩

end RicciFlow.Analysis.Sobolev
