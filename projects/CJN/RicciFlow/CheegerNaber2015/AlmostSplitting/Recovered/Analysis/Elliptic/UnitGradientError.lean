/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import Mathlib.MeasureTheory.Function.L2Space
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! A metric square-length error controlled by distance to a unit tangent vector. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem metric_square_length_error_le
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (hw : g.inner x w w = 1) :
    |g.inner x v v - 1| ≤ g.inner x (v - w) (v - w) +
      2 * Real.sqrt (g.inner x (v - w) (v - w)) := by
  let A := g.inner x (v - w) (v - w)
  have hA : 0 ≤ A := metric_inner_self_nonneg g x (v - w)
  have hid : g.inner x v v - 1 = A + 2 * g.inner x w (v - w) := by
    dsimp only [A]
    simp only [map_sub, sub_apply, g.symm x v w, hw]
    ring
  have hc : |g.inner x w (v - w)| ≤ Real.sqrt A := by
    simpa only [hw, Real.sqrt_one, one_mul] using
      abs_inner_le_sqrt_mul_sqrt g x w (v - w)
  rw [hid]
  calc
    |A + 2 * g.inner x w (v - w)| ≤ |A| + |2 * g.inner x w (v - w)| := abs_add_le _ _
    _ = A + 2 * |g.inner x w (v - w)| := by
      rw [abs_of_nonneg hA, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ A + 2 * Real.sqrt A := by linarith
end DifferentialGeometry

/-! Finite-measure square-length oscillation from a square-integrable vector error. -/
noncomputable section
open MeasureTheory Set Filter
namespace MeasureTheory

private theorem integral_square_length_error_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {a e : X → ℝ} (ha : Integrable a μ) (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x)
    (he : AEStronglyMeasurable e μ) (he0 : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hpoint : ∀ᵐ x ∂μ, |e x - 1| ≤ a x + 2 * Real.sqrt (a x))
    (hμ : 0 < μ.real univ) {t : ℝ} (ht : 0 ≤ t)
    (hmean : (∫ x, a x ∂μ) ≤ t ^ 2 * μ.real univ) :
    Integrable (fun x => |e x - 1|) μ ∧ Integrable e μ ∧
      (∫ x, |e x - 1| ∂μ) ≤ (t ^ 2 + 2 * t) * μ.real univ ∧
      (∫ x, e x ∂μ) ≤ (1 + t ^ 2 + 2 * t) * μ.real univ := by
  have hs : AEStronglyMeasurable (fun x => Real.sqrt (a x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable
  have hsquare : (fun x => Real.sqrt (a x) ^ 2) =ᵐ[μ] a :=
    ha0.mono fun _ hx => Real.sq_sqrt hx
  have hsi2 : Integrable (fun x => Real.sqrt (a x) ^ 2) μ := ha.congr hsquare.symm
  have hsi : Integrable (fun x => Real.sqrt (a x)) μ :=
    ((memLp_two_iff_integrable_sq hs).mpr hsi2).integrable (by norm_num)
  have hsmean : (∫ x, Real.sqrt (a x) ∂μ) ≤ t * μ.real univ := by
    have hh := integral_abs_le_mul_measureReal_of_integral_sq_le μ _ hsi hsi2 hμ ht
      (by rwa [integral_congr_ae hsquare])
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hh
  have hdom := ha.add (hsi.const_mul 2)
  have herr : Integrable (fun x => |e x - 1|) μ :=
    hdom.mono_nonneg ((he.sub aestronglyMeasurable_const).norm)
      (Eventually.of_forall fun _ => abs_nonneg _) hpoint
  have hepoint : ∀ᵐ x ∂μ, e x ≤ |e x - 1| + 1 :=
    Eventually.of_forall fun x => by linarith [le_abs_self (e x - 1)]
  have hei : Integrable e μ :=
    (herr.add (integrable_const 1)).mono_nonneg he he0 hepoint
  have herrmean : (∫ x, |e x - 1| ∂μ) ≤ (t ^ 2 + 2 * t) * μ.real univ := by
    have hi := integral_mono_ae herr hdom hpoint
    change (∫ x, |e x - 1| ∂μ) ≤ ∫ x, a x + 2 * Real.sqrt (a x) ∂μ at hi
    rw [integral_add ha (hsi.const_mul 2), integral_const_mul] at hi
    nlinarith
  refine ⟨herr, hei, herrmean, ?_⟩
  have hi := integral_mono_ae hei (herr.add (integrable_const 1)) hepoint
  change (∫ x, e x ∂μ) ≤ ∫ x, |e x - 1| + 1 ∂μ at hi
  rw [integral_add herr (integrable_const 1), integral_const, smul_eq_mul, mul_one] at hi
  change (∫ x, e x ∂μ) ≤ (∫ x, |e x - 1| ∂μ) + μ.real univ at hi
  nlinarith
end MeasureTheory

/-! Actual gradient-length oscillation from the error relative to a unit gradient. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite normalized squared error relative to an actual unit gradient controls
the first moments of the harmonic candidate's squared gradient and its oscillation. -/
theorem gradient_length_oscillation_le_unit_error
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    (hμ : 0 < (riemannianVolumeMeasure I M g).real U)
    (hμfin : riemannianVolumeMeasure I M g U ≠ ⊤)
    {b f : M → ℝ} (hb : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U)
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict U, normGradSqFun g f x = 1)
    (hAi : IntegrableOn (fun x =>
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x))
      U (riemannianVolumeMeasure I M g))
    {t : ℝ} (ht : 0 ≤ t)
    (hA : (∫ x in U,
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x)
      ∂riemannianVolumeMeasure I M g) ≤ t ^ 2 * (riemannianVolumeMeasure I M g).real U) :
    IntegrableOn (fun x => |normGradSqFun g b x - 1|) U
      (riemannianVolumeMeasure I M g) ∧
    IntegrableOn (normGradSqFun g b) U (riemannianVolumeMeasure I M g) ∧
    (∫ x in U, |normGradSqFun g b x - 1| ∂riemannianVolumeMeasure I M g) ≤
      (t ^ 2 + 2 * t) * (riemannianVolumeMeasure I M g).real U ∧
    (∫ x in U, normGradSqFun g b x ∂riemannianVolumeMeasure I M g) ≤
      (1 + t ^ 2 + 2 * t) * (riemannianVolumeMeasure I M g).real U := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hμfin
  have he : AEStronglyMeasurable (normGradSqFun g b) (μ.restrict U) :=
    (contMDiffOn_inner_gradFun g hU hb hb).continuousOn.aestronglyMeasurable hU.measurableSet
  have hpoint : ∀ᵐ x ∂μ.restrict U, |normGradSqFun g b x - 1| ≤
      g.inner x (gradFun g b x - gradFun g f x) (gradFun g b x - gradFun g f x) +
      2 * Real.sqrt (g.inner x (gradFun g b x - gradFun g f x)
        (gradFun g b x - gradFun g f x)) := by
    filter_upwards [hf] with x hx
    exact metric_square_length_error_le g x (gradFun g b x) (gradFun g f x) hx
  have hh := integral_square_length_error_le (μ.restrict U) hAi
    (Eventually.of_forall fun x => metric_inner_self_nonneg g x _) he
    (Eventually.of_forall fun x => normGradSqFun_nonneg g b x) hpoint
    (by simpa only [Measure.real, Measure.restrict_apply_univ] using hμ) ht
    (by simpa only [Measure.real, Measure.restrict_apply_univ] using hA)
  simpa only [Measure.real, Measure.restrict_apply_univ, μ, IntegrableOn] using hh
end DifferentialGeometry
