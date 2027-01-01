/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParametricCompactTransport
import DifferentialGeometry.Analysis.Integration.Measure.PullbackPartial
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Exact integral transport by a fixed local metric identity -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Manifold
namespace RicciFlow.Geometry.Integration
variable {E F H H' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Every nonnegative scalar observable vanishing at zero has exactly the same
integral after supported transport. Neither positivity nor measurability of the
original signed scalar is needed for this extended-integral identity. -/
theorem lintegral_compactTransport
    (e : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (hmetric : ∀ x ∈ e.source, ∀ v w : TangentSpace I x,
      g.inner x v w = G.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (f : P → M → ℝ) (p : P) (hs : tsupport (f p) ⊆ e.source)
    (κ : ℝ → ℝ≥0∞) (hκ : κ 0 = 0) :
    (∫⁻ y, κ (compactTransport e f p y) ∂riemannianVolumeMeasure J N G) =
      ∫⁻ x, κ (f p x) ∂riemannianVolumeMeasure I M g := by
  have hi : (e : M → N) '' e.source = e.target := e.toPartialEquiv.image_source_eq_target
  have ht : Function.support (fun y => κ (compactTransport e f p y)) ⊆ e.target := by
    intro y hy
    by_contra h
    apply hy
    change κ (compactTransport e f p y) = 0
    rw [compactTransport, indicator_of_notMem h, hκ]
  have hs' : Function.support (fun x => κ (f p x)) ⊆ e.source := by
    intro x hx
    by_contra h
    apply hx
    change κ (f p x) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h' => h (hs h')), hκ]
  have hc := setLIntegral_image_partialDiffeomorph e g G ⟨e.source, e.open_source⟩
    subset_rfl hmetric e.open_source.measurableSet subset_rfl
    (fun y => κ (compactTransport e f p y))
  rw [hi] at hc
  calc
    _ = ∫⁻ y in e.target, κ (compactTransport e f p y)
        ∂riemannianVolumeMeasure J N G := (setLIntegral_eq_of_support_subset ht).symm
    _ = ∫⁻ x in e.source, κ (compactTransport e f p (e x))
        ∂riemannianVolumeMeasure I M g := hc
    _ = ∫⁻ x in e.source, κ (f p x) ∂riemannianVolumeMeasure I M g := by
      apply setLIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      exact congrArg κ (compactTransport_apply e f p x hx)
    _ = _ := setLIntegral_eq_of_support_subset hs'

/-- Genuine integrability transfers whenever both actual functions are
measurable. This is an equivalence, not a convention about totalized integrals. -/
theorem integrable_compactTransport_iff
    (e : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (hmetric : ∀ x ∈ e.source, ∀ v w : TangentSpace I x,
      g.inner x v w = G.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (f : P → M → ℝ) (p : P) (hs : tsupport (f p) ⊆ e.source)
    (hf : AEStronglyMeasurable (f p) (riemannianVolumeMeasure I M g))
    (ht : AEStronglyMeasurable (compactTransport e f p) (riemannianVolumeMeasure J N G)) :
    Integrable (compactTransport e f p) (riemannianVolumeMeasure J N G) ↔
      Integrable (f p) (riemannianVolumeMeasure I M g) := by
  have he := lintegral_compactTransport e g G hmetric f p hs
    (fun a => ENNReal.ofReal ‖a‖) (by simp)
  simp only [Integrable, hf, ht, true_and, hasFiniteIntegral_iff_norm]
  rw [he]

/-- The exact signed real integral is preserved under the actual local metric
identity, once genuine integrability is supplied on each side. -/
theorem integral_compactTransport
    (e : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (hmetric : ∀ x ∈ e.source, ∀ v w : TangentSpace I x,
      g.inner x v w = G.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (f : P → M → ℝ) (p : P) (hs : tsupport (f p) ⊆ e.source)
    (hf : Integrable (f p) (riemannianVolumeMeasure I M g))
    (ht : Integrable (compactTransport e f p) (riemannianVolumeMeasure J N G)) :
    (∫ y, compactTransport e f p y ∂riemannianVolumeMeasure J N G) =
      ∫ x, f p x ∂riemannianVolumeMeasure I M g := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ht,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    lintegral_compactTransport e g G hmetric f p hs ENNReal.ofReal (by simp),
    lintegral_compactTransport e g G hmetric f p hs (fun a => ENNReal.ofReal (-a)) (by simp)]

/-- The signed absolute mass is preserved exactly by the actual volume change. -/
theorem integral_abs_compactTransport
    (e : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (hmetric : ∀ x ∈ e.source, ∀ v w : TangentSpace I x,
      g.inner x v w = G.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (f : P → M → ℝ) (p : P) (hs : tsupport (f p) ⊆ e.source)
    (hf : AEStronglyMeasurable (f p) (riemannianVolumeMeasure I M g))
    (ht : AEStronglyMeasurable (compactTransport e f p) (riemannianVolumeMeasure J N G)) :
    (∫ y, |compactTransport e f p y| ∂riemannianVolumeMeasure J N G) =
      ∫ x, |f p x| ∂riemannianVolumeMeasure I M g := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => abs_nonneg _))
      (by simpa only [Real.norm_eq_abs] using ht.norm),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => abs_nonneg _))
      (by simpa only [Real.norm_eq_abs] using hf.norm),
    lintegral_compactTransport e g G hmetric f p hs (fun a => ENNReal.ofReal |a|) (by simp)]

end RicciFlow.Geometry.Integration
