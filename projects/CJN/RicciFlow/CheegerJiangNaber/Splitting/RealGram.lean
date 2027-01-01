/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Real integrability and sharp absolute-error budgets from the actual
CJN harmonic splitting predicate. -/

noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open scoped ENNReal ProbabilityTheory Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- CJN's absolute Gram error directly gives integrability and the same real
error budget; no conversion to a squared error or loss of tolerance is needed. -/
theorem IsHarmonicSplittingOnBall.real_gram_bounds
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r ε) :
    let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]
    ∀ a b, Integrable (fun x =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ν ∧
      (∫ x, |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
        if a = b then 1 else 0| ∂ν) < ε := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let ν := μ[|U]
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  intro a b
  let f := fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
    if a = b then 1 else 0
  have hf : AEStronglyMeasurable f ν :=
    ((((contMDiffOn_inner_gradFun g hU (h.smooth a) (h.smooth b)).continuousOn).sub
      continuousOn_const).aestronglyMeasurable hU.measurableSet).smul_measure (μ U)⁻¹
  have hnon : 0 ≤ᵐ[ν] fun x => |f x| := Eventually.of_forall (fun x => abs_nonneg _)
  have hfin : (∫⁻ x, ENNReal.ofReal |f x| ∂ν) ≠ ⊤ :=
    ne_top_of_lt (h.gram a b)
  have hiabs : Integrable (fun x => |f x|) ν :=
    (lintegral_ofReal_ne_top_iff_integrable hf.norm hnon).mp hfin
  have hi : Integrable f ν := hiabs.mono' hf (Eventually.of_forall (fun x => by
    simp only [Real.norm_eq_abs, le_refl]))
  refine ⟨hi, ?_⟩
  change (∫ x, |f x| ∂ν) < ε
  rw [integral_eq_lintegral_of_nonneg_ae hnon hf.norm]
  have hb := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr (h.gram a b)
  simpa only [ENNReal.toReal_ofReal h.tolerance_pos.le] using hb

/-- The actual averaged Gram entries are integrable. -/
theorem IsHarmonicSplittingOnBall.integrable_gram
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r ε) (a b : Fin k) :
    Integrable (fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x))
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g p r] := by
  let : IsProbabilityMeasure (riemannianVolumeMeasure I M g)[|riemannianBallOf g p r] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.mass_ne_zero h.mass_ne_top
  simpa only [Pi.add_def, sub_add_cancel] using
    ((h.real_gram_bounds a b).1.add (integrable_const (if a = b then (1 : ℝ) else 0)))

end CheegerJiangNaber
