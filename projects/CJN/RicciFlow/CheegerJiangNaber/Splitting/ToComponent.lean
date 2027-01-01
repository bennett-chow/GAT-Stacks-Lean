/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Converting CJN splitting to component squared-error estimates

The operator bound controls every scalar gradient. For tolerance at most one,
each absolute Gram error is at most five. Thus its squared average is bounded
by five times its absolute average. Individual Hessian energies are bounded by
the total energy. All conversions retain the original map and ball.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Operator Geometry.Connection
  Tensor0SBundle Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r δ : ℝ}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The joint operator bound implies each scalar gradient bound without a
rank-dependent loss. -/
theorem IsHarmonicSplittingOnBall.gradient (h : IsHarmonicSplittingOnBall g u p r δ)
    (a : Fin k) (x : M) (hx : x ∈ riemannianBallOf g p r) :
    Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 1 + δ := by
  let w := gradFun g (u a) x
  have hcoord := PiLp.norm_apply_le (toLp 2 (fun j => mvfderiv I (u j) x w)) a
  have hbound := hcoord.trans (h.differential x hx w)
  change |mvfderiv I (u a) x w| ≤ _ at hbound
  have hd : mvfderiv I (u a) x w = g.inner x w w := (inner_gradFun g (u a) x w).symm
  rw [hd, abs_of_nonneg (metric_inner_self_nonneg g x w)] at hbound
  have hs := Real.sq_sqrt (metric_inner_self_nonneg g x w)
  have hn := Real.sqrt_nonneg (g.inner x w w)
  change Real.sqrt (g.inner x w w) ≤ _
  nlinarith [h.tolerance_pos]

/-- The absolute Gram error is bounded by five when the tolerance is at most
one; the constant is independent of the dimension and target rank. -/
theorem IsHarmonicSplittingOnBall.abs_gram_le_five
    (h : IsHarmonicSplittingOnBall g u p r δ) (hδ : δ ≤ 1)
    (a b : Fin k) (x : M) (hx : x ∈ riemannianBallOf g p r) :
    |g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
      if a = b then 1 else 0| ≤ 5 := by
  have hinner := g.abs_metric_inner_le_sqrt_metric_quadratic x
    (gradFun g (u a) x) (gradFun g (u b) x)
  have hprod := mul_le_mul (h.gradient a x hx) (h.gradient b x hx)
    (Real.sqrt_nonneg _) (by linarith [h.tolerance_pos])
  have hb := hinner.trans hprod
  have hab := abs_add_le (g.inner x (gradFun g (u a) x) (gradFun g (u b) x))
    (-(if a = b then (1 : ℝ) else 0))
  simp only [← sub_eq_add_neg, abs_neg] at hab
  have hs : δ ^ 2 ≤ 1 := by nlinarith [mul_self_le_mul_self h.tolerance_pos.le hδ]
  split_ifs at hab ⊢ <;> simp only [abs_one, abs_zero, sub_zero, add_zero] at hab ⊢ <;>
    nlinarith only [hb, hab, hs, hδ]

/-- A sufficiently small CJN tolerance gives the component convention used by
the imported CN2015 analytic library. -/
theorem IsHarmonicSplittingOnBall.toComponent
    (h : IsHarmonicSplittingOnBall g u p r δ) {ε : ℝ}
    (hδ1 : δ ≤ 1) (hδε : δ ≤ ε) (hsmall : 5 * δ ≤ ε ^ 2) :
    IsComponentSplittingOnBall g u p r ε := by
  classical
  have hε := h.tolerance_pos.trans_le hδε
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g p r
  let ν := μ[|U]
  have hU : MeasurableSet U := (isOpen_lt (continuous_riemannianEDist g p)
    continuous_const).measurableSet
  refine ⟨h.radius_pos, hε, h.mass_ne_zero, h.mass_ne_top, h.smooth, h.harmonic,
    fun a x hx => (h.gradient a x hx).trans (by linarith), ?_, ?_⟩
  · intro a b
    let F := fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
      if a = b then 1 else 0
    change (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂ν) < _
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (5 * |F x|) ∂ν := by
        apply lintegral_mono_ae
        apply ProbabilityTheory.ae_cond_of_forall_mem hU
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        have hb := h.abs_gram_le_five hδ1 a b x hx
        change |F x| ≤ 5 at hb
        nlinarith [sq_abs (F x), abs_nonneg (F x)]
      _ = 5 * (∫⁻ x, ENNReal.ofReal |F x| ∂ν) := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        norm_num
      _ < 5 * ENNReal.ofReal δ := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num)
        (h.gram a b)
      _ ≤ ENNReal.ofReal (ε ^ 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
        exact ENNReal.ofReal_le_ofReal hsmall
  · intro a
    have hle : (∫⁻ x, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x)) ∂ν) ≤
        ∫⁻ x, ∑ b, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u b) x)) ∂ν := by
      apply lintegral_mono
      intro x
      exact Finset.single_le_sum (fun b _ =>
        (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u b) x))
          from bot_le)) (Finset.mem_univ a)
    exact ((mul_le_mul le_rfl hle bot_le bot_le).trans_lt h.hessian).trans_le
      (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ h.tolerance_pos.le hε.le).2 hδε))

end CheegerJiangNaber
