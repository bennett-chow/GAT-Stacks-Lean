/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Distance.CompactBallCutoff
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Curvature.Metric.Defs

/-!
# Actual ball cutoffs with mass, energy and entropy estimates

One intrinsic Lipschitz cutoff supplies the support, mass, actual gradient
energy and square-entropy bounds used in local entropy arguments. No flow,
curvature or volume-doubling assumption is needed. A separate localization
lemma bounds the scalar-weighted square using a scalar upper bound only on
the supporting ball; it applies to signed continuous functions as well.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- A local scalar upper bound controls the scalar integral of a supported
square. No sign assumption on the function or scalar bound is needed. -/
theorem integral_scalar_mul_sq_le_of_tsupport_ball
    (g : SmoothRiemannianMetric I M) (o : M) {ρ C : ℝ} {w : M → ℝ}
    (hw : Continuous w) (hs : tsupport w ⊆ riemannianBallOf g o ρ)
    (hR : ∀ x ∈ riemannianBallOf g o ρ, metricScalarAt g x ≤ C) :
    (∫ x, metricScalarAt g x * w x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      C * ∫ x, w x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hm : Integrable (fun x => w x ^ 2) μ :=
    (hw.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRm : Integrable (fun x => metricScalarAt g x * w x ^ 2) μ :=
    ((metricScalar_smooth g).continuous.mul (hw.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle := integral_mono hRm (hm.const_mul C) (fun x => by
    by_cases hx : x ∈ riemannianBallOf g o ρ
    · exact mul_le_mul_of_nonneg_right (hR x hx) (sq_nonneg _)
    · have hwzero : w x = 0 := by
        by_contra hwne
        exact hx (hs (subset_tsupport w hwne))
      simp only [hwzero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl])
  simpa only [integral_const_mul] using hle

/-- The actual metric constructs one nonnegative Lipschitz cutoff, equal to
one on the half ball and supported in the closed three-quarter ball, whose
positive square mass, gradient energy and square entropy have explicit
volume bounds. The same returned function satisfies every conclusion. -/
theorem exists_entropy_ball_cutoff [PreconnectedSpace M]
    (g : SmoothRiemannianMetric I M) (o : M) {ρ : ℝ} (hρ : 0 < ρ) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    ∃ w : M → ℝ,
      (∀ x, w x ∈ Icc 0 1) ∧
      (∀ x ∈ riemannianBallOf g o (ρ / 2), w x = 1) ∧
      tsupport w ⊆ riemannianClosedBallOf g o (3 * ρ / 4) ∧
      tsupport w ⊆ riemannianBallOf g o ρ ∧
      HasCompactSupport w ∧
      (∀ α : M, LocallyLipschitzOn (extChartAt I α).target
        (w ∘ (extChartAt I α).symm)) ∧
      (∀ x, normGradSqFun g w x ≤ 16 / ρ ^ 2) ∧
      0 < ∫ x, w x ^ 2 ∂μ ∧
      μ.real (riemannianBallOf g o (ρ / 2)) ≤ ∫ x, w x ^ 2 ∂μ ∧
      (∫ x, w x ^ 2 ∂μ) ≤ μ.real (riemannianBallOf g o ρ) ∧
      (∫ x, normGradSqFun g w x ∂μ) ≤ (16 / ρ ^ 2) * μ.real (riemannianBallOf g o ρ) ∧
      -(∫ x, w x ^ 2 * Real.log (w x ^ 2) ∂μ) ≤ μ.real (riemannianBallOf g o ρ) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let B := riemannianBallOf g o ρ
  let Bhalf := riemannianBallOf g o (ρ / 2)
  have hB : MeasurableSet B :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hBhalfOpen : IsOpen Bhalf :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hBhalf : MeasurableSet Bhalf := hBhalfOpen.measurableSet
  have hhalf : 0 < ρ / 2 := by positivity
  obtain ⟨w, hw, hwone, hws, hwc, hwl, _hwdist, hwgrad⟩ :=
    exists_compact_ball_distance_cutoff g o hhalf.le
      (by linarith : ρ / 2 < 3 * ρ / 4)
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
        g o (3 * ρ / 4)).isCompact
  have hs : tsupport w ⊆ B := by
    intro x hx
    exact (hws hx).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith))
  have hone (x : M) (hx : x ∈ Bhalf) : w x = 1 := by
    apply hwone x
    have hdist := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.le
    simpa only [ENNReal.toReal_ofReal hhalf.le] using hdist
  have hzero (x : M) (hx : x ∉ B) : w x = 0 := by
    by_contra hne
    exact hx (hs (subset_tsupport w hne))
  have hgrad (x : M) : normGradSqFun g w x ≤ 16 / ρ ^ 2 := by
    have heq : (3 * ρ / 4 - ρ / 2)⁻¹ ^ 2 = 16 / ρ ^ 2 := by
      rw [show 3 * ρ / 4 - ρ / 2 = ρ / 4 by ring]
      field_simp [hρ.ne']
      norm_num
    change g.inner x (gradientFun g w x) (gradientFun g w x) ≤ 16 / ρ ^ 2
    exact (hwgrad x).trans_eq heq
  obtain ⟨hie, him, hiH⟩ := integrable_energy_mass_entropy g hwl hwc
  have hig : Integrable (normGradSqFun g w) μ := hie
  have hiB : Integrable (B.indicator (fun _ : M => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hB
  have hiBh : Integrable (Bhalf.indicator (fun _ : M => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hBhalf
  have hmasslow : μ.real Bhalf ≤ ∫ x, w x ^ 2 ∂μ := by
    have he := integral_mono hiBh him (fun x => by
      by_cases hx : x ∈ Bhalf
      · simp only [Set.indicator_of_mem hx, hone x hx, one_pow, le_refl]
      · simpa only [Set.indicator_of_notMem hx] using sq_nonneg (w x))
    simpa only [integral_indicator_const _ hBhalf, smul_eq_mul, mul_one] using he
  have hmasspos : 0 < ∫ x, w x ^ 2 ∂μ := by
    have ho : o ∈ Bhalf := by
      change riemannianEDistOf g o o < ENNReal.ofReal (ρ / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hhalf
    exact (ENNReal.toReal_pos (hBhalfOpen.measure_pos μ ⟨o, ho⟩).ne'
      (measure_ne_top μ Bhalf)).trans_le hmasslow
  have hmassup : (∫ x, w x ^ 2 ∂μ) ≤ μ.real B := by
    have he := integral_mono him hiB (fun x => by
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
        nlinarith [(hw x).2, mul_nonneg (hw x).1 (sub_nonneg.mpr (hw x).2)]
      · simp only [Set.indicator_of_notMem hx, hzero x hx,
          zero_pow (by decide : 2 ≠ 0), le_refl])
    simpa only [integral_indicator_const _ hB, smul_eq_mul, mul_one] using he
  have henergy : (∫ x, normGradSqFun g w x ∂μ) ≤ (16 / ρ ^ 2) * μ.real B := by
    have hiC : Integrable (B.indicator (fun _ : M => 16 / ρ ^ 2)) μ :=
      (integrable_const _).indicator hB
    have he := integral_mono hig hiC (fun x => by
      by_cases hx : x ∈ B
      · simpa only [Set.indicator_of_mem hx] using hgrad x
      · have hxs : x ∉ tsupport w := fun h => hx (hs h)
        have hlocal : w =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hxs
        have hgzero : normGradSqFun g w x = 0 := by
          apply normGradSqFun_eq_zero_iff.mpr
          rw [hlocal.mfderiv_eq, mfderiv_const]
          simp only [ContinuousLinearMap.comp_zero]
        simp only [Set.indicator_of_notMem hx, hgzero, le_refl])
    simpa only [integral_indicator_const _ hB, smul_eq_mul, mul_comm] using he
  have hentropy : -(∫ x, w x ^ 2 * Real.log (w x ^ 2) ∂μ) ≤ μ.real B := by
    have he := integral_mono hiH.neg hiB (fun x => by
      change -(w x ^ 2 * Real.log (w x ^ 2)) ≤ B.indicator (fun _ => (1 : ℝ)) x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        have hlog := Real.negMulLog_le_one_sub_self (sq_nonneg (w x))
        have hh : -(w x ^ 2 * Real.log (w x ^ 2)) ≤ 1 - w x ^ 2 := by
          simpa only [Real.negMulLog, neg_mul] using hlog
        exact hh.trans (sub_le_self _ (sq_nonneg _))
      · simp only [Set.indicator_of_notMem hx, hzero x hx,
          zero_pow (by decide : 2 ≠ 0), zero_mul, neg_zero, le_refl])
    simpa only [Pi.neg_apply, integral_neg, integral_indicator_const _ hB,
      smul_eq_mul, mul_one] using he
  exact ⟨w, hw, hone, hws, hs, hwc, hwl, hgrad, hmasspos, hmasslow,
    hmassup, henergy, hentropy⟩

end RicciFlow.Geometry.Metric
