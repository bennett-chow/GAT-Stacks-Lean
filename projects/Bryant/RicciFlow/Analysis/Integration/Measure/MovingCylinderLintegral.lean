/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Analysis.Integration.Measure.BoundedMovingCylinder

/-! # Nonnegative integrals on actual compact moving cylinders -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the original compact cylinder, joint continuity gives the exact
identity between the iterated nonnegative moving-volume integral and the real
time-space integral. In particular, finiteness is obtained without an extra
integrability hypothesis. -/
theorem moving_cylinder_lintegral_eq_ofReal_integral
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b))
    {K : Set M} (hK : IsCompact K) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hu0 : ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ u t x) :
    (∫⁻ t in Icc a b, ∫⁻ x in K, ENNReal.ofReal (u t x)
      ∂riemannianVolumeMeasure I M (g t)) =
      ENNReal.ofReal (∫ t in a..b, ∫ x in K, u t x
        ∂riemannianVolumeMeasure I M (g t)) := by
  have hc := continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK hu
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc]
  · apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hus : ContinuousOn (u t) K := hu.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
    have hi := hus.integrableOn_compact hK (μ := riemannianVolumeMeasure I M (g t))
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
          exact hu0 t ht x hx)).symm
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact setIntegral_nonneg hK.measurableSet (fun x hx => hu0 t ht x hx)

/-- Localize to any inner set and add a constant forcing term. Its mass cost
uses the actual outer reference volume and local metric comparison; the original
real energy bound is retained exactly. -/
theorem moving_cylinder_lintegral_add_const_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b L D B : ℝ} (hab : a ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hL : 0 < L) (hD : 0 ≤ D) {K V : Set M} (hK : IsCompact K) (hVK : V ⊆ K)
    (u : ℝ → M → ℝ) (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K))
    (hu0 : ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ u t x)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (henergy : (∫ t in a..b, ∫ x in K, u t x
      ∂riemannianVolumeMeasure I M (g t)) ≤ B) :
    (∫⁻ t in Icc a b, ∫⁻ x in V, ENNReal.ofReal (D + u t x)
      ∂riemannianVolumeMeasure I M (g t)) ≤
      ENNReal.ofReal (B + D * ((b - a) * Real.sqrt (L ^ Module.finrank ℝ E) *
        (riemannianVolumeMeasure I M q).real K)) := by
  have hc := continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK hu
  have hc1 := continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK
    (F := fun _ _ => (1 : ℝ)) continuousOn_const
  have hi : IntervalIntegrable (fun t => ∫ x in K, u t x
      ∂riemannianVolumeMeasure I M (g t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hc.integrableOn_Icc
  have hi1 : IntervalIntegrable (fun t => ∫ _ in K, (1 : ℝ)
      ∂riemannianVolumeMeasure I M (g t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hc1.integrableOn_Icc
  have hmass := bounded_moving_cylinder_square_integral_le q g hab hg hL hK
    (fun _ _ => (1 : ℝ)) continuousOn_const (A := 1)
    (fun _ _ _ _ => by norm_num) hupper
  simp only [one_pow, mul_one] at hmass
  have heq : (∫ t in a..b, ∫ x in K, D + u t x
      ∂riemannianVolumeMeasure I M (g t)) =
      D * (∫ t in a..b, ∫ _ in K, (1 : ℝ) ∂riemannianVolumeMeasure I M (g t)) +
        (∫ t in a..b, ∫ x in K, u t x ∂riemannianVolumeMeasure I M (g t)) := by
    calc
      _ = ∫ t in a..b, D * (∫ _ in K, (1 : ℝ)
          ∂riemannianVolumeMeasure I M (g t)) +
          (∫ x in K, u t x ∂riemannianVolumeMeasure I M (g t)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
        let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
        let : IsFiniteMeasure ((riemannianVolumeMeasure I M (g t)).restrict K) :=
          isFiniteMeasure_restrict.mpr hK.measure_ne_top
        have hus : ContinuousOn (u t) K := hu.comp
          (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht', hx⟩)
        dsimp only
        rw [integral_add (integrable_const D) (hus.integrableOn_compact hK),
          integral_const, integral_const]
        simp only [smul_eq_mul]
        ring
      _ = _ := by rw [intervalIntegral.integral_add (hi1.const_mul D) hi,
        intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫⁻ t in Icc a b, ∫⁻ x in K, ENNReal.ofReal (D + u t x)
        ∂riemannianVolumeMeasure I M (g t) := lintegral_mono (fun _ => lintegral_mono_set hVK)
    _ = _ := moving_cylinder_lintegral_eq_ofReal_integral q g hab hg hK
      (fun t x => D + u t x) (continuousOn_const.add hu)
      (fun t ht x hx => add_nonneg hD (hu0 t ht x hx))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [heq]
      have hh := mul_le_mul_of_nonneg_left hmass hD
      linarith only [hh, henergy])

end RicciFlow.Analysis.Integration.Measure
