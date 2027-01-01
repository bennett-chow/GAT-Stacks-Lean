/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# Changing the metric in the covariant tensor L² norm

The identity on actual compactly supported smooth tensor sections is a linear
equivalence. On a closed manifold it is bounded for the two geometric L² norms.
The estimate includes both the covector metric and the volume density.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Identity on the actual smooth sections, with only the reference metric changed. -/
def tensorCoreMetricEquiv (q g : SmoothRiemannianMetric I M) (r s : ℕ) :
    SmoothCcTensor q r s ≃ₗ[ℝ] SmoothCcTensor g r s where
  toFun T := ⟨T.toSection, T.hasCompactSupport⟩
  invFun T := ⟨T.toSection, T.hasCompactSupport⟩
  left_inv _ := SmoothCcTensor.ext rfl
  right_inv _ := SmoothCcTensor.ext rfl
  map_add' _ _ := SmoothCcTensor.ext rfl
  map_smul' _ _ := SmoothCcTensor.ext rfl

/-- Metric change preserves the underlying smooth section pointwise. -/
theorem tensorCoreMetricEquiv_toSection (q g : SmoothRiemannianMetric I M)
    (r s : ℕ) (T : SmoothCcTensor q r s) :
    (tensorCoreMetricEquiv q g r s T).toSection = T.toSection := rfl

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An explicit L² norm bound from a pointwise comparison of two metrics.
The same comparison constant controls the fiber norm and the volume density. -/
theorem norm_tensorCoreMetricEquiv_le_of_metric_equiv
    (q g : SmoothRiemannianMetric I M) (s : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (hequiv : ∀ x : M, ∀ v : TangentSpace I x,
      L⁻¹ * q.inner x v v ≤ g.inner x v v ∧
        g.inner x v v ≤ L * q.inner x v v)
    (T : SmoothCcTensor q 0 s) :
    ‖tensorCoreMetricEquiv q g 0 s T‖ ≤
      Real.sqrt (Real.sqrt (L ^ Module.finrank ℝ E) * L ^ s) * ‖T‖ := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let D := Real.sqrt (L ^ Module.finrank ℝ E)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hLs : 0 ≤ L ^ s := pow_nonneg hLpos.le s
  let S := tensorCoreMetricEquiv q g 0 s T
  let fg := fun x => tensorInnerPointwise g 0 s x (S.toFun x) (S.toFun x)
  let fq := fun x => tensorInnerPointwise q 0 s x (T.toFun x) (T.toFun x)
  have hfg : Continuous fg := SmoothCcTensor.continuous_inner_self S
  have hfq : Integrable fq (riemannianVolumeMeasure I M q) := T.memL2_toFun
  have hweighted : Integrable (fun x => riemannianVolumeDensity q g x * fg x)
      (riemannianVolumeMeasure I M q) :=
    ((riemannianVolumeDensity_contMDiff q g).continuous.mul hfg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (x : M) : fg x ≤ L ^ s * fq x := by
    dsimp only [fg, fq]
    rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
      tensorInnerPointwise_eq_inner0S, tensorInnerPointwise_eq_inner0S]
    change inner0S g x s (T.toSection x (unitZeroSec (I := I) x))
        (T.toSection x (unitZeroSec (I := I) x)) ≤
      L ^ s * inner0S q x s (T.toSection x (unitZeroSec (I := I) x))
        (T.toSection x (unitZeroSec (I := I) x))
    rw [← normSq0S_eq_inner, ← normSq0S_eq_inner]
    simpa only [zpow_natCast] using
      (normSq0S_le_of_metric_equiv q g x s hL (hequiv x)
        (T.toSection x (unitZeroSec (I := I) x))).2
  have hsquare : ‖S‖ ^ 2 ≤ (D * L ^ s) * ‖T‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
    change (∫ x, fg x ∂riemannianVolumeMeasure I M g) ≤
      (D * L ^ s) * ∫ x, fq x ∂riemannianVolumeMeasure I M q
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g,
      ← integral_const_mul]
    apply integral_mono hweighted (hfq.const_mul _)
    intro x
    have hρ : riemannianVolumeDensity q g x ≤ D :=
      riemannianVolumeDensity_le_of_inner_le q g hLpos x
        (fun v => (hequiv x v).2)
    have hρ0 := (riemannianVolumeDensity_pos q g x).le
    have hq0 : 0 ≤ fq x := tensorInnerPointwise_nonneg q 0 s x (T.toFun x)
    change riemannianVolumeDensity q g x * fg x ≤ (D * L ^ s) * fq x
    calc
      _ ≤ riemannianVolumeDensity q g x * (L ^ s * fq x) :=
        mul_le_mul_of_nonneg_left (hpoint x) hρ0
      _ ≤ D * (L ^ s * fq x) := mul_le_mul_of_nonneg_right hρ (mul_nonneg hLs hq0)
      _ = _ := by ring
  have hsqrt := Real.sq_sqrt (mul_nonneg hD hLs)
  have hnonneg : 0 ≤ Real.sqrt (D * L ^ s) * ‖T‖ := by positivity
  nlinarith [norm_nonneg S, sq_nonneg (‖S‖ - Real.sqrt (D * L ^ s) * ‖T‖)]

/-- The identity on smooth covariant tensors is bounded between the actual
L² norms of any two smooth metrics on a closed manifold. The constant is
uniform over all input tensors of the fixed rank. -/
theorem exists_norm_tensorCoreMetricEquiv_le (q g : SmoothRiemannianMetric I M)
    (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor q 0 s,
      ‖tensorCoreMetricEquiv q g 0 s T‖ ≤ C * ‖T‖ := by
  obtain ⟨L, hL, hequiv⟩ := equivOn_compact (I := I) isCompact_univ q g
  exact ⟨_, Real.sqrt_nonneg _, fun T =>
    norm_tensorCoreMetricEquiv_le_of_metric_equiv q g s hL
      (fun x => hequiv x (mem_univ x)) T⟩

end RicciFlow.Analysis.Sobolev
