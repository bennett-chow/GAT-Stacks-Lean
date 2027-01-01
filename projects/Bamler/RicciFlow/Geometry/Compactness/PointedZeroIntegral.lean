/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.PointedCompactIntegral
import RicciFlow.Geometry.Integration.NegativeTest
import RicciFlow.MeasureTheory.Integral.NegativeTest

/-!
# Vanishing signed densities under pointed convergence

A nonpositive continuous density cannot retain a negative value when its
actual source total integrals tend to zero. A fixed compact test detects
that value, and convergence of its actual pointed image integrals gives a
contradiction. No total integral or tail estimate of the limit is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Compactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩
private local instance (i : ℕ) : MeasurableSpace (X.obj i).M := borel (X.obj i).M
private local instance (i : ℕ) : BorelSpace (X.obj i).M := ⟨rfl⟩

/-- The same locally uniform pointed limit of nonpositive densities is zero
when their actual total integrals tend to zero. Source integrability is
explicit; no integrability, total-mass passage, completeness or tail estimate
is required of the limit. -/
theorem eq_zero_of_nonpos_pointed_integrals_tendsto_zero
    (F : PointedRiemannianConvergenceMaps X P subseq) (C : MetricConvergenceData F)
    (hC : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (v : ∀ i, (X.obj i).M → ℝ) (vLim : P.M → ℝ)
    (hv : ∀ i, Continuous (v i)) (hvLim : Continuous vLim)
    (hv0 : ∀ i x, v i x ≤ 0)
    (hi : ∀ i, Integrable (v i)
      (riemannianVolumeMeasure I (X.obj i).M (X.obj i).metric))
    (hconv : TendstoLocallyUniformly (fun n x => v (subseq n) (F.map n x)) vLim atTop)
    (htotal : Tendsto
      (fun n => ∫ x, v (subseq n) x
        ∂riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric)
      atTop (𝓝 (0 : ℝ))) :
    ∀ x, vLim x = 0 := by
  have hlim0 (x : P.M) : vLim x ≤ 0 :=
    le_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
      (Eventually.of_forall fun n => hv0 (subseq n) (F.map n x))
  intro x
  apply le_antisymm (hlim0 x)
  by_contra! hx
  obtain ⟨χ, beta, hbeta, hχc, _, hχ01, _, hχint⟩ :=
    RicciFlow.Geometry.Integration.exists_smooth_riemannian_test_integral_eq_neg_two_mul
      P.metric hvLim isOpen_univ (mem_univ x) hx
  let A := tsupport (χ : P.M → ℝ)
  let μ := riemannianVolumeMeasure I P.M P.metric
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have hiA : IntegrableOn vLim A μ := hvLim.continuousOn.integrableOn_compact hχc
  have hnegative : (∫ y in A, vLim y ∂μ) ≤ -2 * beta := by
    exact (setIntegral_nonpos_le_integral_test hχc.measurableSet hiA
      (fun y _ => hlim0 y) χ.contMDiff.continuous.measurable hχ01
      (subset_tsupport (χ : P.M → ℝ))).2.trans hχint.le
  have hlocal := tendsto_setIntegral_image_nonpos_density F C hC hχc v vLim hv hvLim hv0 hconv
  have hcompare (n : ℕ) :
      (∫ y, v (subseq n) y
        ∂riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric) ≤
      ∫ y in F.map n '' A, v (subseq n) y
        ∂riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric := by
    have hh := setIntegral_le_integral (s := F.map n '' A) (hi (subseq n)).neg
      (Eventually.of_forall fun y => neg_nonneg.mpr (hv0 (subseq n) y))
    simp only [Pi.neg_apply, integral_neg] at hh
    linarith
  have hnonnegative : 0 ≤ ∫ y in A, vLim y ∂μ :=
    le_of_tendsto_of_tendsto htotal hlocal (Eventually.of_forall hcompare)
  linarith

end RicciFlow.Geometry.Compactness
