/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.LevelEstimates
import RicciFlow.Analysis.Manifold.Coarea.GradientBound
import RicciFlow.Analysis.Rearrangement.RadiusDecrease
import RicciFlow.Pseudolocality.Static.DomainComponents

/-! # Actual smooth regular-level inputs to the static rearrangement argument -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Pseudolocality.Static
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Analysis.Rearrangement
open RicciFlow.Analysis.Integration.Measure RicciFlow.Geometry.Comparison.Isoperimetry
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Source isoperimetry controls the exact Euclidean surface factor of the
actual distribution radius on every positive regular level. -/
theorem surfaceFactor_le_level_area (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ : ℝ} (hδ : δ < 1) {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {s : ℝ} (hs : 0 < s)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    (1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ)) *
      (((n + 1 : ℕ) : ℝ) * volume.real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        distributionRadius (n + 1) (riemannianVolumeMeasure (I := I) (M := M) g) f s ^ n) ≤
      (riemannianHausdorffMeasure g n).real {x | f x = s} := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have he : boundaryArea g {x | s < f x} = riemannianHausdorffMeasure g n {x | f x = s} := by
    rw [boundaryArea, RicciFlow.Geometry.Manifold.frontier_strict_superlevel_eq hf.continuous hreg]
    simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  have hi := hiso.isoperimetricInequality_superlevel
    (by simpa only [finrank_euclideanSpace_fin] using Nat.add_le_add_right hn 1) hf hc hU hs hreg
  unfold IsoperimetricInequality at hi
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, he] at hi
  have h := surfaceFactor_le_of_ennreal_isoperimetry (Nat.succ_pos n) μ f s hδ
    (compact_support_regularLevel_area_lt_top g hf hc hs.ne' hreg).ne
    (measure_superlevel_lt_top μ hc hs.le).ne
    (by simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hi)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Measure.real] using h

/-- Source isoperimetry forces a strictly positive reciprocal-gradient level
integral whenever the positive regular superlevel is nonempty. -/
theorem level_inverseGradient_pos (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ : ℝ} (hδ : δ < 1) {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {s : ℝ} (hs : 0 < s)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (hne : ∃ x, s < f x) :
    0 < ∫ x in {x | f x = s},
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
        ∂riemannianHausdorffMeasure g n := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hsurface := surfaceFactor_le_level_area g hn hδ hiso hf hc hU hs hreg
  have hr := distributionRadius_pos μ (n + 1) hf.continuous hc hs.le hne
  have hβ := Real.rpow_pos_of_pos (sub_pos.mpr hδ) (1 / ((n + 1 : ℕ) : ℝ))
  have harea : 0 < (riemannianHausdorffMeasure g n).real {x | f x = s} :=
    (mul_pos hβ (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
      (real_unitBall_volume_pos (n + 1))) (pow_pos hr n))).trans_le hsurface
  obtain ⟨L, hL, hbound⟩ := exists_pos_metricGradientNorm_bound g hf hc
  have h := harea.trans_le (level_area_le_mul_inverseGradient g hf hc hs hreg
    (fun x _ => hbound x))
  exact (mul_pos_iff_of_pos_left hL).mp h

end RicciFlow.Pseudolocality.Static
