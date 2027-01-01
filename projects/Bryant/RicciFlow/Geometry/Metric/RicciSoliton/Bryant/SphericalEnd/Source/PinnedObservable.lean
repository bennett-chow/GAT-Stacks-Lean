/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedHeatTest
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedChartPairing

/-! # First-order heat errors for bounded observables at regular marked endpoints -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace BryantBlueprint
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
attribute [local instance] borelOf

private theorem abs_integral_sub_weighted_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f w : X → ℝ} (hf : Measurable f) (hw : Measurable w)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) (hw0 : ∀ y, w y ∈ Icc (0 : ℝ) 1) :
    |(∫ y, f y ∂μ) - ∫ y, w y * f y ∂μ| ≤ C * (1 - ∫ y, w y ∂μ) := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hwi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable 1
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hw0 y).1]; exact (hw0 y).2)
  have hprod : Integrable (fun y => w y * f y) μ := by
    exact hwi.mul_bdd hf.aestronglyMeasurable (ae_of_all _ fun y => hC y)
  rw [← integral_sub hfi hprod]
  apply abs_integral_le_integral_abs.trans
  have hd := integral_mono ((hfi.sub hprod).abs) (((integrable_const 1).sub hwi).const_mul C)
    (fun y => by
      change |f y - w y * f y| ≤ C * (1 - w y)
      rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hw0 y).2),mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC y) (sub_nonneg.mpr (hw0 y).2))
  simpa only [Pi.sub_apply,integral_const_mul,integral_sub (integrable_const (1 : ℝ)) hwi,
    integral_const,probReal_univ,one_smul] using hd

/-- For a bounded earlier spatial observable, a smooth spatial cutoff χ equal to one
at a marked endpoint controls the genuine, uncut heat expectation to order T−s.
Only the two local Laplacian bounds of χ and χ times the chart observable enter. -/
theorem regularChart_abs_heat_sub_observable_le {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hI : I.OrdConnected) (hl : ∀ t ∈ I, ∃ r ∈ I, r < t) (φ : F.RegularChart)
    (p : φ.Carrier) (T : φ.times) {a : ℝ} (ha : a < T) (hi : Ico a (T : ℝ) ⊆ φ.openTimes)
    (s : I) (hs : (s : ℝ) ∈ Ioo a T) (U : F.Slice s → ℝ) (hU : Measurable U)
    {M : ℝ} (hM : ∀ y, |U y| ≤ M) (χ : φ.Carrier → ℝ) (hχ : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hχ0 : ∀ y, χ y ∈ Icc (0 : ℝ) 1) (hp : χ p = 1)
    (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    let x := φ.toSpaceTime (p,T)
    let e := φ.slice ⟨s,(hi ⟨hs.1.le,hs.2⟩).1⟩
    let f := fun y => χ y * U (e y)
    ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ f →
    (∀ r ∈ Ico (s : ℝ) T, ∀ y, |sliceLaplacian φ.metric r f y| ≤ L) →
    (∀ r ∈ Ico (s : ℝ) T, ∀ y, |sliceLaplacian φ.metric r χ y| ≤ C) →
    |(∫ y, U y ∂F.kernel s x.time hs.2.le x.point) - U (e p)| ≤
      (L + M * C) * ((T : ℝ) - s) := by
  intro x e f hf hLf hLχ
  have := borelSpace_borelOf φ.Carrier
  have hv := localAdjointRow_regularPartHeatKernel hF hI hl φ p T ha hi
  have hg := φ.isRicciFlowOn.locallySmooth a (hi ⟨le_rfl,ha⟩).1 T T.2 ha.le
  have hfc : HasCompactSupport f := hc.mul_right
  have h₁ := hv.abs_integral_mul_sub_le hg hs f hf hfc hL hLf
  have h₂ := hv.abs_integral_mul_sub_le hg hs χ hχ hc hC hLχ
  let k := φ.chartValue (F.regularPartHeatKernel x) s
  let η := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric s)
  let μ := F.kernel s x.time hs.2.le x.point
  let : IsProbabilityMeasure μ :=
    (F.kernelProbability s x.time hs.2.le x.point).property
  let w := Function.extend e χ (0 : F.Slice s → ℝ)
  have he := φ.measurableEmbedding_slice_of_leftAccumulation ⟨s,(hi ⟨hs.1.le,hs.2⟩).1⟩
    (isLeftAccumulationTime_of_leftOpen hI hl s.property)
  have hw : Measurable w := he.measurable_extend hχ.continuous.measurable measurable_const
  have hw0 (y) : w y ∈ Icc (0 : ℝ) 1 := by
    by_cases hy : y ∈ range e
    · obtain ⟨z,rfl⟩ := hy
      rw [show w (e z) = χ z from he.injective.extend_apply _ _ z]
      exact hχ0 _
    · rw [show w y = 0 from Function.extend_apply' _ _ _ hy]
      exact ⟨le_rfl,zero_le_one⟩
  have hwf : (∫ y, w y * U y ∂μ) = ∫ y, k y * f y ∂η :=
    integral_chart_weight_mul hI hl φ x s (hi ⟨hs.1.le,hs.2⟩) hs.2 χ U
  have hwχ : (∫ y, w y ∂μ) = ∫ y, k y * χ y ∂η := by
    simpa only [mul_one] using integral_chart_weight_mul hI hl φ x s
      (hi ⟨hs.1.le,hs.2⟩) hs.2 χ (fun _ => 1)
  have hb := abs_integral_sub_weighted_le μ hU hw hM hw0
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (e p))
  change |(∫ y, k y * χ y ∂η) - χ p| ≤ _ at h₂
  rw [hp,abs_sub_comm,← hwχ] at h₂
  change |(∫ y, k y * f y ∂η) - f p| ≤ _ at h₁
  rw [← hwf,show f p = U (e p) from by simp only [f,hp,one_mul]] at h₁
  have hh := le_abs_self (1 - ∫ y, w y ∂μ)
  calc
    _ ≤ |(∫ y, U y ∂μ) - ∫ y, w y * U y ∂μ| + |(∫ y, w y * U y ∂μ) - U (e p)| :=
      abs_sub_le ..
    _ ≤ _ := by nlinarith only [hb,h₁,mul_le_mul_of_nonneg_left (hh.trans h₂) hM₀]

end BryantBlueprint
