/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.LocalEnergyContinuity
import RicciFlow.Analysis.Integration.Measure.CompactSetComparison
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Analysis.Sobolev.LocalEnergyComparison
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Transfer of full local parabolic energy to a fixed reference metric -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A proved actual moving local energy estimate transfers to the fixed
reference volume and full reference gradient energy. Comparisons are required
only on the original enclosing compact set. The explicit constant involves
metric comparison and dimension, without any metric-derivative bounds. -/
theorem local_energy_transfer_to_reference
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L A : ℝ} (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hA : 0 ≤ A)
    {w : M → ℝ} (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x)
    {K : Set M} (hK : IsCompact K) (hwK : tsupport w ⊆ K)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    {χ : ℝ → ℝ} (hχ : ContinuousOn χ (Icc a b))
    (henergy : ∀ c ∈ Icc a b,
      χ c ^ 2 * (∫ x, w x ^ 2 * u c x ^ 2 ∂riemannianVolumeMeasure I M (g c)) +
      (∫ t in a..c, χ t ^ 2 * (2 * ∫ x, (g t).inner x
        (gradientFun (g t) (fun y => u t y * w y) x)
        (gradientFun (g t) (fun y => u t y * w y) x)
        ∂riemannianVolumeMeasure I M (g t))) ≤
      A * (∫ t in a..b, ∫ x in K, u t x ^ 2 ∂riemannianVolumeMeasure I M (g t))) :
    ∀ c ∈ Icc a b,
      χ c ^ 2 * (∫ x, w x ^ 2 * u c x ^ 2 ∂riemannianVolumeMeasure I M q) +
      (∫ t in a..c, χ t ^ 2 * (2 * ∫ x, q.inner x
        (gradientFun q (fun y => u t y * w y) x)
        (gradientFun q (fun y => u t y * w y) x) ∂riemannianVolumeMeasure I M q)) ≤
      (Real.sqrt (C ^ Module.finrank ℝ E) * L) * A *
        Real.sqrt (L ^ Module.finrank ℝ E) *
          (∫ t in a..b, ∫ x in K, u t x ^ 2 ∂riemannianVolumeMeasure I M q) := by
  let V := Real.sqrt (C ^ Module.finrank ℝ E)
  let W := Real.sqrt (L ^ Module.finrank ℝ E)
  let F (h : SmoothRiemannianMetric I M) (t : ℝ) :=
    ∫ x, w x ^ 2 * u t x ^ 2 ∂riemannianVolumeMeasure I M h
  let G (h : SmoothRiemannianMetric I M) (t : ℝ) :=
    ∫ x, h.inner x (gradientFun h (fun y => u t y * w y) x)
      (gradientFun h (fun y => u t y * w y) x) ∂riemannianVolumeMeasure I M h
  let H (h : SmoothRiemannianMetric I M) (t : ℝ) :=
    ∫ x in K, u t x ^ 2 ∂riemannianVolumeMeasure I M h
  have hL0 := zero_lt_one.trans_le hL
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hq : LocallySmoothOn (fun _ : ℝ => q) (Icc a b) := by
    intro z _
    exact ⟨univ, Filter.univ_mem, fun p => q.inner p.2,
      (q.contMDiff.comp contMDiff_snd).contMDiffOn, fun _ _ _ => rfl⟩
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hlapg := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hg.contMDiffOn hu).continuousOn
  have hlapq := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    (fun _ => q) hq.contMDiffOn hu).continuousOn
  obtain ⟨_, _, hGg, _⟩ := local_energy_continuousOn_closed_interval q g hg hL0
    hw hw0 hwc u hu.continuousOn hs hlapg
    (fun t ht x hx => hlower t ht x (hwK hx))
    (fun t ht x hx => hupper t ht x (hwK hx))
  obtain ⟨_, _, hGq, _⟩ := local_energy_continuousOn_closed_interval q (fun _ => q) hq
    (L := 1) (C := 1) zero_lt_one hw hw0 hwc u hu.continuousOn hs hlapq
    (fun _ _ _ _ _ => by rw [one_mul]) (fun _ _ _ _ _ => by rw [one_mul])
  have hHg : ContinuousOn (fun t => H (g t) t) (Icc a b) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc q hK
      ((hu.continuousOn.pow 2).mono (prod_mono_right (subset_univ K)))
  have hHq : ContinuousOn (H q) (Icc a b) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hq isCompact_Icc q hK
      ((hu.continuousOn.pow 2).mono (prod_mono_right (subset_univ K)))
  have hFcmp (t : ℝ) (ht : t ∈ Icc a b) : F q t ≤ V * L * F (g t) t := by
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
    have hw2 : HasCompactSupport (fun x => w x ^ 2) :=
      hwc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
    have hfi : Integrable (fun x => w x ^ 2 * u t x ^ 2)
        (riemannianVolumeMeasure I M (g t)) :=
      (((Sobolev.continuous_of_chart_locallyLipschitz hw).pow 2).mul
        ((hs t ht).continuous.pow 2)).integrable_of_hasCompactSupport hw2.mul_right
    have hcmp := Integration.Measure.integral_le_of_local_metric_comparison (g t) q
      hC zero_le_one (hlower t ht)
      hfi.aestronglyMeasurable (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hxw => hx (hwK hxw))]
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul])
      (fun _ _ => by rw [one_mul]) hfi
    have hcmp' : F q t ≤ V * F (g t) t := by simpa only [mul_one] using hcmp.2
    exact hcmp'.trans (mul_le_mul_of_nonneg_right
      (by nlinarith only [hL, Real.sqrt_nonneg (C ^ Module.finrank ℝ E)] : V ≤ V * L)
      (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hGcmp (t : ℝ) (ht : t ∈ Icc a b) : G q t ≤ V * L * G (g t) t := by
    exact Sobolev.compact_gradient_energy_le_of_metric_comparison (g t) q hC hL0.le
      (f := fun x => u t x * w x)
      (fun α => RicciFlow.Analysis.Manifold.locallyLipschitzOn_scalarOnE_mul α (hs t ht) (hw α))
      hwc.mul_left (fun x hx => hlower t ht x (hwK (tsupport_mul_subset_right hx)))
      (fun x hx => hupper t ht x (hwK (tsupport_mul_subset_right hx)))
  have hHcmp (t : ℝ) (ht : t ∈ Icc a b) : H (g t) t ≤ W * H q t :=
    Integration.Measure.setIntegral_le_of_local_metric_comparison q (g t) hK hL0
      (hupper t ht) ((hs t ht).continuous.pow 2).continuousOn (fun _ _ => sq_nonneg _)
  intro c hc
  have hab := hc.1.trans hc.2
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  have hGqi : IntervalIntegrable (fun t => χ t ^ 2 * (2 * G q t)) volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).2
      (((hχ.pow 2).mul (hGq.const_mul 2)).mono hsub).integrableOn_Icc
  have hGgi : IntervalIntegrable (fun t => χ t ^ 2 * (2 * G (g t) t)) volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).2
      (((hχ.pow 2).mul (hGg.const_mul 2)).mono hsub).integrableOn_Icc
  have hdi : (∫ t in a..c, χ t ^ 2 * (2 * G q t)) ≤
      (V * L) * ∫ t in a..c, χ t ^ 2 * (2 * G (g t) t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hc.1 hGqi (hGgi.const_mul _)
    intro t ht
    have he := mul_le_mul_of_nonneg_left (hGcmp t (hsub ht)) (sq_nonneg (χ t))
    nlinarith only [he]
  have hmi : (∫ t in a..b, H (g t) t) ≤ W * ∫ t in a..b, H q t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hHg.integrableOn_Icc)
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hHq.integrableOn_Icc).const_mul W)
    exact hHcmp
  have hfc := mul_le_mul_of_nonneg_left (hFcmp c hc) (sq_nonneg (χ c))
  have hVl : 0 ≤ V * L := mul_nonneg (Real.sqrt_nonneg _) hL0.le
  have he := mul_le_mul_of_nonneg_left (henergy c hc) hVl
  have hm := mul_le_mul_of_nonneg_left hmi (mul_nonneg hVl hA)
  change χ c ^ 2 * F q c + (∫ t in a..c, χ t ^ 2 * (2 * G q t)) ≤ _
  change (V * L) * (χ c ^ 2 * F (g c) c +
    (∫ t in a..c, χ t ^ 2 * (2 * G (g t) t))) ≤
    (V * L) * (A * ∫ t in a..b, H (g t) t) at he
  change _ ≤ (V * L) * A * W * (∫ t in a..b, H q t)
  nlinarith only [hfc, hdi, he, hm]

end RicciFlow.Analysis.Parabolic
