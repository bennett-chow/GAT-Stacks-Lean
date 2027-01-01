/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Smooth

/-! # Finite actual gradient energy and real-valued smooth coarea -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem gradient_zero_off_support (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) : gradientFun g f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  apply gradientFun_eq_zero_of_mfderiv_eq_zero
  rw [he.mfderiv_eq]
  simp only [mfderiv_const, ContinuousLinearMap.comp_zero]

omit [I.Boundaryless] in
/-- Smooth compact scalar support gives finite actual metric-gradient energy. -/
theorem integrable_metric_gradient_energy (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g f x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have he (x : M) : (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) ^ 2 =
      g.inner x (gradientFun g f x) (gradientFun g f x) :=
    Real.sq_sqrt (metric_inner_self_nonneg g x _)
  have hcont : Continuous (fun x => g.inner x (gradientFun g f x) (gradientFun g f x)) := by
    have hp := (continuous_metricGradientNorm g hf).pow 2
    change Continuous (fun x =>
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) ^ 2) at hp
    simpa only [he] using hp
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hc
  intro x hx
  rw [gradient_zero_off_support g hx, map_zero]

/-- Actual level energy is integrable and its real integral equals the actual
source gradient energy. Both finiteness and the real-integral conversion are
proved from the nonnegative coarea formula. -/
theorem integral_gradient_energy_coarea (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun s : ℝ => ∫ x in {x | f x = s},
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
        ∂riemannianHausdorffMeasure g n) ∧
    (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ s : ℝ, ∫ x in {x | f x = s},
        Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
          ∂riemannianHausdorffMeasure g n := by
  let L : ℝ → ℝ≥0∞ := fun s => ∫⁻ x in {x | f x = s}, ENNReal.ofReal
    (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
      ∂riemannianHausdorffMeasure g n
  have hnorm := continuous_metricGradientNorm g hf
  have hm : AEMeasurable L volume := (coarea_smooth_compactSupport g hf hc
    (ENNReal.continuous_ofReal.comp hnorm).measurable).1
  have hfinite : ∫⁻ s, L s ≠ (⊤ : ℝ≥0∞) := by
    rw [← lintegral_gradient_energy_coarea g hf hc]
    exact (lintegral_ofReal_ne_top_iff_integrable
      (integrable_metric_gradient_energy g hf hc).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => metric_inner_self_nonneg g x _))).mpr
        (integrable_metric_gradient_energy g hf hc)
  have he (s : ℝ) : (∫ x in {x | f x = s},
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
        ∂riemannianHausdorffMeasure g n) = (L s).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
      hnorm.measurable.aestronglyMeasurable
  constructor
  · simpa only [he] using integrable_toReal_of_lintegral_ne_top hm hfinite
  · simp only [he]
    rw [integral_toReal hm (ae_lt_top' hm hfinite)]
    rw [← lintegral_gradient_energy_coarea g hf hc]
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => metric_inner_self_nonneg g x _))
      (integrable_metric_gradient_energy g hf hc).aestronglyMeasurable

/-- For nonnegative bounded smooth compact data, the same finite energy is
integrated over any regular-value region obtained by removing a null set
containing the endpoint values. Critical values and endpoint levels do not
create an unproved absolute-continuity assumption. -/
theorem integral_gradient_energy_regular_values (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {A : ℝ} (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ A)
    {N : Set ℝ} (hN : MeasurableSet N) (hnull : volume N = 0)
    (hzero : 0 ∈ N) (hcap : A ∈ N) :
    IntegrableOn (fun s : ℝ => ∫ x in {x | f x = s},
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
        ∂riemannianHausdorffMeasure g n) (Ioo 0 A \ N) ∧
    (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ s in Ioo 0 A \ N, ∫ x in {x | f x = s},
        Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
          ∂riemannianHausdorffMeasure g n := by
  obtain ⟨hi, he⟩ := integral_gradient_energy_coarea g hf hc
  refine ⟨hi.integrableOn, he.trans ?_⟩
  rw [← integral_indicator (measurableSet_Ioo.diff hN)]
  apply integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with s hs
  by_cases hsi : s ∈ Ioo 0 A
  · rw [Set.indicator_of_mem (show s ∈ Ioo 0 A \ N from ⟨hsi, hs⟩)]
  · rw [Set.indicator_of_notMem (show s ∉ Ioo 0 A \ N from fun h => hsi h.1)]
    have hempty : {x : M | f x = s} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hs0 : s ≠ 0 := fun h => hs (h ▸ hzero)
      have hsA : s ≠ A := fun h => hs (h ▸ hcap)
      apply hsi
      have hx' : f x = s := hx
      exact ⟨lt_of_le_of_ne (hx' ▸ hlo x) hs0.symm,
        lt_of_le_of_ne (hx' ▸ hhi x) hsA⟩
    rw [hempty, setIntegral_empty]

end RicciFlow.Analysis.Manifold.Coarea
