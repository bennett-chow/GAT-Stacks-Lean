/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Smooth

/-! # Volume of a regular band from a gradient floor and a uniform level-area bound -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open scoped Topology ContDiff Manifold ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform positive lower bound for gradient speed on a band controls the
volume of the band by its height width times the maximum hypersurface area. -/
theorem volume_band_le_of_gradient_floor (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {a b L : ℝ} (hL : 0 < L)
    (hgrad : ∀ x, f x ∈ Ioc a b → 1 ≤ L *
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
    {A : ℝ≥0∞} (harea : ∀ s ∈ Ioc a b, riemannianHausdorffMeasure g n {x | f x = s} ≤ A) :
    riemannianVolumeMeasure I M g (f ⁻¹' Ioc a b) ≤
      ENNReal.ofReal L * A * ENNReal.ofReal (b-a) := by
  classical
  let B := f ⁻¹' Ioc a b
  let R := {x | mfderiv I 𝓘(ℝ) f x ≠ 0}
  let G (x : M) := Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
  let m := riemannianVolumeMeasure I M g
  let σ := riemannianHausdorffMeasure g n
  let w := B.indicator (fun _ : M => ENNReal.ofReal L)
  have hB : MeasurableSet B := measurableSet_Ioc.preimage hf.continuous.measurable
  have hR : MeasurableSet R :=
    (DifferentialGeometry.Topology.Morse.isClosed_criticalPoints_of_contMDiff_one f
      (hf.of_le (by simp))).measurableSet.compl
  have hBR : B ⊆ R := by
    intro x hx
    apply (metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x).mp
    by_contra! h
    have hnn := mul_nonpos_of_nonneg_of_nonpos hL.le h
    linarith [hgrad x hx]
  have hco := (coarea_regular_points g hf (w := w) (measurable_const.indicator hB)).2
  change (∫⁻ x in R, ENNReal.ofReal (G x) * w x ∂m) =
    ∫⁻ s : ℝ, ∫⁻ x in R ∩ {x | f x = s}, w x ∂σ at hco
  have hstart : m B ≤ ∫⁻ x in R, ENNReal.ofReal (G x) * w x ∂m := by
    calc
      _ = ∫⁻ x in R, B.indicator 1 x ∂m := by
        rw [lintegral_indicator_one hB,Measure.restrict_apply hB,inter_eq_left.mpr hBR]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        change B.indicator 1 x ≤ ENNReal.ofReal (G x) * w x
        by_cases h : x ∈ B
        · simp only [w, indicator_of_mem h, Pi.one_apply]
          rw [mul_comm,← ENNReal.ofReal_mul hL.le,← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hgrad x h)
        · simp [w,h]
  rw [hco] at hstart
  refine hstart.trans ?_
  calc
    _ ≤ ∫⁻ s : ℝ, (Ioc a b).indicator (fun _ => ENNReal.ofReal L * A) s := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ Ioc a b
      · rw [indicator_of_mem hs]
        calc
          _ ≤ ∫⁻ _x in R ∩ {x | f x = s}, ENNReal.ofReal L ∂σ := by
            apply lintegral_mono
            intro x
            by_cases hx : x ∈ B <;> simp [w,hx]
          _ = ENNReal.ofReal L * σ (R ∩ {x | f x = s}) := by simp
          _ ≤ _ := by
            gcongr
            exact (measure_mono inter_subset_right).trans (harea s hs)
      · rw [indicator_of_notMem hs]
        apply le_of_eq
        have hr : MeasurableSet (R ∩ {x | f x = s}) :=
          hR.inter (isClosed_eq hf.continuous continuous_const).measurableSet
        calc
          _ = ∫⁻ _x in R ∩ {x | f x = s}, 0 ∂σ := by
            apply setLIntegral_congr_fun hr
            intro x hx
            exact indicator_of_notMem (show x ∉ B from fun h => hs (hx.2 ▸ h)) _
          _ = 0 := by simp
    _ = _ := by rw [lintegral_indicator_const measurableSet_Ioc,Real.volume_Ioc]

end RicciFlow.Analysis.Manifold.Coarea
