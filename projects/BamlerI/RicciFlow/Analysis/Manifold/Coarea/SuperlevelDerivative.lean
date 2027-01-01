/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.RegularDistribution
import RicciFlow.Analysis.Integration.Measure.TailDerivative

/-! # The exact regular-value derivative of actual superlevel volume -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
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

/-- At every positive regular value, actual strict-superlevel volume has
negative derivative equal to the actual reciprocal-gradient level area.
No global absolute continuity of the distribution is assumed or concluded. -/
theorem hasDerivAt_superlevel_volume
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    HasDerivAt (fun t => (riemannianVolumeMeasure (I := I) (M := M) g).real {x | t < f x})
      (-(∫ x in {x | f x = s},
        (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
          ∂riemannianHausdorffMeasure g n)) s := by
  obtain ⟨W, hW, hK, hr, heq⟩ := exists_regular_value_weight hf hc hs hreg
  let B : ℝ → ℝ := fun t => ∫ x in {x | f x = t}, W x /
    Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
      ∂riemannianHausdorffMeasure g n
  have hB : Continuous B := (continuous_integrable_level_inverseGradient g hf hW hK hr).2
  have hN : {t : ℝ | 0 < t ∧ ∀ x, f x = t → W x = 1} ∈ 𝓝 s :=
    inter_mem (Ioi_mem_nhds hs) heq
  obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  let a := s - d / 2
  let b := s + d / 2
  have has : a < s := by dsimp [a]; linarith
  have hsb : s < b := by dsimp [b]; linarith
  have hab (t : ℝ) (ht : t ∈ Icc a b) :
      0 < t ∧ ∀ x, f x = t → W x = 1 := by
    apply hsub
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp [a, b] at ht
    constructor <;> linarith [ht.1, ht.2]
  have ha : 0 < a := (hab a ⟨le_rfl, (has.trans hsb).le⟩).1
  have heB (t : ℝ) (ht : t ∈ Icc a b) : B t =
      ∫ x in {x | f x = t},
        (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
          ∂riemannianHausdorffMeasure g n := by
    apply setIntegral_congr_fun (isClosed_eq hf.continuous continuous_const).measurableSet
    intro x hx
    dsimp only
    rw [(hab t ht).2 x hx, one_div]
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfinite : μ {x | a < f x} ≠ (⊤ : ℝ≥0∞) := by
    apply measure_ne_top_of_subset subset_closure
    exact (RicciFlow.Geometry.Manifold.isCompact_closure_strict_superlevel hc ha).1.measure_ne_top
  have hband (t : ℝ) (ht : t ∈ Ioo a b) :
      μ.real {x | t < f x ∧ f x ≤ b} = ∫ r in t..b, B r := by
    have hcc (r : ℝ) (hr : r ∈ Ioc t b) : r ∈ Icc a b := ⟨ht.1.le.trans hr.1.le, hr.2⟩
    have hpos (r : ℝ) (hr : r ∈ Ioc t b) : 0 < r := (hab r (hcc r hr)).1
    have hregular (r : ℝ) (hr' : r ∈ Ioc t b) (x : M) (hfx : f x = r) :
        mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
      apply hr x
      apply subset_tsupport W
      change W x ≠ 0
      rw [(hab r (hcc r hr')).2 x hfx]
      exact one_ne_zero
    have hm := measure_preimage_eq_lintegral_inverseGradient g hf hc
      measurableSet_Ioc hpos hregular
    have he : μ {x | t < f x ∧ f x ≤ b} = ∫⁻ r in Ioc t b, ENNReal.ofReal (B r) := by
      refine hm.trans ?_
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro r hr'
      dsimp only
      rw [heB r (hcc r hr')]
    have hn : 0 ≤ᵐ[volume.restrict (Ioc t b)] B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr'
      rw [heB r (hcc r hr')]
      exact integral_nonneg (fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hi : IntegrableOn B (Ioc t b) :=
      (hB.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
    change (μ {x | t < f x ∧ f x ≤ b}).toReal = _
    rw [he, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
      intervalIntegral.integral_of_le ht.2.le]
  have h := hasDerivAt_tail_of_local_band_integral μ hf.continuous.measurable has hsb
    hfinite hB hband
  rw [heB s ⟨has.le, hsb.le⟩] at h
  exact h

end RicciFlow.Analysis.Manifold.Coarea
