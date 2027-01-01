/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.AdaptedChart
import RicciFlow.Analysis.Integration.Measure.LocalDisintegration
import RicciFlow.Analysis.Manifold.ScalarSard

/-! # Smooth Riemannian scalar coarea with actual level area -/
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

/-- Coarea and level measurability on the actual regular-point set. All local
charts and area densities are produced. Arbitrary measurable nonnegative
weights and infinite integrals are retained. -/
theorem coarea_regular_points (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {w : M → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun s : ℝ => ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
      w x ∂riemannianHausdorffMeasure g n) ∧
    (∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}, ENNReal.ofReal
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) * w x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ s : ℝ, ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
        w x ∂riemannianHausdorffMeasure g n := by
  classical
  let R : Set M := {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}
  change Measurable (fun s : ℝ => ∫⁻ x in R ∩ {x | f x = s},
    w x ∂riemannianHausdorffMeasure g n) ∧
    (∫⁻ x in R, ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x)
      (gradientFun g f x))) * w x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ s : ℝ, ∫⁻ x in R ∩ {x | f x = s}, w x ∂riemannianHausdorffMeasure g n
  by_cases hR : R.Nonempty
  · let : Nonempty R := ⟨⟨hR.choose, hR.choose_spec⟩⟩
    let : SecondCountableTopology H := I.secondCountableTopology
    let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    choose c hcx hc using (fun x : R => exists_scalar_adapted_chart hf x.property)
    have hsub (x : R) : (c x).source ⊆ R := by
      intro y hy
      exact (metricGradientNorm_pos_iff_mfderiv_ne_zero g hf y).mp
        (metricGradientNorm_pos_on_adapted_chart g (c x) hf (hc x) hy)
    obtain ⟨j, hj⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover
      (fun x : R => (c x).source) (fun x => (c x).open_source)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hcx ⟨x, hx⟩⟩)
    have hcov : ⋃ i, (c (j i)).source = R :=
      Subset.antisymm (iUnion_subset (fun i => hsub (j i))) hj
    have hRm : MeasurableSet R := by
      rw [← hcov]
      exact MeasurableSet.iUnion (fun i => (c (j i)).open_source.measurableSet)
    have h := lintegral_disintegration_of_countable_cover
      (riemannianVolumeMeasure (I := I) (M := M) g) (volume : Measure ℝ)
      (fun s => (riemannianHausdorffMeasure g n).restrict {x | f x = s})
      (fun x => ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))))
      (fun i => (c (j i)).source) (fun i => (c (j i)).open_source.measurableSet)
      (by
        intro i v hv
        have hm := measurable_level_integral_adapted_chart g (c (j i)) hf (hc (j i)) hv
        have he := lintegral_coarea_adapted_chart g (c (j i)) hf (hc (j i)) hv
        simpa only [Measure.restrict_restrict (c (j i)).open_source.measurableSet] using
          And.intro hm he) hw
    simpa only [hcov, Measure.restrict_restrict hRm] using h
  · have he : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
    simp only [he, empty_inter, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero]
    exact ⟨measurable_const, trivial⟩

/-- Critical points make no contribution to the gradient-weighted source
integral. This does not assert that the critical point set has zero volume. -/
theorem lintegral_gradient_eq_regular_points (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (w : M → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) * w x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}, ENNReal.ofReal
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) * w x
      ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  have hR : MeasurableSet {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} :=
    (DifferentialGeometry.Topology.Morse.isClosed_criticalPoints_of_contMDiff_one f
      (hf.of_le (by simp))).measurableSet.compl
  rw [← lintegral_indicator hR]
  apply lintegral_congr
  intro x
  by_cases hx : mfderiv I 𝓘(ℝ, ℝ) f x = 0
  · have hg := gradientFun_eq_zero_of_mfderiv_eq_zero g f hx
    simp only [hg, map_zero, Real.sqrt_zero, ENNReal.ofReal_zero, zero_mul,
      Set.indicator_of_notMem (show x ∉ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} from fun h => h hx)]
  · exact (Set.indicator_of_mem (show x ∈ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} from hx)
      (fun y => ENNReal.ofReal (Real.sqrt (g.inner y (gradientFun g f y)
        (gradientFun g f y))) * w y)).symm

/-- Full smooth scalar coarea for compactly supported scalar functions.
Sard removes critical values, while critical points contribute zero on the
source side. The actual level-area integral is almost everywhere measurable;
no false absolute-continuity claim about the distribution is used. -/
theorem coarea_smooth_compactSupport (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {w : M → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun s : ℝ => ∫⁻ x in {x | f x = s}, w x ∂riemannianHausdorffMeasure g n)
      volume ∧
    (∫⁻ x, ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) * w x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ s : ℝ, ∫⁻ x in {x | f x = s}, w x ∂riemannianHausdorffMeasure g n := by
  obtain ⟨N, _, hN, _, _, hreg, _⟩ := exists_compact_null_regular_values hf hc 0
  have he : (fun s : ℝ => ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
      w x ∂riemannianHausdorffMeasure g n) =ᵐ[volume]
      (fun s : ℝ => ∫⁻ x in {x | f x = s}, w x ∂riemannianHausdorffMeasure g n) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with s hs
    have hsub : {x | f x = s} ⊆ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} :=
      fun x hx => hreg s hs x hx
    rw [inter_eq_right.mpr hsub]
  obtain ⟨hm, hi⟩ := coarea_regular_points g hf hw
  refine ⟨hm.aemeasurable.congr he, ?_⟩
  exact (lintegral_gradient_eq_regular_points g hf w).trans (hi.trans (lintegral_congr_ae he))

/-- The inverse-gradient form of submersion integration on the actual regular
set. The reciprocal is used only where the actual gradient norm is positive. -/
theorem coarea_regular_points_inverse_gradient (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {w : M → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun s : ℝ => ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
      w x / ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
        ∂riemannianHausdorffMeasure g n) ∧
    (∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}, w x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ s : ℝ, ∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
        w x / ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
          ∂riemannianHausdorffMeasure g n := by
  have ha := (ENNReal.continuous_ofReal.comp (continuous_metricGradientNorm g hf)).measurable
  obtain ⟨hm, he⟩ := coarea_regular_points g hf
    (w := fun x => w x / ENNReal.ofReal (Real.sqrt
      (g.inner x (gradientFun g f x) (gradientFun g f x)))) (hw.div ha)
  refine ⟨hm, ?_⟩
  refine Eq.trans ?_ he
  have hR : MeasurableSet {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} :=
    (DifferentialGeometry.Topology.Morse.isClosed_criticalPoints_of_contMDiff_one f
      (hf.of_le (by simp))).measurableSet.compl
  apply setLIntegral_congr_fun hR
  intro x hx
  have hp := (metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x).mpr hx
  have hn : ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp).ne'
  dsimp only
  rw [div_eq_mul_inv, mul_left_comm,
    ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top, mul_one]

/-- The actual gradient-energy coarea identity in nonnegative-integral form.
This is a direct consumer of the global geometric formula, not an assumed
energy decomposition. -/
theorem lintegral_gradient_energy_coarea (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    (∫⁻ x, ENNReal.ofReal (g.inner x (gradientFun g f x) (gradientFun g f x))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ s : ℝ, ∫⁻ x in {x | f x = s},
        ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
          ∂riemannianHausdorffMeasure g n := by
  have hm := (ENNReal.continuous_ofReal.comp (continuous_metricGradientNorm g hf)).measurable
  have h := (coarea_smooth_compactSupport g hf hc
    (w := fun x => ENNReal.ofReal (Real.sqrt
      (g.inner x (gradientFun g f x) (gradientFun g f x)))) hm).2
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt
    (metric_inner_self_nonneg g x (gradientFun g f x))]

end RicciFlow.Analysis.Manifold.Coarea
