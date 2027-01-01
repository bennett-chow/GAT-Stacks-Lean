/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Measure.LocalHarmonicFlow
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.TransportAverage
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Tactic

/-! An actual gradient trajectory with controlled error, constructed by volume averaging. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Analysis.ODE Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Harmonicity, a gradient bound and compactness of an interior ball produce
an actual two-sided gradient trajectory through the initial ball, with an
accumulated error bounded by the spatial average. Volume preservation,
trajectory containment and the good starting point are all derived. -/
theorem exists_harmonic_gradient_curve_with_small_unit_defect
    (g : SmoothRiemannianMetric I M) (o : M) {r ρ L C : ℝ} {U : Set M}
    (hK : IsCompact (riemannianClosedBallOf g o r)) (hU : IsOpen U)
    (hKU : riemannianClosedBallOf g o r ⊆ U)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hΔ : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hC : 0 ≤ C)
    (hgrad : ∀ x ∈ U, Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ C)
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hscale : ρ + C * L ≤ r) :
    ∃ γ : ℝ → M, γ 0 ∈ riemannianBallOf g o ρ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
      MapsTo γ (Icc (-L) L) (riemannianClosedBallOf g o r) ∧
      (∀ t ∈ Icc (-L) L, mfderiv 𝓘(ℝ, ℝ) I γ t 1 = gradFun g f (γ t)) ∧
      (∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ ENNReal.ofReal (C * |t - s|)) ∧
      (∫⁻ t in Icc (-L) L,
        ‖g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t)) - 1‖ₑ) ≤
        ((riemannianVolumeMeasure I M g) (riemannianBallOf g o ρ))⁻¹ *
          ENNReal.ofReal (2 * L) *
          ∫⁻ y in U, ‖g.inner y (gradFun g f y) (gradFun g f y) - 1‖ₑ
            ∂riemannianVolumeMeasure I M g := by
  classical
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let A := riemannianBallOf g o ρ
  let K := riemannianClosedBallOf g o r
  let J := Icc (-L) L
  let G : M → ℝ≥0∞ := fun y => ‖g.inner y (gradFun g f y) (gradFun g f y) - 1‖ₑ
  let Herror := U.indicator G
  have hAopen : IsOpen A :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hA0 : μ A ≠ 0 := (hAopen.measure_pos (μ := μ) ⟨o, by
    change riemannianEDistOf g o o < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ⟩).ne'
  have hρr : ρ ≤ r := le_trans (le_add_of_nonneg_right (mul_nonneg hC hL)) hscale
  have hAK : A ⊆ K := fun _ hx => hx.le.trans (ENNReal.ofReal_le_ofReal hρr)
  have hAfin : μ A ≠ (∞ : ℝ≥0∞) := ne_of_lt ((measure_mono hAK).trans_lt hK.measure_lt_top)
  have hGcont : ContinuousOn G U :=
    ((contMDiffOn_inner_gradFun g hU hf hf).continuousOn.sub continuousOn_const).enorm
  have hH : Measurable Herror :=
    hGcont.measurable_piecewise continuousOn_const hU.measurableSet
  obtain ⟨X, hc, _, _, hnear, hbound, hpres⟩ :=
    exists_volume_preserving_harmonic_gradient_cutoff g o hK hU hKU hf hΔ hC hgrad
  let Φ : ℝ → M → M := fun t x => curveAt X hc x t
  have hΦ : Measurable (fun p : ℝ × M => Φ p.1 p.2) :=
    (contMDiff_curveAt X X.contMDiff hc).continuous.measurable
  have habs {t : ℝ} (ht : t ∈ J) : |t| ≤ L := abs_le.mpr ht
  have hstay {x : M} (hx : x ∈ A) {t : ℝ} (ht : t ∈ J) : Φ t x ∈ K := by
    have hdisp : riemannianEDistOf g x (Φ t x) ≤ ENNReal.ofReal (C * |t|) := by
      simpa only [curveAt_zero, sub_zero] using
        riemannianEDistOf_curveAt_le g X hc hC hbound x 0 t
    change riemannianEDistOf g o (Φ t x) ≤ ENNReal.ofReal r
    calc
      _ ≤ riemannianEDistOf g o x + riemannianEDistOf g x (Φ t x) :=
        riemannianEDistOf_triangle g o x _
      _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal (C * |t|) := add_le_add hx.le hdisp
      _ = ENNReal.ofReal (ρ + C * |t|) := (ENNReal.ofReal_add hρ.le (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (habs ht) hC)).trans hscale)
  have hmp : ∀ t ∈ J, MeasurePreserving (Φ t) (μ.restrict A) (μ.restrict (Φ t '' A)) := by
    intro t ht
    exact hpres ρ hρ.le t
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (habs ht) hC)).trans hscale)
  have himage : ∀ t ∈ J, Φ t '' A ⊆ U := by
    rintro t ht _ ⟨x, hx, rfl⟩
    exact hKU (hstay hx ht)
  obtain ⟨x, hx, hcost⟩ := exists_mem_setLIntegral_comp_le_of_measurePreserving
    (μ := μ) (ν := volume) hA0 hAfin measurableSet_Icc Φ hΦ hmp himage Herror hH
  let γ := fun t => Φ t x
  refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [γ, Φ, curveAt_zero] using hx
  · exact (contMDiff_curveAt X X.contMDiff hc).comp
      (contMDiff_id.prodMk contMDiff_const)
  · exact fun t ht => hstay hx ht
  · intro t ht
    change mfderiv 𝓘(ℝ, ℝ) I (curveAt X hc x) t 1 = _
    rw [(curveAt_integralCurve X hc x t).mfderiv]
    change (1 : ℝ) • X (Φ t x) = gradFun g f (Φ t x)
    rw [one_smul]
    exact (hnear _ (hstay hx ht)).self_of_nhds
  · exact fun s t => riemannianEDistOf_curveAt_le g X hc hC hbound x s t
  · have hleft : (∫⁻ t in J, Herror (Φ t x)) = ∫⁻ t in J, G (γ t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact indicator_of_mem (hKU (hstay hx ht)) G
    have hright : (∫⁻ y in U, Herror y ∂μ) = ∫⁻ y in U, G y ∂μ := by
      apply setLIntegral_congr_fun hU.measurableSet
      intro y hy
      exact indicator_of_mem hy G
    rw [hleft, hright, show volume J = ENNReal.ofReal (2 * L) by
      dsimp only [J]; rw [Real.volume_Icc]; congr 1; ring] at hcost
    exact hcost
end DifferentialGeometry
