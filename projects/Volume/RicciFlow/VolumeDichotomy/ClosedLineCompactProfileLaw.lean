/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceTimeTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Recovering the law of the two-point density from smooth compact profiles

At a fixed age the heat variation can be tested with z G(z). Both this profile
and its ratio G to the density are bounded when G has compact support.
Equality for all such profiles identifies the density distributions, including
any atoms at cutoff levels, and hence the integrals of the normalized potential.
-/
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- A compact density test has one bound relative to the transition measure
and another relative to the ordinary slice volume. Neither depends on the pole. -/
theorem closedLine_compact_profile_bounds (G : ℝ → ℝ) (sm : ContDiff ℝ ∞ G)
    (compact : HasCompactSupport G) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ z, |G z| ≤ A) ∧ (∀ z, |z * G z| ≤ B) := by
  obtain ⟨A, hA⟩ := compact.exists_bound_of_continuous sm.continuous
  have hc : HasCompactSupport (fun z : ℝ => z * G z) :=
    HasCompactSupport.mul_left (f := id) compact
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous (continuous_id.mul sm.continuous)
  exact ⟨A,B,(norm_nonneg _).trans (hA 0),(norm_nonneg _).trans (hB 0),hA,hB⟩

/-- Smooth compactly supported real profiles determine the entire finite law
of a scalar observable, even on sets of positive boundary mass. -/
theorem closedLine_density_law_of_compact_profile_integrals
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : X → ℝ) (l : Y → ℝ) (hk : Measurable k) (hl : Measurable l)
    (test : ∀ G : ℝ → ℝ, ContDiff ℝ ∞ G → HasCompactSupport G →
      (∫ x, G (k x) ∂μ) = ∫ y, G (l y) ∂ν) : μ.map k = ν.map l := by
  have eqTest (G : ℝ → ℝ) (sm : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
      (∫ z, G z ∂μ.map k) = ∫ z, G z ∂ν.map l := by
    rw [integral_map hk.aemeasurable sm.continuous.aestronglyMeasurable,
      integral_map hl.aemeasurable sm.continuous.aestronglyMeasurable]
    exact test G sm hc
  apply Real.measure_ext_Ioo_rat
  intro a b
  let S := Ioo (a : ℝ) (b : ℝ)
  obtain ⟨f, supp, smooth, unit⟩ :=
    (isOpen_Ioo (a := (a : ℝ)) (b := (b : ℝ))).exists_contDiff_support_eq (n := ⊤)
  let δ (j : ℕ) := 1 / ((j : ℝ) + 1)
  let g (j : ℕ) (z : ℝ) := positiveSourceTimeTransition 0 (δ j) (f z)
  have pos (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have zero {z : ℝ} (hz : z ∉ S) : f z = 0 :=
    by
      by_contra hn
      apply hz
      change z ∈ Ioo (a : ℝ) (b : ℝ)
      rwa [← supp]
  have gs (j : ℕ) : ContDiff ℝ ∞ (g j) := (positiveSourceTimeTransition_contDiff _ _).comp smooth
  have compact (j : ℕ) : HasCompactSupport (g j) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (a : ℝ)) (b := (b : ℝ)))
    intro z hz
    exact positiveSourceTimeTransition_zero (pos j)
      (zero (fun hi => hz (Ioo_subset_Icc_self hi))).le
  have ev (z : ℝ) : ∀ᶠ j : ℕ in atTop, g j z = S.indicator (1 : ℝ → ℝ) z := by
    by_cases hz : z ∈ S
    · have hf : f z ≠ 0 := by
        change z ∈ support f
        rwa [supp]
      have hp : 0 < f z := lt_of_le_of_ne (unit (mem_range_self z)).1 hf.symm
      have eventuallySmall := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hp)
      filter_upwards [eventuallySmall] with j hj
      rw [indicator_of_mem hz]
      exact positiveSourceTimeTransition_one (pos j) (by simpa only [zero_add] using hj.le)
    · exact .of_forall fun j => (positiveSourceTimeTransition_zero (pos j) (zero hz).le).trans
        (indicator_of_notMem hz _).symm
  have limit (m : Measure ℝ) [IsFiniteMeasure m] :
      Tendsto (fun j => ∫ z, g j z ∂m) atTop (𝓝 (m.real S)) := by
    rw [← integral_indicator_one (μ := m) (show MeasurableSet S from measurableSet_Ioo)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun j => (gs j).continuous.aestronglyMeasurable) (integrable_const _)
    · intro j
      exact .of_forall fun z => by
        change ‖Real.smoothTransition _‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
    · exact .of_forall fun z => (tendsto_congr' (ev z)).mpr tendsto_const_nhds
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique (limit (μ.map k)) ((limit (ν.map l)).congr
      fun j => (eqTest (g j) (gs j) (compact j)).symm))

/-- Once the actual density law agrees, both integrability and the mean of
every Borel potential profile transfer, including the normalized logarithm. -/
theorem closedLine_integral_of_equal_density_laws
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (k : X → ℝ) (l : Y → ℝ)
    (hk : Measurable k) (hl : Measurable l) (law : μ.map k = ν.map l)
    (G : ℝ → ℝ) (hG : Measurable G) :
    (Integrable (G ∘ k) μ ↔ Integrable (G ∘ l) ν) ∧
      (∫ x, G (k x) ∂μ) = ∫ y, G (l y) ∂ν := by
  constructor
  · rw [← integrable_map_measure hG.aestronglyMeasurable hk.aemeasurable, law,
      integrable_map_measure hG.aestronglyMeasurable hl.aemeasurable]
  · rw [← integral_map hk.aemeasurable hG.aestronglyMeasurable, law,
      integral_map hl.aemeasurable hG.aestronglyMeasurable]

end RicciFlow.VolumeDichotomy
