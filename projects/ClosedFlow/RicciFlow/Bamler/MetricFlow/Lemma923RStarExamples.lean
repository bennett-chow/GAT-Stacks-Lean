/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923RStar
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExportExamples
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-!
# Examples for the `r_*(α)` clause of Lemma 9.23 (margin form)

Non-vacuity of `lemma923RStarMargin` (`Lemma923RStar`; Bamler 2023, Lemma 9.23, the `r_*(α)`
clause, TeX `synthflow31-arxiv-2.tex` l.5465–5476), R-AIR20 A4, after the reviewer's consumer
(the project notes). For the constant
one-point sequence (`pointPair`, dimension `0`, `H = 0`, `I^∞ = ℝ`) at `basePoint`, with the
Definition 9.20 witness `ChartExportExamples.pointWitness` of scale `1/2`:

- `pointDensity_pos`: the density of the point mass at `basePoint` is positive;
- `pointPair_margin_hyps`: every hypothesis of the margin form holds at some `α > 0`;
- `pointPair_lemma923RStarMargin`: the headline applies, and its conclusion is used at
  `T = r_*²`.

Labels: P. No K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.RStarExamples

open RicciFlow.Geometry Lemma923Map.Examples RegularClausesExamples ChartExportExamples

attribute [local instance] borelOf

/-- `withDensity` of the zero function. -/
private theorem withDensity_eq_zero_of_forall {X : Type*} [MeasurableSpace X] (m : X → ℝ≥0∞)
    (hm : ∀ y, m y = 0) (ν : Measure X) : ν.withDensity m = 0 := by
  rw [show m = 0 from funext hm, withDensity_zero]

/-- **The density of the point mass at `basePoint` is positive** (Definition 9.11(5) on the
`0`-dimensional chart `onePointChart`: `1 = μ_0(X_0) = v(basePoint) · vol(ℝ⁰)`). -/
theorem pointDensity_pos :
    0 < nonterminalDensity (F := onePoint (univ : Set ℝ)) ordConnected_univ pointPair.conjugate
      basePoint := by
  have hs : (0 : ℝ) ∈ onePointChart.openTimes := ⟨mem_univ 0, univ_mem⟩
  have hsm : ¬ IsGreatest (univ : Set ℝ) 0 := fun h => by linarith [h.2 (mem_univ (1 : ℝ))]
  have h := comap_eq_withDensity_nonterminalDensity (F := onePoint (univ : Set ℝ))
    ordConnected_univ pointPair.conjugate onePointChart hs hsm
  by_contra hle
  have h' := h.trans (withDensity_eq_zero_of_forall _
    (fun _ => ENNReal.ofReal_eq_zero.2 (not_lt.1 hle)) _)
  have : Subsingleton onePointChart.Carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have hsub : ∀ τ, Subsingleton ((onePoint (univ : Set ℝ)).Slice τ) :=
    fun _ => inferInstanceAs (Subsingleton PUnit.{1})
  have h1 := congrArg (fun m => m univ) h'
  simp only [Measure.coe_zero, Pi.zero_apply] at h1
  rw [Measure.comap_apply (onePointChart.slice ⟨0, hs.1⟩) (Function.injective_of_subsingleton _)
    (fun _ _ => @Subsingleton.measurableSet _ _ (hsub _) _) _
    MeasurableSet.univ]
    at h1
  have himg : (onePointChart.slice ⟨0, hs.1⟩ '' univ) = univ :=
    image_univ_of_surjective fun _ =>
      ⟨(0 : EuclideanSpace ℝ (Fin 0)), @Subsingleton.elim _ (hsub _) _ _⟩
  rw [himg, measure_univ] at h1
  exact one_ne_zero h1

/-- **Every hypothesis of the margin form holds** for the one-point sequence at `basePoint`
with `pointWitness`, at some `α > 0` (`H = 0`; both margins hold since `I^∞ = ℝ`). -/
theorem pointPair_margin_hyps : ∃ α : ℝ, 0 < α ∧
    α ≤ pointWitness.scale ∧ pointWitness.scale ≤ α⁻¹ ∧ ((0 : ℝ≥0) : ℝ) ≤ α⁻¹ ∧
    ENNReal.ofReal α ≤
      liminf (fun n => regularBallVolume (P := fun _ : Option ℕ => pointPair)
        (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
        pointPair_setting.regularPartsCompatible' (some n) (pointWitness.point n)
        pointWitness.scale) atTop ∧
    (∀ᶠ n in atTop, α ≤ nonterminalDensity
      ((fun _ => ordConnected_univ : ∀ o : Option ℕ,
        ((fun _ : Option ℕ => pointPair) o).times.OrdConnected) (some n))
      ((fun _ : Option ℕ => pointPair) (some n)).conjugate (pointWitness.point n)) ∧
    (∃ s ∈ (univ : Set ℝ), s ≤ (basePoint.time : ℝ) - α) ∧
    (∃ s ∈ (univ : Set ℝ), (basePoint.time : ℝ) + α ≤ s) := by
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, ENNReal.ofReal κ ≤
      regularBallVolume (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' (some n)
        (pointWitness.point n) pointWitness.scale :=
    ⟨_, ENNReal.ofReal_pos.1 volume_zero_ofReal_pos, fun _ => pointPair_regularClauses.2.2.2⟩
  have hv := pointDensity_pos
  set α := min (1 / 2 : ℝ) (min κ (nonterminalDensity (F := onePoint (univ : Set ℝ))
    ordConnected_univ pointPair.conjugate basePoint)) with hαdef
  have hα : 0 < α := lt_min (by norm_num) (lt_min hκ0 hv)
  have hαh : α ≤ 1 / 2 := min_le_left _ _
  have hακ : α ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hαv : α ≤ nonterminalDensity (F := onePoint (univ : Set ℝ)) ordConnected_univ
      pointPair.conjugate basePoint := (min_le_right _ _).trans (min_le_right _ _)
  have hinv : (1 / 2 : ℝ)⁻¹ ≤ α⁻¹ := inv_anti₀ hα hαh
  norm_num at hinv
  have hh : (1 / 2 : ℝ) ≤ α⁻¹ := by linarith
  refine ⟨α, hα, hαh, hh, ?_, ?_,
    Eventually.of_forall fun _ => hαv, ⟨_, mem_univ _, le_rfl⟩, ⟨_, mem_univ _, le_rfl⟩⟩
  · rw [NNReal.coe_zero]
    exact (inv_pos.2 hα).le
  · exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n =>
      (ENNReal.ofReal_le_ofReal hακ).trans (hκ n))

/-- **`lemma923RStarMargin` applies to the one-point sequence**, and its conclusion is used at
`T = r_*²`: `basePoint` is regular and `P°(basePoint; r_*, -r_*², r_*²)` is unscathed in `R^∞`
and lies in `R*`. -/
theorem pointPair_lemma923RStarMargin : ∃ rStar : ℝ, 0 < rStar ∧
    ∃ h : basePoint ∈ pointPair.flow.regularPart,
      (regularSpacetime (P := fun _ : Option ℕ => pointPair) (fun _ => ordConnected_univ)
        (fun _ => nontrivial_univ) pointPair_setting.regularPartsCompatible' none).IsOpenUnscathed
        ⟨basePoint, h⟩ rStar (rStar ^ 2) (rStar ^ 2) ∧
      Subtype.val '' (regularSpacetime (P := fun _ : Option ℕ => pointPair)
        (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
        pointPair_setting.regularPartsCompatible' none).openParabolicNbhd ⟨basePoint, h⟩ rStar
          (rStar ^ 2) (rStar ^ 2) ⊆ smoothSet pointCorrespondence univ
            (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
            pointPair_setting.regularPartsCompatible' := by
  obtain ⟨α, hα, h1, h2, h3, h4, h5, hm₀, hm₁⟩ := pointPair_margin_hyps
  obtain ⟨rStar, hr, h⟩ := lemma923RStarMargin.{0, 0} 0 α hα
  obtain ⟨hreg, hP⟩ := h (fun _ : Option ℕ => pointPair) pointCorrespondence univ pointPair_setting
    (fun _ => ordConnected_univ) (fun _ => nontrivial_univ)
    pointPair_setting.regularPartsCompatible' basePoint pointWitness h1 h2 h3 h4 h5 hm₀ hm₁
  have hr2 : 0 < rStar ^ 2 := pow_pos hr 2
  exact ⟨rStar, hr, hreg, hP (rStar ^ 2) ⟨hr2, le_rfl⟩ ⟨_, mem_univ _, le_rfl⟩⟩

end Bamler.MetricFlow.SmoothConvergence.RStarExamples

end
