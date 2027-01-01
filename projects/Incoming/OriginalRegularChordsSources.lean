/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRegularChords
import OriginalBallMeanSources

/-! # Almost every chart chord stays regular -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A single nonvanishing witness in the ball suffices. The
exceptional set of pairs is measured in the product chart volume. -/
def nativeAeRegularChordsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y : E) (r : ℝ) (f : E → ℂ), AnalyticOnNhd ℂ f (Metric.closedBall y r) →
    (∃ p ∈ Metric.ball y r, f p ≠ 0) →
    let ν := ρ.restrict (Metric.ball y r)
    ∀ᵐ a ∂ν.prod ν, ∀ t ∈ Icc (0 : ℝ) 1,
      a.1 + (t : ℂ) • (a.2 - a.1) ∈ Metric.ball y r ∧
      f (a.1 + (t : ℂ) • (a.2 - a.1)) ≠ 0

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def chordsIn (U : Set E) : Set (E × E) :=
  {a | ∀ t ∈ Icc (0 : ℝ) 1, a.1 + (t : ℂ) • (a.2 - a.1) ∈ U}

private theorem open_chords {U : Set E} (hu : IsOpen U) : IsOpen (chordsIn U) := by
  let path := fun b : (E × E) × Icc (0 : ℝ) 1 =>
    b.1.1 + (b.2.val : ℂ) • (b.1.2 - b.1.1)
  have hc := isClosedMap_fst_of_compactSpace _ (hu.isClosed_compl.preimage
    (show Continuous path by unfold path; fun_prop))
  have he : chordsIn U = (Prod.fst '' (path ⁻¹' Uᶜ))ᶜ := by
    ext a
    simp [chordsIn, path]
  rw [he]
  exact hc.isOpen_compl

private def regularPart (y : E) (r : ℝ) (f : E → ℂ) : Set E :=
  {x | x ∈ ball y r ∧ f x ≠ 0}

private theorem regular_open {y : E} {r : ℝ} {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall y r)) : IsOpen (regularPart y r f) :=
  (hf.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
    isClosed_singleton.isOpen_compl

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

private theorem almost_chord (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    {y : E} {r : ℝ} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall y r))
    (p : E) (hp : p ∈ ball y r) (hfp : f p ≠ 0) :
    ∀ᵐ q ∂ρ.restrict (ball y r), (p, q) ∈ chordsIn (regularPart y r f) := by
  let S := chordsIn (regularPart y r f)
  let B := {q | q ∈ ball y r ∧ (p, q) ∉ S}
  have hB : MeasurableSet B := measurableSet_ball.inter
    ((open_chords (regular_open hf)).preimage
      (continuous_const.prodMk continuous_id)).measurableSet.compl
  let v := B.indicator (fun _ => (-1 : ℝ))
  have hv : Measurable v := measurable_const.indicator hB
  have hpS : (p, p) ∈ S := by
    intro t _
    simpa [regularPart] using And.intro hp hfp
  have hvp : v p = 0 := indicator_of_notMem (fun (h : p ∈ B) => h.2 hpS) _
  have hphase (x : E) : Real.circleAverage (fun z : ℂ => v (p + z • (x - p))) 0 1 = 0 := by
    rw [← Real.circleAverage_const (0 : ℝ) 0 1]
    apply Real.circleAverage_congr_codiscreteWithin _ one_ne_zero
    rw [abs_one]
    filter_upwards [native_regular_chords y r f hf p hp hfp (x - p)] with z hz
    apply indicator_of_notMem
    rintro ⟨hq, hbad⟩
    apply hbad
    intro t ht
    have hline := (convex_ball y r).add_smul_sub_mem hp hq ht
    change p + (t : ℂ) • (p + z • (x - p) - p) ∈ regularPart y r f
    refine ⟨hline, ?_⟩
    rw [add_sub_cancel_left, ← mul_smul]
    exact hz hq t ht
  have hr : 0 < r := (dist_nonneg.trans_lt (mem_ball.mp hp))
  have hsub : B ⊆ ball p (2 * r) := by
    intro x hx
    rw [mem_ball]
    linarith only [dist_triangle x y p, mem_ball.mp hx.1, mem_ball.mp hp, dist_comm y p]
  have hb : ∃ C : ℝ, ∀ x ∈ ball p (2 * r), |v x| ≤ C := by
    refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ B <;> simp [v, hx]
  have h := native_ball_mean ρ v p (2 * r) (by positivity) hv hb
    (fun x _ => by rw [hvp, hphase])
  unfold v at h hvp
  rw [hvp, mul_zero, integral_indicator_const _ hB, smul_eq_mul, measureReal_restrict_apply hB,
    inter_eq_left.mpr hsub] at h
  have hz : ρ B = 0 := (measureReal_eq_zero_iff
    ((measure_mono hsub).trans_lt measure_ball_lt_top).ne).mp
      (le_antisymm (by linarith only [h]) measureReal_nonneg)
  rw [ae_iff, Measure.restrict_apply' measurableSet_ball, inter_comm]
  exact hz

/-- First use the chord endpoint to recover the full-measure regular
locus. Then apply the same argument at almost every first endpoint. -/
theorem native_ae_regular_chords : nativeAeRegularChordsContract := by
  intro X _ _ _ _ _ ρ _ y r f hf h ν
  obtain ⟨p, hp, hfp⟩ := h
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  refine (Measure.ae_prod_iff_ae_ae (open_chords (regular_open hf)).measurableSet).mpr ?_
  filter_upwards [almost_chord ρ hf p hp hfp] with x hx
  have hr : x ∈ regularPart y r f := by
    simpa using hx 1 (right_mem_Icc.mpr zero_le_one)
  exact almost_chord ρ hf x hr.1 hr.2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_ae_regular_chords))

end DifferentialGeometry.PDE.RicciFlow
end
