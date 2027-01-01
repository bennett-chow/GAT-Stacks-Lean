/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartOverlap
import OriginalChordMeasureSources

/-! # Logarithmic control of chart overlaps -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Choose the center before either probability. The trace is controlled
on the inner ball by the deficit on the doubled ball. C can absorb
all fixed chart factors, including the ratio of radii to r. -/
def nativeChordOverlapContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (v : E → ℝ) (r K e : ℝ), 0 < r → r < 1 → 1 < K → K * r ≤ Real.sqrt r →
    0 ≤ e → Measurable v → (∃ B : ℝ, ∀ x, ‖x‖ ≤ Real.sqrt r → |v x| ≤ B) →
    UpperSemicontinuousOn v (Metric.closedBall 0 (Real.sqrt r)) →
    (∀ d : E, ‖d‖ = 1 → ∀ z : ℂ, r < ‖z‖ → ‖z‖ < Real.sqrt r →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), CircleIntegrable (fun w => v (w • d)) z t ∧
        v (z • d) ≤ Real.circleAverage (fun w => v (w • d)) z t) →
    (∀ y, ‖y‖ ≤ r → ∀ x ∈ Metric.ball y ((K - 1) * r), v y ≤
      Real.circleAverage (fun z : ℂ => v (y + z • (x - y))) 0 1) →
    (∀ x, ‖x‖ ≤ Real.sqrt r → v x ≤ v 0 + e) →
    ∃ y : E, ‖y‖ ≤ r ∧ (∀ x, ‖x‖ ≤ r → v x ≤ v y) ∧
      let A := v y + 2 * Real.log K * e / (-Real.log r)
      let s := (K - 1) * r / 2
      let B := Metric.ball y s
      let U := Metric.ball y ((K - 1) * r)
      let σ := ρ.restrict B
      let m := ρ.real B
      let J := (2 : ℝ) ^ Module.finrank ℝ E
      ∀ (u T : E → ℝ) (f : E → ℂ) (C : ℝ) (μ ν : Measure E)
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν], 0 ≤ C →
        AnalyticOnNhd ℂ f (Metric.closedBall y s) → (∃ p ∈ B, f p ≠ 0) →
        Measurable u → Integrable u σ → Measurable T → (∀ᵐ x ∂σ, 0 ≤ T x) → Integrable T σ →
        (∀ p q : E, (∀ t ∈ Icc (0 : ℝ) 1,
            p + (t : ℂ) • (q - p) ∈ B ∧ f (p + (t : ℂ) • (q - p)) ≠ 0) →
          (u q - u p) ^ 2 ≤ C * r ^ 2 * ∫ t in Icc (0 : ℝ) 1, T (p + (t : ℂ) • (q - p))) →
        r ^ 2 * (∫ z, T z ∂σ) ≤ C * ∫ z in U, |v z - A| ∂ρ →
        μ ≤ ENNReal.ofReal (C / m) • σ → ν ≤ ENNReal.ofReal (C / m) • σ →
        |(∫ x, v x ∂ν) - ∫ x, v x ∂μ| * (-Real.log r) ≤ C * J * (2 * Real.log K * e) ∧
        ((∫ x, u x ∂ν) - ∫ x, u x ∂μ) ^ 2 * (-Real.log r) ≤
          C ^ 4 * J ^ 2 * (2 * Real.log K * e)

private theorem overlap_cancel {m L C J r a b i d z : ℝ} (hm : 0 < m)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hd : d * L ≤ J * m * z) (ht : r ^ 2 * i ≤ C * d)
    (ha : a ≤ C / m * d) (hb : b ≤ (C / m) ^ 2 * (C * r ^ 2 * (J * m) * i)) :
    a * L ≤ C * J * z ∧ b * L ≤ C ^ 4 * J ^ 2 * z := by
  constructor
  · calc
      _ ≤ C / m * d * L := mul_le_mul_of_nonneg_right ha hL
      _ = C / m * (d * L) := mul_assoc _ _ _
      _ ≤ C / m * (J * m * z) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp
  · have hi : r ^ 2 * i * L ≤ C * (J * m * z) := by
      refine (mul_le_mul_of_nonneg_right ht hL).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hd hC
    calc
      _ ≤ (C / m) ^ 2 * (C * r ^ 2 * (J * m) * i) * L :=
        mul_le_mul_of_nonneg_right hb hL
      _ = ((C / m) ^ 2 * C * (J * m)) * (r ^ 2 * i * L) := by ring
      _ ≤ ((C / m) ^ 2 * C * (J * m)) * (C * (J * m * z)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by field_simp

/-- Fix the maximizer using only v. Enlarge once for the trace,
then cancel both inverse volumes against the chord and mean estimates. -/
theorem native_chord_overlap : nativeChordOverlapContract := by
  intro E _ _ _ _ _ ρ _ v r K e hr hr1 hK hR he hv hb hsc hm hu ho
  obtain ⟨y, hy, hmax, hup, hdef⟩ :=
    native_chart_deficit ρ v r K e hr hr1 hK hR he hv hb hsc hm hu ho
  refine ⟨y, hy, hmax, ?_⟩
  intro A s B U σ m J u T f C μ ν _ _ hC hf hw hmu hi hT ht hti hlen htr hμ hν
  have hs : 0 < s := half_pos (mul_pos (sub_pos.mpr hK) hr)
  have hB : B ⊆ U := Metric.ball_subset_ball (half_le_self (mul_pos (sub_pos.mpr hK) hr).le)
  have hσ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hU : IsFiniteMeasure (ρ.restrict U) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hmass : 0 < m :=
    ENNReal.toReal_pos (Metric.measure_ball_pos ρ y hs).ne' measure_ball_ne_top
  have hvol : ρ.real U = J * m := by
    unfold U
    rw [measureReal_def, show (K - 1) * r = 2 * s by unfold s; ring,
      Measure.addHaar_ball_mul_of_pos ρ y zero_lt_two s, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← Measure.addHaar_ball_center ρ y s]
    rfl
  have hsub : σ ≤ ρ.restrict U := Measure.restrict_mono hB le_rfl
  have hae : ∀ᵐ x ∂ρ.restrict U, x ∈ U := ae_restrict_mem Metric.isOpen_ball.measurableSet
  obtain ⟨M, hM⟩ := hb
  have hvi : Integrable v (ρ.restrict U) := by
    refine Integrable.of_bound hv.aestronglyMeasurable M (hae.mono fun x hx => ?_)
    rw [Real.norm_eq_abs]
    apply hM x
    apply le_trans _ hR
    have hxy := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at hxy
    linarith only [hy, hxy, norm_sub_norm_le x y]
  have hle : ∀ᵐ x ∂σ, v x ≤ A :=
    (hae.filter_mono (ae_mono hsub)).mono fun x hx => hup x hx
  obtain ⟨hj, hpair⟩ := native_integrated_chords ρ y s f hf hw u T (C * r ^ 2)
    hmu hT (by positivity) ht hti hlen
  obtain ⟨ha, hb'⟩ := native_chart_overlap σ μ ν (C / m) A u v (by positivity)
    hμ hν hi (hvi.mono_measure hsub) hle hj
  have hd : (∫ x in U, |v x - A| ∂ρ) * (-Real.log r) ≤ J * m * (2 * Real.log K * e) :=
    hvol ▸ hdef
  refine overlap_cancel hmass (neg_nonneg.mpr (Real.log_neg hr hr1).le) hC
    (by unfold J; positivity) hd htr (ha.trans ?_) (hb'.trans ?_)
  · exact mul_le_mul_of_nonneg_left (integral_mono_measure hsub
      (ae_of_all _ fun x => abs_nonneg (v x - A)) (hvi.sub (integrable_const A)).abs)
      (by positivity)
  · exact mul_le_mul_of_nonneg_left hpair (sq_nonneg _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chord_overlap))

end DifferentialGeometry.PDE.RicciFlow
end
