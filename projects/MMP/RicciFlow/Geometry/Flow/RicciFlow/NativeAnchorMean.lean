/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Thickening
import RicciFlow.Geometry.Flow.RicciFlow.NativeUniformTranslation

/-! # Anchoring a translated potential mean -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Volume domination at scale t times the volume of the
comparison ball has no factor of t left. -/
def nativeAnchorMeanContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (π : Measure E) (C : ℝ), nativeDiscLaw ρ π C →
    ∀ (v : E → ℝ) (p x : E) (J t e : ℝ), 0 ≤ J → 0 < t → dist x p ≤ J * t →
    let B := Metric.ball p (t * (J + 1))
    Measurable v → (∃ M : ℝ, ∀ z ∈ B, |v z| ≤ M) →
    (∀ z ∈ B, v p ≤ Real.circleAverage (fun c : ℂ => v (p + c • (z - p))) 0 1) →
    (∀ z ∈ B, v z ≤ v p + e) →
    v p + e - (∫ w, v (x + t • w) ∂π) ∈
      Icc 0 (C * ρ.real (Metric.ball 0 (J + 1)) * e)

open Metric

/-- Test the nonnegative deficit against the translated law.
The enlarged volume has exactly the inverse dilation exponent
needed to remove the density cost. -/
theorem native_anchor_mean : nativeAnchorMeanContract := by
  intro E _ _ _ _ _ ρ _ π C hπ v p x J t e hJ ht hx B hv hb hc hu
  have hp : IsProbabilityMeasure π := hπ.2.1
  have hC := hπ.1
  let T := fun w : E => x + t • w
  let μ := π.map T
  let σ := ρ.restrict B
  let L := (t ^ Module.finrank ℝ E)⁻¹ * C
  have hL : 0 ≤ L := by unfold L; positivity
  have hm : Measurable T := by unfold T; fun_prop
  have hm' : IsProbabilityMeasure μ := by
    exact ⟨by unfold μ; rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hσ : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hd : μ ≤ ENNReal.ofReal L • σ := by
    have h := hπ.2.2.2.2.2.1 x (t : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
    apply h.trans
    have hsub : ball x t ⊆ B := by
      intro z hz
      exact mem_ball.mpr ((dist_triangle z x p).trans_lt
        (by nlinarith only [mem_ball.mp hz, hx]))
    intro X
    rw [Measure.smul_apply, Measure.smul_apply]
    exact mul_le_mul_right (Measure.restrict_mono hsub le_rfl X) _
  have hb' := native_ball_mean ρ v p (t * (J + 1)) (by positivity) hv hb hc
  obtain ⟨M, hM⟩ := hb
  have hz : ∀ᵐ z ∂σ, z ∈ B := ae_restrict_mem measurableSet_ball
  have hi : Integrable v σ := Integrable.of_bound hv.aestronglyMeasurable M
    (hz.mono fun z h => (Real.norm_eq_abs _).trans_le (hM z h))
  let A := v p + e
  have hpos : ∀ᵐ z ∂σ, 0 ≤ A - v z := hz.mono fun z h => sub_nonneg.mpr (hu z h)
  have hpos' := Measure.ae_smul_measure hpos (ENNReal.ofReal L)
  have he : (∫ z, A - v z ∂μ) = v p + e - ∫ w, v (x + t • w) ∂π := by
    rw [integral_sub (integrable_const _) (hi.of_measure_le_smul ENNReal.ofReal_ne_top hd),
      integral_const, probReal_univ, one_smul]
    exact congrArg (A - ·) (integral_map hm.aemeasurable hv.aestronglyMeasurable)
  rw [← he]
  refine ⟨integral_nonneg_of_ae (hpos'.filter_mono (ae_mono hd)), ?_⟩
  have hvol : ρ.real B = t ^ Module.finrank ℝ E * ρ.real (ball 0 (J + 1)) := by
    unfold B
    rw [measureReal_def, Measure.addHaar_ball_mul_of_pos ρ p ht (J + 1), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hh : (∫ z, A - v z ∂σ) ≤ ρ.real B * e := by
    rw [integral_sub (integrable_const _) hi, integral_const, smul_eq_mul]
    have hmass : σ.real univ = ρ.real B := by simp [σ, measureReal_def]
    rw [hmass]
    change ρ.real B * v p ≤ ∫ z, v z ∂σ at hb'
    unfold A
    linarith only [hb']
  calc
    _ ≤ ∫ z, A - v z ∂(ENNReal.ofReal L • σ) :=
      integral_mono_measure hd hpos'
        (((integrable_const A).sub hi).smul_measure ENNReal.ofReal_ne_top)
    _ = L * ∫ z, A - v z ∂σ := by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hL]
    _ ≤ L * (ρ.real B * e) := mul_le_mul_of_nonneg_left hh hL
    _ = _ := by rw [hvol]; unfold L; field_simp

end DifferentialGeometry.PDE.RicciFlow
end
