/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingWeakStrongRealization
import CheegerColdingNaber.Topology.DoubleApproximation

/-! Strong--weak pairings through the same original varying probability maps. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- A scalar-weak sequence with sharp limiting norm bound pairs continuously
with any bounded scalar-weak sequence through the same original probability maps. -/
theorem tendsto_inner_of_varying_strong_weak_tests
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (u v : ∀ i, Lp ℝ 2 (μs i : Measure (X i))) (f g : Lp ℝ 2 (ν : Measure Z))
    (hu : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, u i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, f z * T z ∂(ν : Measure Z))))
    (hunorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖u i‖ ^ 2 ≤ ‖f‖ ^ 2 + ε)
    (hv : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, v i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, g z * T z ∂(ν : Measure Z))))
    (hvnorm : ∃ B : ℝ, ∀ᶠ i in atTop, ‖v i‖ ≤ B) :
    Tendsto (fun i => inner ℝ (u i) (v i)) atTop (𝓝 (inner ℝ f g)) := by
  obtain ⟨F, hF, herr⟩ :=
    exists_mean_square_realization_of_weak_tests_and_sharp_norm μs e hμ u f hu hunorm
  obtain ⟨B, hB⟩ := hvnorm
  let D := |B| + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hbound : ∀ᶠ i in atTop, ‖v i‖ ≤ D :=
    hB.mono fun i hi => hi.trans (by dsimp only [D]; linarith [le_abs_self B])
  let P (m : ℕ) := ContinuousMap.toLp 2 (ν : Measure Z) ℝ (F m)
  let Q (m i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ ((F m).comp (e i))
  have htest (m : ℕ) : Tendsto (fun i => inner ℝ (v i) (Q m i)) atTop
      (𝓝 (inner ℝ g (P m))) := by
    simpa only [Q, P, inner_continuous_toLp_eq_integral, ContinuousMap.comp_apply] using hv (F m)
  have hlimit : Tendsto (fun m => inner ℝ g (P m)) atTop (𝓝 (inner ℝ g f)) :=
    tendsto_const_nhds.inner hF
  have hresult : Tendsto (fun i => inner ℝ (v i) (u i)) atTop (𝓝 (inner ℝ g f)) := by
    apply Filter.tendsto_of_double_approximation htest hlimit
    intro ε hε
    have hp : 0 < ε / (2 * D) := div_pos hε (by positivity)
    filter_upwards [herr ((ε / (2 * D)) ^ 2) (sq_pos_of_pos hp)] with m hm
    filter_upwards [hm, hbound] with i hi hvi
    have heq : ENNReal.ofReal (‖u i - Q m i‖ ^ 2) =
        ∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i)) := by
      rw [Lp.ofReal_norm_sub_sq_eq_lintegral]
      apply lintegral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
        (𝕜 := ℝ) ((F m).comp (e i))] with x hx
      change Q m i x = F m (e i x) at hx
      rw [hx]
    have hs : ‖u i - Q m i‖ ^ 2 ≤ (ε / (2 * D)) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (heq.trans_le hi)
    have hn : ‖u i - Q m i‖ ≤ ε / (2 * D) := by
      nlinarith [norm_nonneg (u i - Q m i)]
    rw [Real.dist_eq, ← inner_sub_right]
    apply (abs_real_inner_le_norm _ _).trans_lt
    calc
      ‖v i‖ * ‖u i - Q m i‖ ≤ D * (ε / (2 * D)) :=
        mul_le_mul hvi hn (norm_nonneg _) hD.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  simpa only [real_inner_comm] using hresult
end MeasureTheory
