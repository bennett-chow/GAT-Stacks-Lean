/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeObservation

/-! # Bounded Lipschitz probes approximating the squared distance

The second moment itself is unbounded and is not a weak convergence
test. Clipping distance first gives bounded Lipschitz tests. Each such
expectation is below the full moment, and they converge to the full
moment whenever the latter exists. -/
open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section

/-- Square of distance truncated at the radius `B`. -/
def clippedDistanceSquare (B : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => (min ‖x‖ (B : ℝ)) ^ 2)
    ((continuous_norm.min continuous_const).pow 2) ((B : ℝ) ^ 2) fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_min (norm_nonneg _) B.coe_nonneg) (min_le_right ..) _

theorem lipschitzWith_clippedDistanceSquare (B : ℝ≥0) :
    LipschitzWith (2 * B) (clippedDistanceSquare B) := by
  let f := fun x : ℝ => min ‖x‖ (B : ℝ)
  have h : LipschitzWith 1 f := lipschitzWith_one_norm.min_const B
  have hp (x : ℝ) : 0 ≤ f x := le_min (norm_nonneg _) B.coe_nonneg
  have hb (x : ℝ) : f x ≤ B := min_le_right ..
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |f x ^ 2 - f y ^ 2| ≤ ((2 * B : ℝ≥0) : ℝ) * |x - y|
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hp _) (hp _))]
  have hxy : |f x - f y| ≤ |x - y| := by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using h.dist_le_mul x y
  have hsum : f x + f y ≤ 2 * (B : ℝ) := by linarith [hb x, hb y]
  simpa [mul_comm] using mul_le_mul hsum hxy (abs_nonneg _) (by positivity : 0 ≤ 2 * (B : ℝ))

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

private theorem clip_le_sq (B : ℝ≥0) (x : ℝ) (hx : 0 ≤ x) :
    clippedDistanceSquare B x ≤ x ^ 2 := by
  change min ‖x‖ (B : ℝ) ^ 2 ≤ x ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  exact pow_le_pow_left₀ (le_min hx B.coe_nonneg) (min_le_left ..) _

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Every bounded observation in the truncating family has expectation
at most the actual mean squared intersample distance. -/
theorem pairDistanceProbe_clipped_le_secondMoment (μ : ProbabilityMeasure X)
    (hi : Integrable (fun z : X × X => dist z.1 z.2 ^ 2) (μ.prod μ)) (B : ℝ≥0) :
    pairDistanceProbe (clippedDistanceSquare B) 1 μ ≤
      ∫ z : X × X, dist z.1 z.2 ^ 2 ∂(μ.prod μ) := by
  apply integral_mono_of_nonneg _ hi
  · exact ae_of_all _ fun z => by simpa using clip_le_sq B (dist z.1 z.2) dist_nonneg
  · exact ae_of_all _ fun _ => sq_nonneg _

/-- No moment control of neighboring weakly convergent flows is needed:
only the individual candidate model's finite second moment enters here. -/
theorem tendsto_pairDistanceProbe_clipped (μ : ProbabilityMeasure X)
    (hi : Integrable (fun z : X × X => dist z.1 z.2 ^ 2) (μ.prod μ)) :
    Tendsto (fun n : ℕ => pairDistanceProbe (clippedDistanceSquare n) 1 μ) atTop
      (𝓝 (∫ z : X × X, dist z.1 z.2 ^ 2 ∂(μ.prod μ))) := by
  apply tendsto_integral_of_dominated_convergence (fun z : X × X => dist z.1 z.2 ^ 2)
  · exact fun n => ((clippedDistanceSquare n).continuous.comp
      (continuous_const.mul (continuous_fst.dist continuous_snd))).aestronglyMeasurable
  · exact hi
  · intro n
    exact ae_of_all _ fun z => by
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ clippedDistanceSquare n (dist z.1 z.2)
        from sq_nonneg _)]
      exact clip_le_sq n _ dist_nonneg
  · apply ae_of_all
    intro z
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ n : ℕ in atTop, dist z.1 z.2 ≤ n :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [he] with n hn
    change _ = min ‖1 * dist z.1 z.2‖ ((n : ℝ≥0) : ℝ) ^ 2
    simp [min_eq_left hn, abs_of_nonneg dist_nonneg]

end
end BryantBlueprint.SphericalEnd
