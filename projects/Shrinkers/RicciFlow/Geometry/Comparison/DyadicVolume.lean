/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.DyadicScale
import DifferentialGeometry.Geometry.Comparison.Volume.CompactSmallBall
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# A radius with volume doubling and controlled normalized volume

On a compact smooth Riemannian manifold of positive dimension, every
positive radius has a smaller positive radius with doubling factor `3^n`
and no larger normalized ball volume. The actual metric supplies the
small-ball volume lower bound needed by the dyadic selection argument.
No curvature bound, flow, or doubling hypothesis is used.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- Every positive radius has a smaller positive radius with dimensional
volume doubling and normalized volume no larger than at the original radius.
All balls and volumes are those of the supplied smooth metric. -/
theorem exists_volume_doubling_radius
    (g : SmoothRiemannianMetric I M) (hn : 0 < Module.finrank ℝ E)
    (x : M) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
      (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g x ρ) ≤
        (3 : ℝ) ^ Module.finrank ℝ E *
          (riemannianVolumeMeasure (I := I) (M := M) g).real
            (riemannianBallOf g x (ρ / 2)) ∧
      (riemannianVolumeMeasure (I := I) (M := M) g).real (riemannianBallOf g x ρ) /
          ρ ^ Module.finrank ℝ E ≤
        (riemannianVolumeMeasure (I := I) (M := M) g).real
            (riemannianBallOf g x ρ₀) / ρ₀ ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let r : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * ρ₀
  let V : ℕ → ℝ := fun j => μ.real (riemannianBallOf g x (r j))
  let W : ℕ → ℝ := fun j => V j / (r j) ^ n
  have hr (j : ℕ) : 0 < r j := mul_pos (pow_pos (by norm_num) j) hρ₀
  have hrle (j : ℕ) : r j ≤ ρ₀ :=
    mul_le_of_le_one_left hρ₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hrsucc (j : ℕ) : r (j + 1) = r j / 2 := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have hrlim : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ρ₀
  obtain ⟨δ, κ, hδ, hκ, hvol⟩ := exists_uniform_small_ball_volume_lower_bound g
  have hlow : ∀ᶠ j : ℕ in Filter.atTop, κ ≤ W j := by
    filter_upwards [hrlim.eventually_lt_const hδ] with j hj
    have hv := hvol x (r j) (hr j) hj.le
    have hvreal := ENNReal.toReal_mono (measure_ne_top μ _) hv
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hκ.le,
      ENNReal.toReal_ofReal (hr j).le] at hvreal
    exact (le_div_iff₀ (pow_pos (hr j) n)).2 hvreal
  have hq : (2 / 3 : ℝ) ^ n < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hn)
  obtain ⟨j, hjdrop, hjbase⟩ := DifferentialGeometry.Analysis.Calculus.exists_drop_lower W
    (q := (2 / 3 : ℝ) ^ n) (by positivity) hq
    (fun k => div_nonneg ENNReal.toReal_nonneg (pow_nonneg (hr k).le n)) hκ hlow
  refine ⟨r j, hr j, hrle j, ?_, ?_⟩
  · have hrn : 0 < (r j) ^ n := pow_pos (hr j) n
    have htwo : 0 < (2 : ℝ) ^ n := by positivity
    have hthree : 0 < (3 : ℝ) ^ n := by positivity
    have hsuc : (r (j + 1)) ^ n = (r j) ^ n / (2 : ℝ) ^ n := by
      rw [hrsucc, div_pow]
    have hdrop : ((2 : ℝ) ^ n / (3 : ℝ) ^ n) * (V j / (r j) ^ n) <
        V (j + 1) / ((r j) ^ n / (2 : ℝ) ^ n) := by
      simpa only [W, hsuc, div_pow] using hjdrop
    have hcross := (div_lt_div_iff₀ hthree (div_pos hrn htwo)).1
      (show (2 : ℝ) ^ n * (V j / (r j) ^ n) / (3 : ℝ) ^ n <
        V (j + 1) / ((r j) ^ n / (2 : ℝ) ^ n) from by
          simpa only [div_mul_eq_mul_div] using hdrop)
    have hcancel : ((2 : ℝ) ^ n * (V j / (r j) ^ n)) *
        ((r j) ^ n / (2 : ℝ) ^ n) = V j := by
      field_simp [hrn.ne', htwo.ne']
    rw [hcancel] at hcross
    have hV : V j ≤ (3 : ℝ) ^ n * V (j + 1) := by
      simpa only [mul_comm] using hcross.le
    simpa only [V, μ, n, hrsucc] using hV
  · simpa only [W, V, r, μ, n, pow_zero, one_mul] using hjbase

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
