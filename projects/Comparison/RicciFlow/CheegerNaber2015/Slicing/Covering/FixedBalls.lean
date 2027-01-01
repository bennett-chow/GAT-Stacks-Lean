/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Splitting.Restriction

/-!
# Uniform restriction to balls of radius bounded away from zero

A single shifted Bishop–Gromov bound controls both the wedge comparison on
fixed-size balls and the identity correction for radii up to one in Theorem 1.23.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

/-- Relative comparison from the original two-ball to every recentered ball
of radius at least ρ around the unit ball. The loss is dimension dependent. -/
theorem exists_slicing_fixed_ball_volume_ratio (hn : 0 < Module.finrank ℝ E)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (p : M),
      ricciBoundedBelowOn g (riemannianBallOf g p 3) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ r : ℝ, ρ ≤ r →
        riemannianVolumeMeasure I M g (riemannianBallOf g p 2) ≤
          ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1)
  let d := V 2 / V 1 * (V 2 / V ρ)
  refine ⟨max 1 d, le_max_left _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic x hx r hρr
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have h := riemannianBall_volume_le_shifted_hyperbolic_ratio g hg p
    (q := 1) (r := 1) (R := 2) (ρ := ρ) (by norm_num) (by norm_num) (by norm_num) hρ
    (by linarith) (by convert hRic using 1 <;> norm_num)
    (show x ∈ riemannianClosedBallOf g p 1 from
      (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx).le)
  simp only [mul_one] at h
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 d))
    (measure_mono (riemannianBallOf_mono g x hρr)))

/-- Every sufficiently accurate splitting remains an ε-splitting on all
recentered balls of radius in [ρ,1], including the outer endpoint. -/
theorem exists_slicing_fixed_ball_splitting (hn : 0 < Module.finrank ℝ E)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (p : M),
      ricciBoundedBelowOn g (riemannianBallOf g p 3) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      ∀ {k : ℕ} (u : Fin k → M → ℝ) {δ : ℝ}, IsComponentSplittingOnBall g u p 2 δ → δ ≤ τ →
      ∀ x ∈ riemannianBallOf g p 1, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
        IsComponentSplittingOnBall g u x r ε := by
  obtain ⟨D, hD, hratio⟩ := exists_slicing_fixed_ball_volume_ratio (I := I) hn hρ hρ1
  have hD0 := zero_lt_one.trans_le hD
  let τ := min ε (ε / (2 * D))
  have hτ : 0 < τ := lt_min hε (by positivity)
  have hτε : τ ≤ ε := min_le_left _ _
  refine ⟨τ, hτ, hτε, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k u δ hu hδ x hx r hρr hr1
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hr := hρ.trans_le hρr
  have hδε := hδ.trans hτε
  have hscaled := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp (hδ.trans (min_le_right _ _))
  have hprod : D * δ ≤ ε / 2 := by linarith
  have hsmall : D * δ ^ 2 < ε ^ 2 := by
    calc
      D * δ ^ 2 = (D * δ) * δ := by ring
      _ ≤ (ε / 2) * ε := mul_le_mul hprod hδε hu.tolerance_pos.le (half_pos hε).le
      _ < _ := by nlinarith [sq_pos_of_pos hε]
  have hsub : riemannianBallOf g x r ⊆ riemannianBallOf g p 2 := by
    intro y hy
    have hsum := ENNReal.add_lt_add (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx)
      (show riemannianEDistOf g x y < ENNReal.ofReal r from hy)
    rw [← ENNReal.ofReal_add (by norm_num) hr.le] at hsum
    exact (riemannianEDistOf_triangle g p x y).trans_lt (hsum.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith : 1 + r ≤ 2)))
  obtain ⟨h0, hf⟩ := riemannianBall_volume_ne_zero_ne_top g hg x hr
  exact hu.of_subset_of_mass_le hr (by linarith) hε hδε hD0.le hsmall hsub h0 hf
    (hratio M g hg p hRic x hx r hρr)

end DifferentialGeometry
