/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Splitting.Restriction
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison

/-! Uniform restriction of actual component splitting away from radius zero. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- For radii bounded below by a fixed positive number, one tolerance before
all geometric data transfers the original two-ball splitting to every recentered
ball in the half-radius range. Relative comparison supplies all mass losses. -/
theorem exists_pos_recentered_componentSplitting_tolerance
    (hn : 0 < Module.finrank ℝ E) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    ricciBoundedBelowOn g (riemannianBallOf g o 3)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
    ∀ {k : ℕ} (v : Fin k → M → ℝ), IsComponentSplittingOnBall g v o 2 δ →
    ∀ x ∈ riemannianBallOf g o 1, ∀ r : ℝ, ρ ≤ r → r ≤ 1 / 2 →
      IsComponentSplittingOnBall g v x r ε := by
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1)
  let D := (V 2 / V 1) * (V 2 / V ρ)
  have hV1 : 0 < V 1 := hyperbolicRadialVolume_pos (by norm_num) (by norm_num)
  have hV2 : 0 < V 2 := hyperbolicRadialVolume_pos (by norm_num) (by norm_num)
  have hVρ : 0 < V ρ := hyperbolicRadialVolume_pos (by norm_num) hρ
  have hD : 0 < D := mul_pos (div_pos hV2 hV1) (div_pos hV2 hVρ)
  let δ := min (ε / 2) (Real.sqrt (ε ^ 2 / (2 * D)))
  have hδ : 0 < δ := lt_min (half_pos hε)
    (Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) (by positivity)))
  have hδε : δ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hsmall : D * δ ^ 2 < ε ^ 2 := by
    have hs : δ ^ 2 ≤ ε ^ 2 / (2 * D) := by
      calc
        δ ^ 2 ≤ (Real.sqrt (ε ^ 2 / (2 * D))) ^ 2 :=
          (sq_le_sq₀ hδ.le (Real.sqrt_nonneg _)).2 (min_le_right _ _)
        _ = _ := Real.sq_sqrt (by positivity)
    have hh := (le_div_iff₀ (show (0 : ℝ) < 2 * D by positivity)).1 hs
    nlinarith [sq_pos_of_pos hε]
  refine ⟨δ, hδ, hδε, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic k v hv x hx r hρr hrhalf
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hr : 0 < r := hρ.trans_le hρr
  have hsub : riemannianBallOf g x r ⊆ riemannianBallOf g o 2 := by
    intro y hy
    change riemannianEDistOf g o y < ENNReal.ofReal 2
    have hh : riemannianEDistOf g o x + riemannianEDistOf g x y <
        ENNReal.ofReal 1 + ENNReal.ofReal r := ENNReal.add_lt_add hx hy
    have hc : ENNReal.ofReal 1 + ENNReal.ofReal r ≤ ENNReal.ofReal 2 := by
      rw [← ENNReal.ofReal_add (by norm_num) hr.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (riemannianEDistOf_triangle g o x y).trans_lt (hh.trans_le hc)
  have hm : riemannianVolumeMeasure I M g (riemannianBallOf g o 2) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x ρ) := by
    have hh := riemannianBall_volume_le_shifted_hyperbolic_ratio
      g hg o (q := 1) (r := 1) (R := 2) (ρ := ρ)
      (by norm_num) (by norm_num) (by norm_num) hρ (by linarith)
      (by convert hRic using 1 <;> norm_num)
      (show x ∈ riemannianClosedBallOf g o 1 from
        (show riemannianEDistOf g o x < ENNReal.ofReal 1 from hx).le)
    simpa only [mul_one] using hh
  have hmass : riemannianVolumeMeasure I M g (riemannianBallOf g o 2) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x r) :=
    hm.trans (mul_le_mul' le_rfl (measure_mono (riemannianBallOf_mono g x hρr)))
  have hf := riemannianBall_volume_ne_zero_ne_top g hg x hr
  exact hv.of_subset_of_mass_le hr (by linarith) hε hδε hD.le hsmall hsub hf.1 hf.2 hmass
end DifferentialGeometry
