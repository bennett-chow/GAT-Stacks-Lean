/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.FixedBalls
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.ShiftedBallComparison

/-! # Restriction to all interior balls of a fixed radius on the original manifold -/

noncomputable section

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless]

/-- A fixed tolerance works for every shifted interior radius-T ball whose
center belongs to the closed B_P and for every target rank. Relative volume
comparison supplies all mass factors even when local volumes collapse. -/
theorem exists_pos_shifted_ball_splitting_restriction {P S T ε : ℝ}
    (hP : 0 < P) (hT : 0 < T) (hroom : P + T ≤ S) (hε : 0 < ε) :
    ∃ θ > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      {g : SmoothRiemannianMetric I M}, RiemannianMetricComplete g →
      ∀ {o : M} {k : ℕ} {f : Fin k → M → ℝ},
      ricciBoundedBelowOn g (riemannianBallOf g o (max S (3 * P)))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-1)) →
      IsComponentSplittingOnBall g f o S θ →
      ∀ x ∈ riemannianClosedBallOf g o P, IsComponentSplittingOnBall g f x T ε := by
  let r := min T P
  have hr : 0 < r := lt_min hT hP
  let V := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1)
  let D := V S / V P * (V (2 * P) / V r)
  have hV {s : ℝ} (hs : 0 < s) : 0 < V s := hyperbolicRadialVolume_pos zero_le_one hs
  have hD : 0 < D := mul_pos (div_pos (hV (by linarith)) (hV hP))
    (div_pos (hV (by positivity)) (hV hr))
  let θ := ε / (D + 2)
  have hθ : 0 < θ := div_pos hε (by positivity)
  have he : θ * (D + 2) = ε := div_mul_cancel₀ _ (by positivity)
  have hθε : θ ≤ ε := by rw [← he]; exact le_mul_of_one_le_right hθ.le (by linarith)
  have hsmall : D * θ ^ 2 < ε ^ 2 := by
    rw [← he, mul_pow, mul_comm (θ ^ 2)]
    exact mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg D]) (sq_pos_of_pos hθ)
  refine ⟨θ, hθ, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o k f hRic hu x hx
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg x hT
  have hsub : riemannianBallOf g x T ⊆ riemannianBallOf g o S := by
    intro y hy
    apply (riemannianEDistOf_triangle g o x y).trans_lt
    apply (ENNReal.add_lt_add_of_le_of_lt (riemannianEDistOf_ne_top g o x) hx hy).trans_le
    rw [← ENNReal.ofReal_add hP.le hT.le]
    exact ENNReal.ofReal_le_ofReal hroom
  apply hu.of_subset_of_mass_le hT (by linarith) hε hθε hD.le hsmall hsub hm0 hmfin
  have hh := riemannianBall_volume_le_shifted_hyperbolic_ratio g hg o zero_le_one hP
    (show P ≤ S by linarith) hr (show r ≤ 2 * P by dsimp [r]; linarith [min_le_right T P])
    (by simpa using hRic) hx
  exact hh.trans (mul_le_mul' le_rfl (measure_mono (riemannianBallOf_mono g x (min_le_left T P))))

end DifferentialGeometry
