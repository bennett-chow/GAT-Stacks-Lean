/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.NestedTransitions

/-! Adjacent-scale comparison of actual CJN splittings. Bishop-Gromov
supplies a dimensional volume factor on the unit curvature scale, and the
transition constant is uniform over ranks bounded by the ambient dimension. -/

noncomputable section
open Set Filter MeasureTheory Bundle Manifold Matrix Finset
open scoped ENNReal ProbabilityTheory Manifold ContDiff Matrix.Norms.Operator

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison

/-- Bishop-Gromov loss for adjacent radii on the unit curvature scale. -/
def adjacentBallVolumeLoss (n : ℕ) : ℝ := Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n

theorem adjacentBallVolumeLoss_pos (n : ℕ) : 0 < adjacentBallVolumeLoss n := by
  unfold adjacentBallVolumeLoss
  positivity

/-- A dimension-only coefficient for positive triangular adjacent-scale transitions. -/
def adjacentTransitionConstant (n : ℕ) : ℝ :=
  gramTransitionConstant n * adjacentBallVolumeLoss n

theorem adjacentTransitionConstant_pos {n : ℕ} (hn : 0 < n) :
    0 < adjacentTransitionConstant n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold adjacentTransitionConstant gramTransitionConstant
  have := adjacentBallVolumeLoss_pos n
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The adjacent-ball factor is derived from the actual scaled Ricci lower bound. -/
theorem adjacent_ball_volume_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {κ r : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    (p : M) (hr : 0 < r) (h2r : 2 * r ≤ 1) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p (2 * r)) ≤
      ENNReal.ofReal (adjacentBallVolumeLoss (Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  have hm := ball_volume_le_scaledRicci_power g hg hκ hRic p hr (by linarith : r ≤ 2 * r)
  have hrat : 2 * r / r = 2 := by field_simp
  rw [hrat] at hm
  apply hm.trans
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  unfold adjacentBallVolumeLoss
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  rw [Nat.cast_sub hn, Nat.cast_one]
  have hnR : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hscale : κ * (2 * r) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hκ1 (by linarith : 0 ≤ 2 * r)]
  nlinarith [mul_le_mul_of_nonneg_right hscale hnR]

/-- Adjacent-scale comparison in ambient dimension, using actual CJN splittings
and a derived volume factor. Both `r` and `2*r` occur as explicit input scales;
no transformation outside its constructed scale range is assumed. -/
theorem IsHarmonicSplittingOnBall.norm_adjacent_transitions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r δ ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p 2 δ) (hkn : k ≤ Module.finrank ℝ E)
    (h2r : 2 * r ≤ 1) {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hBp : ∀ a, 0 < B a a)
    (hAu : IsHarmonicSplittingOnBall g (transformCoordinates A u) p r ε)
    (hBu : IsHarmonicSplittingOnBall g (transformCoordinates B u) p (2 * r) ε)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    ‖A * B⁻¹ - 1‖ ≤ adjacentTransitionConstant (Module.finrank ℝ E) * ε ∧
      ‖B * A⁻¹ - 1‖ ≤ adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
  let D := adjacentBallVolumeLoss (Module.finrank ℝ E)
  have hD : 0 < D := adjacentBallVolumeLoss_pos _
  have hDε : 0 ≤ D * ε := mul_nonneg hD.le hAu.tolerance_pos.le
  have hsmallk : (k : ℝ) * (D * ε) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hDε).trans hsmall
  have hm := adjacent_ball_volume_le g hg hκ hκ1 hRic p hAu.radius_pos h2r
  obtain ⟨hAB, hBA⟩ := h.norm_transitions_of_buffered_splittings hg
    (by linarith [hAu.radius_pos]) (by linarith) hAt hBt hAp hBp hAu hBu hsmallk hm
  have hc : gramTransitionConstant k * (D * ε) ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
    unfold adjacentTransitionConstant
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (gramTransitionConstant_mono hkn) hDε
  exact ⟨hAB.trans hc, hBA.trans hc⟩

end CheegerJiangNaber
