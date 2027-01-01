/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CommonBallComparison
import RicciFlow.CheegerJiangNaber.Transformation.PreliminaryContract
import RicciFlow.Geometry.Comparison.BallInclusions
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Dimensional comparison of splitting transformations at nearby centers. -/

noncomputable section
open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure

/-- Dimensional volume loss from either nearby radius-`r` ball to the
radius-`r/2` common ball, for `r ≤ 1/2` and curvature scale at most one. -/
def nearbyBallVolumeLoss (n : ℕ) : ℝ := Real.exp ((n - 1 : ℕ) : ℝ) * 3 ^ n

theorem nearbyBallVolumeLoss_pos (n : ℕ) : 0 < nearbyBallVolumeLoss n := by
  unfold nearbyBallVolumeLoss
  positivity

/-- Dimensional transition constant, including the common-subball restriction loss. -/
def nearbyTransitionConstant (n : ℕ) : ℝ :=
  gramTransitionConstant n * (2 * (nearbyBallVolumeLoss n + 1))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The relative volume required for the common-subball argument follows from
Ricci curvature and the explicit distance bound between the centers. -/
theorem nearby_ball_volume_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {κ r : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {x y : M} (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal (r / 2)) :
    riemannianVolumeMeasure I M g (riemannianBallOf g y r) ≤
      ENNReal.ofReal (nearbyBallVolumeLoss (Module.finrank ℝ E)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g x (r / 2)) := by
  have hm := moving_ball_volume_le_scaledRicci_power g hg hκ hRic x y
    (by positivity : 0 ≤ r / 2) (by positivity : 0 < r / 2) hr.le hxy
    (by linarith : r / 2 ≤ r / 2 + r)
  apply hm.trans
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  unfold nearbyBallVolumeLoss
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hnR : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hn)
  have hscale : κ * (r / 2 + r) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hκ1 (by linarith : 0 ≤ r / 2 + r)]
  have hexp : Real.exp (κ * ((Module.finrank ℝ E : ℝ) - 1) * (r / 2 + r)) ≤
      Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub hn, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right hscale hnR]
  have hratio : (r / 2 + r) / (r / 2) = 3 := by field_simp; ring
  rw [hratio]
  exact mul_le_mul_of_nonneg_right hexp (by positivity)

/-- Different centers are compared through an actual common subball. The
original map is smooth on a larger ball with an explicit closed-ball buffer;
the two transformed maps have the splitting estimates at their own centers. -/
theorem IsHarmonicSplittingOnBall.norm_nearby_transitions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x y : M} {R₀ δ r ε d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hkn : k ≤ Module.finrank ℝ E)
    (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal (r / 2))
    (hd : 0 ≤ d) (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d)
    (hbuffer : d + r / 2 < R₀)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hBp : ∀ a, 0 < B a a)
    (hAu : IsHarmonicSplittingOnBall g (transformCoordinates A u) x r ε)
    (hBu : IsHarmonicSplittingOnBall g (transformCoordinates B u) y r ε)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (2 * (nearbyBallVolumeLoss (Module.finrank ℝ E) + 1) * ε) ≤ 1 / 2) :
    ‖A * B⁻¹ - 1‖ ≤ nearbyTransitionConstant (Module.finrank ℝ E) * ε ∧
      ‖B * A⁻¹ - 1‖ ≤ nearbyTransitionConstant (Module.finrank ℝ E) * ε := by
  let D := nearbyBallVolumeLoss (Module.finrank ℝ E)
  have hD : 0 < D := nearbyBallVolumeLoss_pos _
  have hε := hAu.tolerance_pos
  have hη : 0 ≤ 2 * (D + 1) * ε := by positivity
  have hsmallk : (k : ℝ) * (2 * (D + 1) * ε) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hη).trans hsmall
  have hU : IsOpen (riemannianBallOf g p R₀) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hK := hg.closedEBall_isCompact x (r / 2)
  have hKU := riemannianClosedBallOf_subset_of_edist_add_radius_lt g
    hd (by positivity : 0 ≤ r / 2) hxp hbuffer
  have hLK : riemannianBallOf g x (r / 2) ⊆ riemannianClosedBallOf g x (r / 2) :=
    fun _ hz => (show riemannianEDistOf g x _ < ENNReal.ofReal (r / 2) from hz).le
  have hsub₁ := riemannianBallOf_mono g x (by linarith : r / 2 ≤ r)
  have hsub₂ := riemannianBallOf_subset_of_edist_add_radius_le g
    (by positivity : 0 ≤ r / 2) (by positivity : 0 ≤ r / 2) hxy
    (by linarith : r / 2 + r / 2 ≤ r)
  have hm₁ := nearby_ball_volume_le g hg hκ hκ1 hRic hr hr1
    (x := x) (y := x) (by rw [riemannianEDistOf_self]; exact zero_le)
  have hm₂ := nearby_ball_volume_le g hg hκ hκ1 hRic hr hr1 hxy
  obtain ⟨hAB, hBA⟩ := norm_transitions_on_common_subball hg hU hK hKU
    (fun a => (h.smooth a).of_le (by simp)) (by positivity : 0 < r / 2)
    hLK (by linarith) (by linarith) hsub₁ hsub₂ hD.le hm₁ hm₂
    hAt hBt hAp hBp hAu hBu hsmallk
  have hc : gramTransitionConstant k * (2 * (D + 1) * ε) ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε := by
    unfold nearbyTransitionConstant
    simpa only [D, mul_assoc] using
      mul_le_mul_of_nonneg_right (gramTransitionConstant_mono hkn) hη
  exact ⟨hAB.trans hc, hBA.trans hc⟩

/-- Two families for the same original coordinates at nearby centers have
uniformly close same-scale transition matrices, in both directions. -/
theorem PositiveNormalizedSplittingFamily.norm_nearby_transitions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x y : M} {R₀ δ ρ₁ ρ₂ r ε d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ₁ ε)
    (G : PositiveNormalizedSplittingFamily g u y ρ₂ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρ₁ : ρ₁ ≤ r) (hρ₂ : ρ₂ ≤ r)
    (hr1 : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal (r / 2))
    (hd : 0 ≤ d) (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d)
    (hbuffer : d + r / 2 < R₀)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (2 * (nearbyBallVolumeLoss (Module.finrank ℝ E) + 1) * ε) ≤ 1 / 2) :
    ‖F.matrix r * (G.matrix r)⁻¹ - 1‖ ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε ∧
    ‖G.matrix r * (F.matrix r)⁻¹ - 1‖ ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε := by
  have hr := F.radius_pos.trans_le hρ₁
  have hr' : r ≤ 1 := by linarith
  exact h.norm_nearby_transitions hg hκ hκ1 hRic hkn hr hr1 hxy hd hxp hbuffer
    (F.lower r hρ₁ hr') (G.lower r hρ₂ hr')
    (F.positive_diagonal r hρ₁ hr') (G.positive_diagonal r hρ₂ hr')
    (F.splitting r hρ₁ hr') (G.splitting r hρ₂ hr') hsmall

end CheegerJiangNaber
