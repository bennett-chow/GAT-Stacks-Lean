/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.NearbyTransitions
import RicciFlow.Geometry.Comparison.MidpointBalls

/-! Full-radius cross-center comparison through a proved Riemannian midpoint ball. -/

noncomputable section
open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A minimizing-curve midpoint gives comparison for centers up to one full
splitting radius apart. The original smoothness buffer includes the closed
common ball, and both relative volumes follow from Ricci curvature. -/
theorem IsHarmonicSplittingOnBall.norm_overlapping_transitions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x y : M} {R₀ δ r ε d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hkn : k ≤ Module.finrank ℝ E)
    (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal r)
    (hd : 0 ≤ d) (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d)
    (hbuffer : d + r < R₀)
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
  obtain ⟨z, hzx, hzy⟩ := exists_riemannian_midpoint_of_edist_le g hg hr.le hxy
  have hzp : riemannianEDistOf g z p ≤ ENNReal.ofReal (r / 2 + d) := by
    have ht := (riemannianEDistOf_triangle g z x p).trans (add_le_add hzx hxp)
    simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ r / 2) hd] using ht
  have hK := hg.closedEBall_isCompact z (r / 2)
  have hKU := riemannianClosedBallOf_subset_of_edist_add_radius_lt g
    (by positivity : 0 ≤ r / 2 + d) (by positivity : 0 ≤ r / 2) hzp
    (by linarith : (r / 2 + d) + r / 2 < R₀)
  have hLK : riemannianBallOf g z (r / 2) ⊆ riemannianClosedBallOf g z (r / 2) :=
    fun _ hz => (show riemannianEDistOf g z _ < ENNReal.ofReal (r / 2) from hz).le
  have hsub₁ := riemannianBallOf_subset_of_edist_add_radius_le g
    (by positivity : 0 ≤ r / 2) (by positivity : 0 ≤ r / 2) hzx
    (by linarith : r / 2 + r / 2 ≤ r)
  have hsub₂ := riemannianBallOf_subset_of_edist_add_radius_le g
    (by positivity : 0 ≤ r / 2) (by positivity : 0 ≤ r / 2) hzy
    (by linarith : r / 2 + r / 2 ≤ r)
  have hm₁ := nearby_ball_volume_le g hg hκ hκ1 hRic hr hr1 hzx
  have hm₂ := nearby_ball_volume_le g hg hκ hκ1 hRic hr hr1 hzy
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

/-- Same-scale family transitions for centers up to one full radius apart,
with a proved common midpoint ball and both matrix directions retained. -/
theorem PositiveNormalizedSplittingFamily.norm_overlapping_transitions
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x y : M} {R₀ δ ρ₁ ρ₂ r ε d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ₁ ε)
    (G : PositiveNormalizedSplittingFamily g u y ρ₂ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρ₁ : ρ₁ ≤ r) (hρ₂ : ρ₂ ≤ r)
    (hr1 : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal r)
    (hd : 0 ≤ d) (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d)
    (hbuffer : d + r < R₀)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (2 * (nearbyBallVolumeLoss (Module.finrank ℝ E) + 1) * ε) ≤ 1 / 2) :
    ‖F.matrix r * (G.matrix r)⁻¹ - 1‖ ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε ∧
    ‖G.matrix r * (F.matrix r)⁻¹ - 1‖ ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε := by
  have hr := F.radius_pos.trans_le hρ₁
  have hr' : r ≤ 1 := by linarith
  exact h.norm_overlapping_transitions hg hκ hκ1 hRic hkn hr hr1 hxy hd hxp hbuffer
    (F.lower r hρ₁ hr') (G.lower r hρ₂ hr')
    (F.positive_diagonal r hρ₁ hr') (G.positive_diagonal r hρ₂ hr')
    (F.splitting r hρ₁ hr') (G.splitting r hρ₂ hr') hsmall

end CheegerJiangNaber
