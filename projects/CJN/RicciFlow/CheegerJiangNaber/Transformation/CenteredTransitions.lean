/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.ComparableTransitions
import RicciFlow.Geometry.Comparison.BallInclusions

/-! Nested and comparable transitions at buffered centers different from the original center. -/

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
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compare nested positive triangular splittings at a center different from
the original map center. The strict background buffer supplies integrability. -/
theorem IsHarmonicSplittingOnBall.norm_transitions_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {r R R₀ δ ε D d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ) (hrR : r ≤ R) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀)
    {A B : Matrix (Fin k) (Fin k) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a) (hBp : ∀ a, 0 < B a a)
    (hAu : IsHarmonicSplittingOnBall g (transformCoordinates A u) x r ε)
    (hBu : IsHarmonicSplittingOnBall g (transformCoordinates B u) x R ε)
    (hsmall : (k : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x r)) :
    ‖A * B⁻¹ - 1‖ ≤ gramTransitionConstant k * (D * ε) ∧
      ‖B * A⁻¹ - 1‖ ≤ gramTransitionConstant k * (D * ε) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K := riemannianClosedBallOf g x R
  have hU : IsOpen (riemannianBallOf g p R₀) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact x R
  have hKU : K ⊆ riemannianBallOf g p R₀ :=
    riemannianClosedBallOf_subset_of_edist_add_radius_lt g hd hBu.radius_pos.le hxp hbuffer
  have hLK : riemannianBallOf g x R ⊆ K := fun z hz =>
    (show riemannianEDistOf g x z < ENNReal.ofReal R from hz).le
  have hLm : MeasurableSet (riemannianBallOf g x R) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  exact linfty_norm_gradient_transitions_sub_one_le_of_contMDiffOn
    g u hU hK hKU hLK (riemannianBallOf_mono g x hrR) hLm
    (fun a => (h.smooth a).of_le (by simp)) hAu.mass_ne_zero hAu.tolerance_pos.le
    hsmall hmass hAt hBt hAp hBp
    (fun a b => (hAu.real_gram_bounds a b).2.le)
    (fun a b => (hBu.real_gram_bounds a b).2.le)


/-- Comparable family scales at a buffered center inherit the same dimensional
transition bound, without a new original-map splitting assumption there. -/
theorem PositiveNormalizedSplittingFamily.norm_comparable_transitions_of_center_buffer
    [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {δ ρ ε r R R₀ d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρr : ρ ≤ r) (hrR : r ≤ R)
    (hR : R ≤ 1) (hcomp : R ≤ 2 * r) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    ‖F.matrix r * (F.matrix R)⁻¹ - 1‖ ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε ∧
    ‖F.matrix R * (F.matrix r)⁻¹ - 1‖ ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
  have hr := F.radius_pos.trans_le hρr
  have hr1 := hrR.trans hR
  have hρR := hρr.trans hrR
  let D := adjacentBallVolumeLoss (Module.finrank ℝ E)
  have hD : 0 < D := adjacentBallVolumeLoss_pos _
  have hDε : 0 ≤ D * ε := mul_nonneg hD.le F.tolerance_pos.le
  have hsmallk : (k : ℝ) * (D * ε) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hDε).trans hsmall
  have hm := comparable_ball_volume_le g hg hκ hκ1 hRic x hr hrR hR hcomp
  obtain ⟨hAB, hBA⟩ := h.norm_transitions_of_center_buffer hg hrR hd hxp hbuffer
    (F.lower r hρr hr1) (F.lower R hρR hR)
    (F.positive_diagonal r hρr hr1) (F.positive_diagonal R hρR hR)
    (F.splitting r hρr hr1) (F.splitting R hρR hR) hsmallk hm
  have hc : gramTransitionConstant k * (D * ε) ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
    unfold adjacentTransitionConstant
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (gramTransitionConstant_mono hkn) hDε
  exact ⟨hAB.trans hc, hBA.trans hc⟩


end CheegerJiangNaber
