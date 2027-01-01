/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.ComparableTransitions
import RicciFlow.CheegerJiangNaber.Transformation.IntrinsicTransitions
import RicciFlow.CheegerJiangNaber.Transformation.OverlappingTransitions

/-! Intrinsic comparable-scale and overlapping-center family transitions. -/

noncomputable section
open Manifold MeasureTheory Matrix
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

/-- Uniform comparison for any two valid family radii with ratio at most two,
including the final nondyadic interval in an arbitrary-scale chain. -/
theorem PositiveNormalizedSplittingFamily.norm_comparable_transitions_intrinsic
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {ρ ε r R : ℝ}
    (F : PositiveNormalizedSplittingFamily g u p ρ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρr : ρ ≤ r) (hrR : r ≤ R)
    (hR : R ≤ 1) (hcomp : R ≤ 2 * r)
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
  have hm := comparable_ball_volume_le g hg hκ hκ1 hRic p hr hrR hR hcomp
  obtain ⟨hAB, hBA⟩ := norm_transitions_of_contained_splittings
    (riemannianBallOf_mono g p hrR) (F.lower r hρr hr1) (F.lower R hρR hR)
    (F.positive_diagonal r hρr hr1) (F.positive_diagonal R hρR hR)
    (F.splitting r hρr hr1) (F.splitting R hρR hR) hsmallk hm
  have hc : gramTransitionConstant k * (D * ε) ≤
      adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
    unfold adjacentTransitionConstant
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (gramTransitionConstant_mono hkn) hDε
  exact ⟨hAB.trans hc, hBA.trans hc⟩

/-- A minimizing-curve midpoint compares centers up to one full splitting
radius apart. The transformed splittings supply the original regularity;
no external original-map domain or buffer is required. -/
theorem norm_overlapping_splitting_transitions_intrinsic
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {x y : M} {r ε : ℝ}
    (hkn : k ≤ Module.finrank ℝ E)
    (hr : 0 < r) (hr1 : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal r)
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
  obtain ⟨z, hzx, hzy⟩ := exists_riemannian_midpoint_of_edist_le g hg hr.le hxy
  have hsub₁ := riemannianBallOf_subset_of_edist_add_radius_le g
    (by positivity : 0 ≤ r / 2) (by positivity : 0 ≤ r / 2) hzx
    (by linarith : r / 2 + r / 2 ≤ r)
  have hsub₂ := riemannianBallOf_subset_of_edist_add_radius_le g
    (by positivity : 0 ≤ r / 2) (by positivity : 0 ≤ r / 2) hzy
    (by linarith : r / 2 + r / 2 ≤ r)
  have hm₁ := nearby_ball_volume_le g hg hκ hκ1 hRic hr hr1 hzx
  have hm₂ := nearby_ball_volume_le g hg hκ hκ1 hRic hr hr1 hzy
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg z
    (by positivity : 0 < r / 2)
  obtain ⟨hAB, hBA⟩ := norm_transitions_on_common_subball_of_mass
    (by positivity : 0 < r / 2) (by linarith) (by linarith) hsub₁ hsub₂ hm0 hmfin
    hD.le hm₁ hm₂ hAt hBt hAp hBp hAu hBu hsmallk
  have hc : gramTransitionConstant k * (2 * (D + 1) * ε) ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε := by
    unfold nearbyTransitionConstant
    simpa only [D, mul_assoc] using
      mul_le_mul_of_nonneg_right (gramTransitionConstant_mono hkn) hη
  exact ⟨hAB.trans hc, hBA.trans hc⟩

/-- Same-scale family transitions for centers up to one full radius apart,
with a proved common midpoint ball and both matrix directions retained. -/
theorem PositiveNormalizedSplittingFamily.norm_overlapping_transitions_intrinsic
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {x y : M} {ρ₁ ρ₂ r ε : ℝ}
    (F : PositiveNormalizedSplittingFamily g u x ρ₁ ε)
    (G : PositiveNormalizedSplittingFamily g u y ρ₂ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρ₁ : ρ₁ ≤ r) (hρ₂ : ρ₂ ≤ r)
    (hr1 : r ≤ 1 / 2)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal r)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (2 * (nearbyBallVolumeLoss (Module.finrank ℝ E) + 1) * ε) ≤ 1 / 2) :
    ‖F.matrix r * (G.matrix r)⁻¹ - 1‖ ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε ∧
    ‖G.matrix r * (F.matrix r)⁻¹ - 1‖ ≤
      nearbyTransitionConstant (Module.finrank ℝ E) * ε := by
  have hr := F.radius_pos.trans_le hρ₁
  have hr' : r ≤ 1 := by linarith
  exact norm_overlapping_splitting_transitions_intrinsic hg hκ hκ1 hRic hkn hr hr1 hxy
    (F.lower r hρ₁ hr') (G.lower r hρ₂ hr')
    (F.positive_diagonal r hρ₁ hr') (G.positive_diagonal r hρ₂ hr')
    (F.splitting r hρ₁ hr') (G.splitting r hρ₂ hr') hsmall

end CheegerJiangNaber
