/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialDistribution
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianDistanceEikonal
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.CompactLipschitzStrongH1

/-! The actual energy density of the quadratic radial cutoff, including its boundary. -/

noncomputable section

open Bundle Manifold Filter Set MeasureTheory
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The nonnegative compact radial function R²−d² on the R-ball, extended by zero. -/
def quadraticBallCutoff (g : SmoothRiemannianMetric I M) (o : M) (R : ℝ) (x : M) : ℝ :=
  R ^ 2 - cappedSquaredDistance g o R x

/-- The radial cutoff is nonnegative everywhere, equals zero outside the open ball, and has
a compact support and an intrinsic Lipschitz bound. -/
theorem quadraticBallCutoff_properties (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {R : ℝ} (hR : 0 < R) :
    let χ := quadraticBallCutoff g o R
    (∀ x, 0 ≤ χ x) ∧ (∀ x ∉ riemannianBallOf g o R, χ x = 0) ∧ HasCompactSupport χ ∧
      ∃ L : ℝ≥0, ∀ x y, edist (χ x) (χ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
  intro χ
  have hn (x : M) : 0 ≤ χ x := sub_nonneg.mpr
    (pow_le_pow_left₀ (le_min hR.le ENNReal.toReal_nonneg) (min_le_left _ _) 2)
  have ho (x : M) (hx : x ∉ riemannianBallOf g o R) : χ x = 0 := by
    change ¬riemannianEDistOf g o x < ENNReal.ofReal R at hx
    rw [ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g o x)] at hx
    simp only [χ, quadraticBallCutoff, cappedSquaredDistance,
      min_eq_left (le_of_not_gt hx), sub_self]
  refine ⟨hn, ho, ?_, ?_⟩
  · apply (hg.closedEBall_isCompact o R).of_isClosed_subset (isClosed_tsupport χ)
    apply closure_minimal _ (isClosed_le (continuous_riemannianEDist g o) continuous_const)
    intro x hx
    by_contra h
    exact hx (ho _ (fun hh => h (show riemannianEDistOf g o x < ENNReal.ofReal R from hh).le))
  · obtain ⟨L, hL⟩ := exists_lipschitz_cappedSquaredDistance g o hR.le
    exact ⟨L, fun x y => by simpa only [χ, quadraticBallCutoff, edist_sub_left] using hL x y⟩

/-- The cutoff gradient has squared norm 4d² inside the ball and zero elsewhere, almost
everywhere for the original volume. No regular-value assumption on the radius is needed. -/
theorem ae_normGradSq_quadraticBallCutoff (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {R : ℝ} (hR : 0 < R) :
    normGradSqFun g (quadraticBallCutoff g o R) =ᵐ[riemannianVolumeMeasure I M g]
      (riemannianBallOf g o R).indicator (fun x => 4 * (riemannianEDistOf g o x).toReal ^ 2) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let r := fun y : M => (riemannianEDistOf g o y).toReal
  let χ := quadraticBallCutoff g o R
  obtain ⟨hpos, hout, _, L, hL⟩ := quadraticBallCutoff_properties g hg o hR
  have hrLip : ∀ x y, edist (r x) (r y) ≤ (1 : ℝ≥0) * riemannianEDistOf g x y :=
    fun x y => LipschitzWith.dist_right o x y
  have hrc : Continuous r := continuous_const.dist continuous_id
  filter_upwards [Analysis.Sobolev.Chart.ae_mdiff_of_lip g hrLip,
    Analysis.Sobolev.Chart.ae_mdiff_of_lip g hL] with x hdiff hχdiff
  by_cases hx : x ∈ riemannianBallOf g o R
  · rw [indicator_of_mem hx]
    have hxr : r x < R := ENNReal.toReal_lt_of_lt_ofReal hx
    have he : χ =ᶠ[𝓝 x] (fun y => R ^ 2 - r y * r y) := by
      filter_upwards [hrc.continuousAt.eventually_lt continuousAt_const hxr] with y hy
      simp only [χ, quadraticBallCutoff, cappedSquaredDistance, r, min_eq_right hy.le, pow_two]
    have hgrad : gradientFun g χ x = -(2 * r x) • gradientFun g r x := by
      have hgradEq : gradientFun g χ x = gradientFun g (fun y => R ^ 2 - r y * r y) x := by
        change gradFun g χ x = gradFun g _ x
        rw [gradFun_def, gradFun_def, he.mfderiv_eq]
        rfl
      have hmul : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => r y * r y) x := hdiff.mul hdiff
      rw [hgradEq, gradientFun_sub g (mdifferentiableAt_const (c := R ^ 2)) hmul,
        gradientFun_const, zero_sub, gradientFun_mul_self g hdiff, neg_smul]
    change g.inner x (gradientFun g χ x) (gradientFun g χ x) = 4 * r x ^ 2
    rw [hgrad]
    simp only [map_smul, smul_apply, smul_eq_mul]
    by_cases hox : o = x
    · subst x
      have hzero : r o = 0 := by simp [r, riemannianEDistOf_self]
      simp [hzero]
    · have hunit := normGradSq_riemannian_distance_eq_one g hg o x hox hdiff
      change g.inner x (gradientFun g r x) (gradientFun g r x) = 1 at hunit
      rw [hunit]
      ring
  · rw [indicator_of_notMem hx]
    have hmin : IsLocalMin χ x := Eventually.of_forall fun y => (hout _ hx).trans_le (hpos y)
    have hzero := gradientFun_eq_zero_of_isLocalMin g hmin hχdiff
    change g.inner x (gradientFun g χ x) (gradientFun g χ x) = 0
    simp only [hzero, map_zero]

end DifferentialGeometry
