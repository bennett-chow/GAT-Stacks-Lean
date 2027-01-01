/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.SquaredDistanceSmoothness
import Mathlib.Analysis.Real.Pi.Bounds
import HarmonicMaps.Geometry.Riemannian.NormalExponentialPotential

/-! # A geometric normal window uniform over the interior source centers -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An explicit radius depending only on curvature and an actual injectivity
lower bound supplies the same compact squared-distance window at every interior
center. No completeness or map-dependent choice of radius is required. -/
theorem squaredDistance_potential_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    0 < ρ ∧ ρ ≤ 1 / 16 ∧ ∀ y ∈ riemannianBallOf g p (3 / 2),
      riemannianBallOf g y (4 * ρ) ⊆ riemannianBallOf g p 2 ∧
      IsCompact (riemannianClosedBallOf g y (2 * ρ)) ∧
      let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g y q).toReal ^ 2
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g y (2 * ρ)) ∧
      ∀ q ∈ riemannianBallOf g y (2 * ρ),
        g.inner q (gradientFun g f q) (gradientFun g f q) = 2 * f q ∧
        ∀ v : TangentSpace I q,
          |hessFun g f q v v - g.inner q v v| ≤
            K ^ 2 * (riemannianEDistOf g y q).toReal ^ 2 * g.inner q v v := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have h4ι : 4 * ρ < ι := by linarith
  have h4K : K * (4 * ρ) ≤ 1 / 4 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hs : K ^ 2 * (4 * ρ) ^ 2 < (Real.pi / 2) ^ 2 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 4 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr h4K
    nlinarith [Real.pi_gt_three]
  refine ⟨hρ, hρ1, ?_⟩
  intro y hy
  have hcontain : riemannianBallOf g y (4 * ρ) ⊆ riemannianBallOf g p 2 := by
    intro z hz
    calc riemannianEDistOf g p z
        ≤ riemannianEDistOf g p y + riemannianEDistOf g y z := riemannianEDistOf_triangle g p y z
      _ < ENNReal.ofReal (3 / 2 : ℝ) + ENNReal.ofReal (4 * ρ) := ENNReal.add_lt_add hy hz
      _ = ENNReal.ofReal (3 / 2 + 4 * ρ) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 2) (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hi : InjOn (framedExpMap g y) (Metric.ball (0 : E) (4 * ρ)) :=
    injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g y
      (((ENNReal.ofReal_lt_ofReal_iff hι).mpr h4ι).trans_le (hinj y hy))
  have hk : ∀ z ∈ riemannianBallOf g y (4 * ρ), ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2 :=
    fun z hz => hsec z (hcontain hz)
  have hp := squaredDistance_potential_of_sectional_bound g y hi hs hk
    (by positivity : 0 < 2 * ρ) (by linarith : 2 * ρ < 4 * ρ)
  exact ⟨hcontain, hp.1, hp.2⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
