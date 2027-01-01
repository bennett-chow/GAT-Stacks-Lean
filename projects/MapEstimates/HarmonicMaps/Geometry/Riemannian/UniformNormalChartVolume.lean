/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedExponentialJacobian
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import Mathlib.Analysis.Real.Pi.Bounds
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

/-!
# Actual uniform normal coordinates and orthonormal metric volume

The entire prescribed chart is chosen from the original ambient geometry.
Its Jacobian is bounded by explicit dimensional constants. This supplies
change of variables, not a weak chain rule for a rough map.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One original normal chart gives exact Lebesgue integration and uniform
Jacobian bounds on the full twice-radius source, before any map or integrand. -/
theorem exists_uniform_normal_chart_volume
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (b : OrthonormalBasis κ ℝ E) (x : M) (hx : x ∈ riemannianBallOf g p (3 / 2)) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Φ.target = riemannianBallOf g x (2 * ρ) ∧ Φ.toFun = framedExpMap g x ∧
      (∀ q ∈ riemannianBallOf g x (2 * ρ),
        ‖Φ.symm q‖ = (riemannianEDistOf g x q).toReal) ∧
      (∀ z ∈ Φ.source,
        (159 / 160 : ℝ) ^ Module.finrank ℝ E ≤ orthonormalParamDensity g Φ b z ∧
          orthonormalParamDensity g Φ b z ≤ (161 / 160 : ℝ) ^ Module.finrank ℝ E) ∧
      ∀ (S : Set E), MeasurableSet S → S ⊆ Φ.source → ∀ φ : M → ℝ≥0∞,
        (∫⁻ q in Φ '' S, φ q ∂riemannianVolumeMeasure I M g) =
          ∫⁻ z in S, ENNReal.ofReal (orthonormalParamDensity g Φ b z) * φ (Φ z)
            ∂volume := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hcontain (z : M) (hz : z ∈ riemannianBallOf g p (3 / 2)) :
      riemannianBallOf g z (4 * ρ) ⊆ riemannianBallOf g p 2 := by
    intro a ha
    calc riemannianEDistOf g p a
        ≤ riemannianEDistOf g p z + riemannianEDistOf g z a :=
          riemannianEDistOf_triangle g p z a
      _ < ENNReal.ofReal (3 / 2 : ℝ) + ENNReal.ofReal (4 * ρ) :=
        ENNReal.add_lt_add hz ha
      _ = ENNReal.ofReal (3 / 2 + 4 * ρ) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 2) (by positivity)).symm
      _ ≤ ENNReal.ofReal (2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have h2ι : 2 * ρ < ι := by linarith
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hs : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 2 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  have hi (z : M) (hz : z ∈ riemannianBallOf g p (3 / 2)) :
      InjOn (framedExpMap g z) (Metric.ball (0 : E) (2 * ρ)) :=
    injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g z
      (((ENNReal.ofReal_lt_ofReal_iff hι).mpr h2ι).trans_le (hinj z hz))
  have hk (z : M) (hz : z ∈ riemannianBallOf g p (3 / 2)) :
      ∀ a ∈ riemannianBallOf g z (2 * ρ), ∀ v w : TangentSpace I a,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g a v w| ≤ K ^ 2 := by
    intro a ha
    apply hsec a (hcontain z hz ?_)
    exact ha.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g x (hi x hx)
    (show K ^ 2 * (2 * ρ) ^ 2 < (Real.pi / 2) ^ 2 from by
      nlinarith [Real.pi_gt_three]) (hk x hx)
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm⟩ := exists_framedExpMap_partialDiffeomorph_on_ball
    g x (by positivity : 0 < 2 * ρ) (hi x hx) hloc
  refine ⟨Φ, hsrc, htgt, hΦ, fun q hq => (hnorm q hq).1, ?_, ?_⟩
  · intro z hz
    have hzball : z ∈ Metric.ball (0 : E) (2 * ρ) := hsrc ▸ hz
    have hzn : ‖z‖ ≤ 2 * ρ := by
      exact (show ‖z‖ < 2 * ρ from by
        simpa only [Metric.mem_ball, dist_zero_right] using hzball).le
    have hδ : (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) ≤ 1 / 160 := by
      have hsquare := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
        (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
      have hn := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ 2 * ρ)).mpr hzn) (sq_nonneg K)
      nlinarith
    have hb := framedExpMap_orthonormalParamDensity_bounds g x (hi x hx) hs (hk x hx)
      b z hzball
    have heq := congrArg (fun f : E → M => orthonormalParamDensity g f b z) hΦ
    rw [heq]
    constructor
    · exact (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 159 / 160)
        (by linarith : (159 / 160 : ℝ) ≤ 1 - (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)) _).trans hb.1
    · exact hb.2.trans (pow_le_pow_left₀ (by positivity)
        (by linarith : 1 + (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2) ≤ 161 / 160) _)
  · intro S hS hsource φ
    exact lintegral_image_param_orthonormal g (Φ.ofLE (by norm_num)) b φ hS hsource

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
