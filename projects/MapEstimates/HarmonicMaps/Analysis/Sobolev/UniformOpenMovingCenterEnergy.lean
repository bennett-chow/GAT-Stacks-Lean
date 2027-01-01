/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.OpenMovingCenterEnergy
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-! # Uniform actual-chart energy for maps on their original source

One full prescribed ambient normal inverse precedes the local map, second
center, scale and support. No injectivity bound on the restricted source is used.
-/
noncomputable section
open Set Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Geometry.Riemannian NormalCoordinates
open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One actual normal inverse, chosen from the geometry alone, controls all
smaller original-support energies and all intrinsic H1 maps on the open source.
The radial term at the second center retains its explicit doubled radius. -/
theorem exists_uniform_normal_chart_directional_energy_restrictOpen
    (g : SmoothRiemannianMetric I M) (p : M) (U : TopologicalSpace.Opens M)
    (hU : riemannianBallOf g p 2 ⊆ U) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : U) (hx : x.val ∈ riemannianBallOf g p (3 / 2)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Φ.target = riemannianBallOf g x (2 * ρ) ∧ Φ.toFun = framedExpMap g x ∧
      (∀ q ∈ riemannianBallOf g x (2 * ρ),
        ‖Φ.symm q‖ = (riemannianEDistOf g x q).toReal) ∧
      ∀ y : U, y.val ∈ riemannianBallOf g p (3 / 2) → ∀ (n : ℕ) (u : U → Fin n → ℝ)
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        ∀ r < ρ, (riemannianEDistOf g x y).toReal ≤ r →
        ∀ S, MeasurableSet S → S ⊆ riemannianBallOf g x r →
        let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
        IntegrableOn ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) S
          (riemannianVolumeMeasure I M g) ∧
        (∫ q in S, ((Subtype.val : U → M).extend
          (weakIntrinsicDirectionalEnergyDensity hu (restrictOpenTangentField U D)) 0) q
            ∂riemannianVolumeMeasure I M g) ≤
          4 * intrinsicRadialEnergy hu x r + 4 * intrinsicRadialEnergy hu y (2 * r) +
          2 * (46 / 15 : ℝ) ^ 2 * K ^ 4 * r ^ 6 *
            ∫ q in S, ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
              ∂riemannianVolumeMeasure I M g := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, _, hgeom⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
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
    apply hsec a ((hgeom z hz).1 ?_)
    exact ha.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g x (hi x hx)
    (show K ^ 2 * (2 * ρ) ^ 2 < (Real.pi / 2) ^ 2 from by
      nlinarith [Real.pi_gt_three]) (hk x hx)
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm⟩ := exists_framedExpMap_partialDiffeomorph_on_ball
    g x (by positivity : 0 < 2 * ρ) (hi x hx) hloc
  refine ⟨Φ, hsrc, htgt, hΦ, fun q hq => (hnorm q hq).1, ?_⟩
  intro y hy n u hu r hr hxy S hS hSr
  have hB (z : M) (hz : z ∈ riemannianBallOf g p (3 / 2)) :
      riemannianBallOf g z (2 * ρ) ⊆ U := by
    intro q hq
    exact hU ((hgeom z hz).1 (hq.trans_le
      (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))))
  exact intrinsic_movingCenter_directional_energy_bound_restrictOpen g U x y
    (by positivity : 0 < 2 * ρ)
    (hgeom x hx).2.1 (hgeom y hy).2.1 hs (hi y hy) (hk x hx) (hk y hy)
    Φ hsrc htgt hΦ (hB x hx) (hB y hy)
      (by linarith : 2 * r < 2 * ρ) hxy hS hSr hu

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
