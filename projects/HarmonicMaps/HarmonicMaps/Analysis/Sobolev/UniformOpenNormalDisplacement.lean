/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds

import HarmonicMaps.Geometry.Riemannian.UniformOpenNormalChartBounds
import HarmonicMaps.Analysis.Sobolev.OpenNormalDisplacement

/-! # A single original-source normal chart for every displacement

Choose the ambient chart and its corestriction from geometry once, before the
map. Construct one H1 witness before every smaller radius and shifted center.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One original normal chart and one coordinate H1 witness control every
smaller displacement with the original image energies and metric volume. -/
theorem exists_uniform_open_normal_chart_displacement_energy
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : M) (hx : x ∈ riemannianBallOf g p 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let c := (159 / 160 : ℝ) ^ d
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Ψ.source, mfderiv 𝓘(ℝ, E) I Ψ z =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        ∃ hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source,
          (∀ a z i, (hv a).weakGrad z i = (g.restrictOpen U).inner (Ψ z)
            ((hu a).weakGrad (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) ∧
          ∀ {r : ℝ}, 0 < r → r < ρ → ∀ ξ : E, ‖ξ‖ ≤ r →
            let Y := restrictOpenTangentField U (gradFun g
              (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g (Ψ ξ : M) q).toReal ^ 2))
            IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
              (Metric.ball (0 : E) r) volume ∧
            (∫ z in Metric.ball (0 : E) r, ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
              (2 / c) * (∫ q in Ψ '' Metric.ball (0 : E) r,
                weakIntrinsicDirectionalEnergyDensity hu Y q
                  ∂riemannianVolumeMeasure I U (g.restrictOpen U)) +
              (2 * ((46 / 15 : ℝ) * K ^ 2 * r ^ 3) ^ 2 / c) *
                (∫ q in Ψ '' Metric.ball (0 : E) r, weakIntrinsicEnergyDensity hu q
                  ∂riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  have hx' : x ∈ riemannianBallOf g p (3 / 2) :=
    riemannianBallOf_mono g p (by norm_num : (1 : ℝ) ≤ 3 / 2) hx
  obtain ⟨A, hasrc, hatgt, hamap, Ψ, hsrc, htgt, hval, hdiff, _, hJac, hnorm⟩ :=
    exists_uniform_normal_chart_bounds_with_corestriction g p U hBU hK hι hinj hsec
      (EuclideanSpace.basisFun (Fin d) ℝ) x hx'
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hc : 0 < c := by dsimp only [c]; positivity
  have hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity (g.restrictOpen U) Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z := by
    intro z hz
    simpa only [c, finrank_euclideanSpace_fin] using (hJac z hz).1
  have hβ : ∀ z ∈ Ψ.source, ∀ w : E,
      Real.sqrt ((g.restrictOpen U).inner (Ψ z)
        (mfderiv 𝓘(ℝ, E) I Ψ z w) (mfderiv 𝓘(ℝ, E) I Ψ z w)) ≤
          (161 / 160 : ℝ) * ‖w‖ := by
    intro z hz w
    exact ((hnorm z hz).2 w).2.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hnorm z hz).1]) (norm_nonneg w))
  have hΨsrc : Ψ.source = A.source := hsrc.trans hasrc.symm
  have hvalA (z : E) (hz : z ∈ A.source) : (Ψ z : M) = A z := by
    rw [hval z (hΨsrc.symm ▸ hz)]
    exact (congrFun hamap z).symm
  have hdiffA (z : E) (hz : z ∈ A.source) :
      mfderiv 𝓘(ℝ, E) I Ψ z = mfderiv 𝓘(ℝ, E) I A z := by
    rw [hdiff z (hΨsrc.symm ▸ hz)]
    change _ = mfderiv 𝓘(ℝ, E) I A.toFun z
    rw [hamap]
  obtain ⟨_, _, hgeo⟩ := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) := (min_le_right _ _).trans (min_le_right _ _)
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hs : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 2 := by
    have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  have hi (y : M) (hy : y ∈ riemannianBallOf g p (3 / 2)) :
      InjOn (framedExpMap g y) (Metric.ball (0 : E) (2 * ρ)) :=
    injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g y
      (((ENNReal.ofReal_lt_ofReal_iff hι).mpr (by linarith : 2 * ρ < ι)).trans_le
        (hinj y hy))
  have hk (y : M) (hy : y ∈ riemannianBallOf g p (3 / 2)) :
      ∀ q ∈ riemannianBallOf g y (2 * ρ), ∀ v w : TangentSpace I q,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2 := by
    intro q hq
    exact hsec q ((hgeo y hy).1 (riemannianBallOf_mono g y (by linarith) hq))
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  let hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source :=
    fun a => (hu a).hasWeakGrad.parametricMemH1WitnessOfBounds
      (hu a).memLp_self (hu a).memLp_grad Ψ hc hJ hβ
  refine ⟨hv, fun _ _ _ => rfl, ?_⟩
  intro r hr hrρ ξ hξ
  have hξA : ξ ∈ A.source := by
    rw [hasrc, Metric.mem_ball, dist_zero_right]
    exact hξ.trans_lt (by linarith : r < 2 * ρ)
  have hy : A ξ ∈ riemannianBallOf g p (3 / 2) := by
    have hxy : A ξ ∈ riemannianBallOf g x (2 * ρ) := hatgt ▸ A.map_source hξA
    calc riemannianEDistOf g p (A ξ)
        ≤ riemannianEDistOf g p x + riemannianEDistOf g x (A ξ) :=
          riemannianEDistOf_triangle g p x (A ξ)
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (2 * ρ) := ENNReal.add_lt_add hx hxy
      _ = ENNReal.ofReal (1 + 2 * ρ) :=
          (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hh := integral_open_normal_weakDifferential_displacement_sq_le g x U
    (by positivity : 0 < 2 * ρ) A hasrc hatgt hamap Ψ hΨsrc hvalA hdiffA
    hc hJ hβ ξ hξ (by linarith : 2 * r < 2 * ρ)
    (hgeo x hx').2.1 (hgeo (A ξ) hy).2.1 hs (hi (A ξ) hy) (hk x hx') (hk (A ξ) hy) hu
  simpa only [hvalA ξ hξA] using hh

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
