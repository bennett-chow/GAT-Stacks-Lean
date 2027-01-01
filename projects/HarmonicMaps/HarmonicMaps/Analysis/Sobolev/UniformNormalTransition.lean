/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalChartTransition
import HarmonicMaps.Geometry.Riemannian.UniformOpenNormalChartBounds
import HarmonicMaps.Analysis.Sobolev.ParametricWeakTransition
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphCorestriction
import HarmonicMaps.Analysis.Sobolev.IntrinsicWeakStress
import DifferentialGeometry.Topology.SigmaCompactOpen
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartRadius
import HarmonicMaps.QuantitativeStratification.SymmetryTransition
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import HarmonicMaps.Analysis.Sobolev.UniformNormalEnergy
import HarmonicMaps.Analysis.Sobolev.ParametricWeakDifferential

/-! # Weak symmetry comparison under retained normal-chart transitions

The actual original map, weak-gradient pairings and radial isometry are fixed
before geometric and score radii. Both inverse-domain and energy terms remain
explicit. Near-center statements specialize the separated-radius primary. -/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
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
/-- Actual ambient geometry and the original intrinsic H1 map produce the
retained weak chain and directional error on the same original-domain overlap. -/
theorem exists_original_map_normal_chart_weak_transition_comparison
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ x ∈ riemannianBallOf g p 1, ∀ y ∈ riemannianClosedBallOf g x (ρ / 4),
    ∃ Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Fx.source = Metric.ball (0 : E) (2 * ρ) ∧
      Fx.target = riemannianBallOf g x (2 * ρ) ∧ Fx.toFun = framedExpMap g x ∧
      Fy.source = Metric.ball (0 : E) (2 * ρ) ∧
      Fy.target = riemannianBallOf g y (2 * ρ) ∧ Fy.toFun = framedExpMap g y ∧
    ∃ Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψx.source = Fx.source ∧ Ψy.source = Fy.source ∧
      Ψx.target = Subtype.val ⁻¹' Fx.target ∧ Ψy.target = Subtype.val ⁻¹' Fy.target ∧
      (∀ z ∈ Fx.source, (Ψx z : M) = Fx z) ∧
      (∀ z ∈ Fy.source, (Ψy z : M) = Fy z) ∧
    ∃ Axy : E ≃ₗᵢ[ℝ] E,
      (∀ w : E,
        ∃ P : ∀ t : ℝ, TangentSpace I
            (radialCurve (I := I) g x (normalFrame g x (Fx.symm y)) t),
          (P 0 : E) = normalFrame g x w ∧
          (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
            (chartRepAt (I := I)
              (radialCurve (I := I) g x (normalFrame g x (Fx.symm y))) P t) t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            covDerivAlong (I := I) g
              (radialCurve (I := I) g x (normalFrame g x (Fx.symm y))) P t = 0) ∧
          (P 1 : E) = normalFrame g y (Axy w)) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
      ∃ vx : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) a) Ψx.source,
      ∃ vy : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) a) Ψy.source,
        (∀ a z i, (vx a).weakGrad z i = (g.restrictOpen U).inner (Ψx z)
          ((hu a).weakGrad (Ψx z))
          (mfderiv 𝓘(ℝ, E) I Ψx z (EuclideanSpace.single i 1))) ∧
        (∀ a z i, (vy a).weakGrad z i = (g.restrictOpen U).inner (Ψy z)
          ((hu a).weakGrad (Ψy z))
          (mfderiv 𝓘(ℝ, E) I Ψy z (EuclideanSpace.single i 1))) ∧
        ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → (riemannianEDistOf g x y).toReal ≤ r →
          ∀ z ∈ Metric.closedBall (0 : E) r,
            z ∈ (Ψx.trans Ψy.symm).source ∧
            (Ψx.trans Ψy.symm) z = (Fx.trans Fy.symm) z ∧
            ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
              Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
            ‖(Ψx.trans Ψy.symm) z - Axy (z - Fx.symm y)‖ ≤
              64 * K ^ 2 * r ^ 2 * ‖z - Fx.symm y‖ ∧
            DeGiorgi.weakDifferential vx z =
              (DeGiorgi.weakDifferential vy ((Ψx.trans Ψy.symm) z)).comp
                (fderiv ℝ (Ψx.trans Ψy.symm) z) ∧
            ∀ w : E, ‖DeGiorgi.weakDifferential vx z w -
                DeGiorgi.weakDifferential vy ((Ψx.trans Ψy.symm) z) (Axy w)‖ ^ 2 ≤
              (64 * K ^ 2 * r ^ 2) ^ 2 *
                DeGiorgi.weakEnergyDensity vy ((Ψx.trans Ψy.symm) z) * ‖w‖ ^ 2 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  intro x hx y hy
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hx3 : x ∈ riemannianBallOf g p (3 / 2) :=
    hx.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  have hxy : riemannianEDistOf g x y < ENNReal.ofReal (ρ / 2) :=
    hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ / 2)).mpr
      (by linarith))
  have hy3 : y ∈ riemannianBallOf g p (3 / 2) := by
    calc riemannianEDistOf g p y
        ≤ riemannianEDistOf g p x + riemannianEDistOf g x y := riemannianEDistOf_triangle g p x y
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (ρ / 2) := ENNReal.add_lt_add hx hxy
      _ = ENNReal.ofReal (1 + ρ / 2) :=
          (ENNReal.ofReal_add zero_le_one (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨Fx, hxsrc, hxtgt, hFx, Ψx, hxUsrc, hxUtgt, hxval, _, _, hxJ, hxnorm⟩ :=
    exists_uniform_normal_chart_bounds_with_corestriction g p U hBU hK hι hinj hsec
      (EuclideanSpace.basisFun (Fin d) ℝ) x hx3
  obtain ⟨Fy, hysrc, hytgt, hFy, Ψy, hyUsrc, hyUtgt, hyval, _, _, hyJ, hynorm⟩ :=
    exists_uniform_normal_chart_bounds_with_corestriction g p U hBU hK hι hinj hsec
      (EuclideanSpace.basisFun (Fin d) ℝ) y hy3
  have hsx : Ψx.source = Fx.source := hxUsrc.trans hxsrc.symm
  have hsy : Ψy.source = Fy.source := hyUsrc.trans hysrc.symm
  have htx : Ψx.target = Subtype.val ⁻¹' Fx.target := by rw [hxUtgt, hxtgt]
  have hty : Ψy.target = Subtype.val ⁻¹' Fy.target := by rw [hyUtgt, hytgt]
  have hvx (z : E) (hz : z ∈ Fx.source) : (Ψx z : M) = Fx z := by
    rw [hxval z (hsx.symm ▸ hz)]
    exact (congrFun hFx z).symm
  have hvy (z : E) (hz : z ∈ Fy.source) : (Ψy z : M) = Fy z := by
    rw [hyval z (hsy.symm ▸ hz)]
    exact (congrFun hFy z).symm
  obtain ⟨Axy, hAxy, hgeo⟩ := exists_retained_uniform_normal_chart_transition_comparison
    g p hK hι hinj hsec x hx y hy Fx Fy hxsrc hxtgt hFx hysrc hytgt hFy
  have hsrc := Topology.PartialDiffeomorph.trans_symm_source_eq_of_sourcewise_corestriction
    Fx Fy U Ψx Ψy hsx hty hvx
  have hc : 0 < (159 / 160 : ℝ) ^ d := by positivity
  have hJx : ∀ z ∈ Ψx.source, (159 / 160 : ℝ) ^ d ≤
      orthonormalParamDensity (g.restrictOpen U) Ψx (EuclideanSpace.basisFun (Fin d) ℝ) z := by
    intro z hz
    simpa only [finrank_euclideanSpace_fin] using (hxJ z hz).1
  have hJy : ∀ z ∈ Ψy.source, (159 / 160 : ℝ) ^ d ≤
      orthonormalParamDensity (g.restrictOpen U) Ψy (EuclideanSpace.basisFun (Fin d) ℝ) z := by
    intro z hz
    simpa only [finrank_euclideanSpace_fin] using (hyJ z hz).1
  have hAx : ∀ z ∈ Ψx.source, ∀ w : E, Real.sqrt ((g.restrictOpen U).inner (Ψx z)
      (mfderiv 𝓘(ℝ, E) I Ψx z w) (mfderiv 𝓘(ℝ, E) I Ψx z w)) ≤
        (161 / 160 : ℝ) * ‖w‖ := by
    intro z hz w
    exact ((hxnorm z hz).2 w).2.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hxnorm z hz).1]) (norm_nonneg w))
  have hAy : ∀ z ∈ Ψy.source, ∀ w : E, Real.sqrt ((g.restrictOpen U).inner (Ψy z)
      (mfderiv 𝓘(ℝ, E) I Ψy z w) (mfderiv 𝓘(ℝ, E) I Ψy z w)) ≤
        (161 / 160 : ℝ) * ‖w‖ := by
    intro z hz w
    exact ((hynorm z hz).2 w).2.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hynorm z hz).1]) (norm_nonneg w))
  refine ⟨Fx, Fy, hxsrc, hxtgt, hFx, hysrc, hytgt, hFy,
    Ψx, Ψy, hsx, hsy, htx, hty, hvx, hvy, Axy, hAxy, ?_⟩
  intro n u hu
  let vx : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) a) Ψx.source :=
    fun a => (hu a).hasWeakGrad.parametricMemH1WitnessOfBounds
      (hu a).memLp_self (hu a).memLp_grad Ψx hc hJx hAx
  let vy : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) a) Ψy.source :=
    fun a => (hu a).hasWeakGrad.parametricMemH1WitnessOfBounds
      (hu a).memLp_self (hu a).memLp_grad Ψy hc hJy hAy
  have hpairx := weakDifferential_eq_parametric_pairing Ψx vx (fun _ _ _ => rfl)
  have hpairy := weakDifferential_eq_parametric_pairing Ψy vy (fun _ _ _ => rfl)
  refine ⟨vx, vy, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro r hr hrρ hxyr z hz
  obtain ⟨hzT, hD, haff⟩ := hgeo r hr hrρ hxyr z hz
  have hzU : z ∈ (Ψx.trans Ψy.symm).source := hsrc.symm ▸ hzT
  have hval := Topology.PartialDiffeomorph.trans_symm_apply_eq_of_sourcewise_corestriction
    Fx Fy U Ψx Ψy hsx hsy hvx hvy hzU
  have hdiff := Topology.PartialDiffeomorph.fderiv_trans_symm_eq_of_sourcewise_corestriction
    Fx Fy U Ψx Ψy hsx hsy hvx hvy hzU
  refine ⟨hzU, hval, by rwa [hdiff], by rwa [hval],
    weakDifferential_eq_comp_chart_transition Ψx Ψy vx vy
    (fun z _ w a => hpairx z w a) (fun z _ w a => hpairy z w a) hzU, ?_⟩
  intro w
  exact norm_weakDifferential_sub_chart_comparison_sq_le Ψx Ψy vx vy
    (fun z _ v a => hpairx z v a) (fun z _ v a => hpairy z v a) hzU
    Axy.toContinuousLinearEquiv.toContinuousLinearMap (by rwa [hdiff]) w

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open MeasureTheory Metric
open scoped ENNReal

namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

private theorem transition_ball_volume_ratio (a b : E) {R η : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η) (hηsmall : η < 1) :
    μ.real (ball b ((1 + η) * R)) /
        ((1 - η) ^ Module.finrank ℝ E * μ.real (ball a R)) =
      ((1 + η) / (1 - η)) ^ Module.finrank ℝ E := by
  have hplus : 0 < 1 + η := by linarith
  have hmeasure : μ (ball b ((1 + η) * R)) =
      ENNReal.ofReal ((1 + η) ^ Module.finrank ℝ E) * μ (ball a R) := by
    rw [Measure.addHaar_ball_mul_of_pos μ b hplus R,
      Measure.addHaar_ball_center μ a R]
  have hscale : μ.real (ball b ((1 + η) * R)) =
      (1 + η) ^ Module.finrank ℝ E * μ.real (ball a R) := by
    simpa only [measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hplus.le _)] using
      congrArg ENNReal.toReal hmeasure
  have hV : μ.real (ball a R) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos μ a hR).ne'
      (measure_ball_lt_top (μ := μ) (x := a) (r := R)).ne).ne'
  have hc : (1 - η) ^ Module.finrank ℝ E ≠ 0 :=
    pow_ne_zero _ (sub_pos.mpr hηsmall).ne'
  rw [hscale, div_pow]
  field_simp [hV, hc]

/-- Exact conversion from the volume-ratio and integral form of the transition
bound to the coefficient `((1 + η) / (1 - η)) ^ dim` and target-ball average.
This is scalar normalization, not a new symmetry-score comparison. -/
private theorem transition_score_average_normalization (a b : E) {R η : ℝ}
    (hR : 0 < R) (hη : 0 ≤ η) (hηsmall : η < 1) (s : ℝ) (e : E → ℝ) :
    (2 * μ.real (ball b ((1 + η) * R)) /
        ((1 - η) ^ Module.finrank ℝ E * μ.real (ball a R))) * s +
      (10 * η ^ 2 * R ^ 2 /
        ((1 - η) ^ Module.finrank ℝ E * μ.real (ball a R))) *
        (∫ y in ball b ((1 + η) * R), e y ∂μ) =
      2 * ((1 + η) / (1 - η)) ^ Module.finrank ℝ E * s +
        10 * η ^ 2 * ((1 + η) / (1 - η)) ^ Module.finrank ℝ E * R ^ 2 *
          (⨍ y in ball b ((1 + η) * R), e y ∂μ) := by
  have hplus : 0 < 1 + η := by linarith
  have hVB : μ.real (ball b ((1 + η) * R)) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos μ b (mul_pos hplus hR)).ne'
      (measure_ball_lt_top (μ := μ) (x := b) (r := (1 + η) * R)).ne).ne'
  have hVA : μ.real (ball a R) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos μ a hR).ne'
      (measure_ball_lt_top (μ := μ) (x := a) (r := R)).ne).ne'
  have hc : (1 - η) ^ Module.finrank ℝ E ≠ 0 :=
    pow_ne_zero _ (sub_pos.mpr hηsmall).ne'
  simp only [← transition_ball_volume_ratio μ a b hR hη hηsmall,
    setAverage_eq, smul_eq_mul]
  field_simp [hVA, hVB, hc]

end MeasureTheory
end

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The two normalized symmetry comparisons for supplied charts, coordinate
witnesses and one supplied isometry. Both witnesses pair against the same
original gradient. The actual closed overlap, derivative and affine-error
bounds are the normal-chart geometric inputs; no weak-chain or score bound is
assumed. The charts, witnesses and isometry are retained before every query
radius and plane. In particular this theorem makes no new chart or frame choice.

The target source contains the full normal window, while the actual overlap
hypothesis supplies the needed source points of the first chart. The scalar
normal-window budget is explicit so this calculation can be reused with an
already retained geometric producer. -/
theorem two_sided_symmetry_comparison_on_separated_normal_balls
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (a : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) a = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - a‖) :
    ∀ L : ℝ, L ≤ ρ / 4 → ∀ s : ℝ, 0 < s → ‖a‖ + s ≤ L →
      let η := 64 * K ^ 2 * L ^ 2
      let Rplus := (1 + η) * s
      let r := (1 - η) * s
      let ηinv := η / (1 - η)
      0 ≤ η ∧ η ≤ 1 / 64 ∧ 0 < r ∧ (1 + ηinv) * r = s ∧
      Metric.closedBall a s ⊆ (Ψx.trans Ψy.symm).source ∧
      Metric.ball (0 : E) Rplus ⊆ Ψy.source ∧
      Metric.ball (0 : E) r ⊆ (Ψy.trans Ψx.symm).source ∧
      Metric.ball a s ⊆ Ψx.source ∧
      ∀ P : Submodule ℝ E,
        let Q := P.map Axy.toLinearEquiv.toLinearMap
        Module.finrank ℝ Q = Module.finrank ℝ P ∧
        (∀ z ∈ Metric.ball a s,
          s ^ 2 * DeGiorgi.weakTangentialEnergyDensity vx P z +
              ‖DeGiorgi.weakDifferential vx z (Pᗮ.starProjection (z - a))‖ ^ 2 ≤
            2 * (s ^ 2 * DeGiorgi.weakTangentialEnergyDensity vy Q
                ((Ψx.trans Ψy.symm) z) +
              ‖DeGiorgi.weakDifferential vy ((Ψx.trans Ψy.symm) z)
                (Qᗮ.starProjection ((Ψx.trans Ψy.symm) z - (0 : E)))‖ ^ 2) +
            10 * η ^ 2 * s ^ 2 *
              DeGiorgi.weakEnergyDensity vy ((Ψx.trans Ψy.symm) z)) ∧
        (DeGiorgi.weakSymmetryEnergy vx P a s ≤
          2 * ((1 + η) / (1 - η)) ^ d *
            DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus +
          10 * η ^ 2 * ((1 + η) / (1 - η)) ^ d * s ^ 2 *
            (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z)) ∧
        DeGiorgi.weakSymmetryEnergy vy Q 0 r ≤
          2 * (1 / (1 - 2 * η)) ^ d *
            DeGiorgi.weakSymmetryEnergy vx P a s +
          10 * η ^ 2 * (1 / (1 - 2 * η)) ^ d * s ^ 2 *
            (⨍ z in Metric.ball a s, DeGiorgi.weakEnergyDensity vx z) := by
  classical
  intro L hLρ s hs hbuffer
  let η := 64 * K ^ 2 * L ^ 2
  let Rplus := (1 + η) * s
  let r := (1 - η) * s
  let ηinv := η / (1 - η)
  have hsL : s ≤ L := by linarith [norm_nonneg a]
  have hL : 0 < L := hs.trans_le hsL
  have haL : ‖a‖ ≤ L := by linarith
  have hsourceRadius : s ≤ ρ / 4 := hsL.trans hLρ
  have hclosed (z : E) (hz : z ∈ Metric.closedBall a s) :
      z ∈ Metric.closedBall (0 : E) L := by
    have hzs : ‖z - a‖ ≤ s := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hn : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z - a) a
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (show ‖z‖ ≤ L by linarith)
  have hsourceClosed : Metric.closedBall a s ⊆ (Ψx.trans Ψy.symm).source := by
    intro z hz
    exact (hgeo L hL hLρ haL z (hclosed z hz)).1
  have hDClosed : ∀ z ∈ Metric.closedBall a s,
      ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
        Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η := by
    intro z hz
    exact (hgeo L hL hLρ haL z (hclosed z hz)).2.1
  have haffineClosed : ∀ z ∈ Metric.closedBall a s,
      ‖(Ψx.trans Ψy.symm) z - (0 : E) - Axy (z - a)‖ ≤ η * ‖z - a‖ := by
    intro z hz
    simpa only [sub_zero] using (hgeo L hL hLρ haL z (hclosed z hz)).2.2
  have hη : 0 ≤ η := by positivity
  have hKL : K * L ≤ 1 / 64 := by
    have h := mul_le_mul_of_nonneg_left hLρ hK
    nlinarith only [h, hKρ]
  have hηbound : η ≤ 1 / 64 := by
    have hsq := (sq_le_sq₀ (mul_nonneg hK hL.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hKL
    dsimp only [η]
    nlinarith only [hsq]
  have hηsmall : η < 1 := hηbound.trans_lt (by norm_num)
  have hRplus : Rplus ≤ 2 * ρ := by
    have h := mul_le_mul_of_nonneg_right hηbound hs.le
    dsimp only [Rplus]
    nlinarith only [h, hsourceRadius, hρ.le]
  have htarget : Metric.ball (0 : E) Rplus ⊆ Ψy.source :=
    (Metric.ball_subset_ball hRplus).trans hysource
  have hsource : Metric.ball a s ⊆ (Ψx.trans Ψy.symm).source :=
    fun _ hz => hsourceClosed (Metric.ball_subset_closedBall hz)
  have hD : ∀ z ∈ Metric.ball a s,
      ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
        Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η :=
    fun z hz => hDClosed z (Metric.ball_subset_closedBall hz)
  have haffine : ∀ z ∈ Metric.ball a s,
      ‖(Ψx.trans Ψy.symm) z - (0 : E) - Axy (z - a)‖ ≤ η * ‖z - a‖ :=
    fun z hz => haffineClosed z (Metric.ball_subset_closedBall hz)
  have hηhalf : η < 1 / 2 := hηbound.trans_lt (by norm_num)
  have hden : 0 < 1 - η := sub_pos.mpr hηsmall
  have hr : 0 < r := mul_pos hden hs
  have hηinv : 0 ≤ ηinv := div_nonneg hη hden.le
  have hηinvsmall : ηinv < 1 := by
    apply (div_lt_one hden).mpr
    linarith only [hηhalf]
  have hplusinv : 1 + ηinv = 1 / (1 - η) := by
    apply (eq_div_iff hden.ne').mpr
    dsimp only [ηinv]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hminusinv : 1 - ηinv = (1 - 2 * η) / (1 - η) := by
    apply (eq_div_iff hden.ne').mpr
    dsimp only [ηinv]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have hratio : (1 + ηinv) / (1 - ηinv) = 1 / (1 - 2 * η) := by
    rw [hplusinv, hminusinv, div_div_div_cancel_right₀ hden.ne']
  have hrplus : (1 + ηinv) * r = s := by
    rw [hplusinv]
    dsimp only [r]
    rw [← mul_assoc, one_div_mul_cancel hden.ne', one_mul]
  have hηinvr : ηinv * r = η * s := by
    dsimp only [ηinv, r]
    rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
  have hreverseCoefficient (C : ℝ) :
      10 * ηinv ^ 2 * C * r ^ 2 = 10 * η ^ 2 * C * s ^ 2 := by
    calc
      _ = 10 * C * (ηinv * r) ^ 2 := by ring
      _ = 10 * C * (η * s) ^ 2 := by rw [hηinvr]
      _ = _ := by ring
  let T₁ := DifferentialGeometry.PartialDiffeomorph.ofLE (Ψx.trans Ψy.symm)
    (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hcoverage : Metric.ball (0 : E) r ⊆ T₁ '' Metric.ball a s :=
    _root_.PartialDiffeomorph.ball_subset_image_ball_of_fderiv_sub_isometry_le
      T₁ Axy hs.le hη hηsmall hsourceClosed hanchor hDClosed
  have hreverseSource : Metric.ball (0 : E) r ⊆ (Ψy.trans Ψx.symm).source := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hcoverage hw
    change T₁ z ∈ T₁.target
    exact T₁.map_source (hsource hz)
  have hreverseTarget : Metric.ball a s ⊆ Ψx.source := fun _ hz => (hsource hz).1
  refine ⟨hη, hηbound, hr, hrplus, hsourceClosed, htarget,
    hreverseSource, hreverseTarget, ?_⟩
  intro P
  refine ⟨(Axy.submoduleMap P).toLinearEquiv.finrank_eq.symm, ?_, ?_, ?_⟩
  · intro z hz
    have hzR : ‖z - a‖ ≤ s :=
      (show ‖z - a‖ < s by simpa only [Metric.mem_ball, dist_eq_norm] using hz).le
    exact symmetry_integrand_le_of_chart_transition Ψx Ψy vx vy
      hpairx hpairy
      Axy P a 0 (hsource hz) (hD z hz) (haffine z hz) hzR
  · have h := weakSymmetryEnergy_le_of_chart_transition Ψx Ψy vx vy
      hpairx hpairy
      Axy P a 0 hη hηsmall hs hsource htarget hD haffine
    have hnormalize := MeasureTheory.transition_score_average_normalization
      volume a (0 : E) hs hη hηsmall
      (DeGiorgi.weakSymmetryEnergy vy (P.map Axy.toLinearEquiv.toLinearMap) 0 Rplus)
      (DeGiorgi.weakEnergyDensity vy)
    exact h.trans_eq (by simpa only [finrank_euclideanSpace_fin] using hnormalize)
  · have h := weakSymmetryEnergy_reverse_le_of_chart_transition Ψx Ψy vx vy
      hpairx hpairy
      Axy P a 0 hη hηhalf hr (le_refl r) hsourceClosed hanchor hDClosed haffineClosed
    have hnormalize := MeasureTheory.transition_score_average_normalization
      volume (0 : E) a hr hηinv hηinvsmall
      (DeGiorgi.weakSymmetryEnergy vx P a ((1 + ηinv) * r))
      (DeGiorgi.weakEnergyDensity vx)
    have havg := h.2.2.trans_eq
      (by simpa only [finrank_euclideanSpace_fin] using hnormalize)
    simpa only [hrplus, hratio, hreverseCoefficient] using havg


/-- Exact near-center specialization of the separated-radius comparison. -/
theorem two_sided_symmetry_comparison_of_normal_chart_transition
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (Axy : E ≃ₗᵢ[ℝ] E) (a : E) {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hKρ : K * ρ ≤ 1 / 16)
    (hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source)
    (hanchor : (Ψx.trans Ψy.symm) a = (0 : E))
    (hgeo : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - a‖) :
    ∀ R : ℝ, 0 < R → R ≤ ρ / 8 → ‖a‖ ≤ R →
      let η := 256 * K ^ 2 * R ^ 2
      let Rplus := (1 + η) * R
      let r := (1 - η) * R
      let ηinv := η / (1 - η)
      0 ≤ η ∧ η ≤ 1 / 64 ∧ 0 < r ∧ (1 + ηinv) * r = R ∧
      Metric.closedBall a R ⊆ (Ψx.trans Ψy.symm).source ∧
      Metric.ball (0 : E) Rplus ⊆ Ψy.source ∧
      Metric.ball (0 : E) r ⊆ (Ψy.trans Ψx.symm).source ∧
      Metric.ball a R ⊆ Ψx.source ∧
      ∀ P : Submodule ℝ E,
        let Q := P.map Axy.toLinearEquiv.toLinearMap
        Module.finrank ℝ Q = Module.finrank ℝ P ∧
        (∀ z ∈ Metric.ball a R,
          R ^ 2 * DeGiorgi.weakTangentialEnergyDensity vx P z +
              ‖DeGiorgi.weakDifferential vx z (Pᗮ.starProjection (z - a))‖ ^ 2 ≤
            2 * (R ^ 2 * DeGiorgi.weakTangentialEnergyDensity vy Q
                ((Ψx.trans Ψy.symm) z) +
              ‖DeGiorgi.weakDifferential vy ((Ψx.trans Ψy.symm) z)
                (Qᗮ.starProjection ((Ψx.trans Ψy.symm) z - (0 : E)))‖ ^ 2) +
            10 * η ^ 2 * R ^ 2 *
              DeGiorgi.weakEnergyDensity vy ((Ψx.trans Ψy.symm) z)) ∧
        (DeGiorgi.weakSymmetryEnergy vx P a R ≤
          2 * ((1 + η) / (1 - η)) ^ d *
            DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus +
          10 * η ^ 2 * ((1 + η) / (1 - η)) ^ d * R ^ 2 *
            (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z)) ∧
        DeGiorgi.weakSymmetryEnergy vy Q 0 r ≤
          2 * (1 / (1 - 2 * η)) ^ d *
            DeGiorgi.weakSymmetryEnergy vx P a R +
          10 * η ^ 2 * (1 / (1 - 2 * η)) ^ d * R ^ 2 *
            (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) := by
  intro R hR hRρ ha
  have hLρ : 2 * R ≤ ρ / 4 := by linarith only [hRρ]
  have hbuffer : ‖a‖ + R ≤ 2 * R := by linarith only [ha]
  have hη : 64 * K ^ 2 * (2 * R) ^ 2 = 256 * K ^ 2 * R ^ 2 := by ring
  simpa only [hη] using
    two_sided_symmetry_comparison_on_separated_normal_balls
      Ψx Ψy vx vy hpairx hpairy Axy a hρ hK hKρ hysource hanchor hgeo
      (2 * R) hLρ R hR hbuffer

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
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
/-- Original ambient geometry gives both score comparisons for the same map,
charts, realized isometry, and weak witnesses. Query radii and planes are chosen
after this retained data. Both inequalities use the actual target energy average;
the reverse enlarged radius is exactly the forward source radius. -/
theorem exists_original_map_normal_chart_two_sided_symmetry_comparison
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ x ∈ riemannianBallOf g p 1, ∀ y ∈ riemannianClosedBallOf g x (ρ / 8),
    ∃ Fx Fy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Fx.source = Metric.ball (0 : E) (2 * ρ) ∧
      Fx.target = riemannianBallOf g x (2 * ρ) ∧ Fx.toFun = framedExpMap g x ∧
      Fy.source = Metric.ball (0 : E) (2 * ρ) ∧
      Fy.target = riemannianBallOf g y (2 * ρ) ∧ Fy.toFun = framedExpMap g y ∧
    ∃ Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψx.source = Fx.source ∧ Ψy.source = Fy.source ∧
      Ψx.target = Subtype.val ⁻¹' Fx.target ∧ Ψy.target = Subtype.val ⁻¹' Fy.target ∧
      (∀ z ∈ Fx.source, (Ψx z : M) = Fx z) ∧
      (∀ z ∈ Fy.source, (Ψy z : M) = Fy z) ∧
    ∃ Axy : E ≃ₗᵢ[ℝ] E,
      (∀ w : E,
        ∃ P : ∀ t : ℝ, TangentSpace I
            (radialCurve (I := I) g x (normalFrame g x (Fx.symm y)) t),
          (P 0 : E) = normalFrame g x w ∧
          (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
            (chartRepAt (I := I)
              (radialCurve (I := I) g x (normalFrame g x (Fx.symm y))) P t) t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            covDerivAlong (I := I) g
              (radialCurve (I := I) g x (normalFrame g x (Fx.symm y))) P t = 0) ∧
          (P 1 : E) = normalFrame g y (Axy w)) ∧
      ‖Fx.symm y‖ = (riemannianEDistOf g x y).toReal ∧
      (Ψx.trans Ψy.symm) (Fx.symm y) = (0 : E) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j)),
      ∃ vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source,
      ∃ vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source,
        (∀ j z i, (vx j).weakGrad z i = (g.restrictOpen U).inner (Ψx z)
          ((hu j).weakGrad (Ψx z))
          (mfderiv 𝓘(ℝ, E) I Ψx z (EuclideanSpace.single i 1))) ∧
        (∀ j z i, (vy j).weakGrad z i = (g.restrictOpen U).inner (Ψy z)
          ((hu j).weakGrad (Ψy z))
          (mfderiv 𝓘(ℝ, E) I Ψy z (EuclideanSpace.single i 1))) ∧
        ∀ R : ℝ, 0 < R → R ≤ ρ / 8 → (riemannianEDistOf g x y).toReal ≤ R →
          let a := Fx.symm y
          let η := 256 * K ^ 2 * R ^ 2
          let Rplus := (1 + η) * R
          let r := (1 - η) * R
          let ηinv := η / (1 - η)
          0 ≤ η ∧ η ≤ 1 / 64 ∧ 0 < r ∧ (1 + ηinv) * r = R ∧
          Metric.closedBall a R ⊆ (Ψx.trans Ψy.symm).source ∧
          Metric.ball (0 : E) Rplus ⊆ Ψy.source ∧
          Metric.ball (0 : E) r ⊆ (Ψy.trans Ψx.symm).source ∧
          Metric.ball a R ⊆ Ψx.source ∧
          ∀ P : Submodule ℝ E,
            let Q := P.map Axy.toLinearEquiv.toLinearMap
            Module.finrank ℝ Q = Module.finrank ℝ P ∧
            (∀ z ∈ Metric.ball a R,
              R ^ 2 * DeGiorgi.weakTangentialEnergyDensity vx P z +
                  ‖DeGiorgi.weakDifferential vx z (Pᗮ.starProjection (z - a))‖ ^ 2 ≤
                2 * (R ^ 2 * DeGiorgi.weakTangentialEnergyDensity vy Q
                    ((Ψx.trans Ψy.symm) z) +
                  ‖DeGiorgi.weakDifferential vy ((Ψx.trans Ψy.symm) z)
                    (Qᗮ.starProjection ((Ψx.trans Ψy.symm) z - (0 : E)))‖ ^ 2) +
                10 * η ^ 2 * R ^ 2 *
                  DeGiorgi.weakEnergyDensity vy ((Ψx.trans Ψy.symm) z)) ∧
            (DeGiorgi.weakSymmetryEnergy vx P a R ≤
              2 * ((1 + η) / (1 - η)) ^ d *
                DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus +
              10 * η ^ 2 * ((1 + η) / (1 - η)) ^ d * R ^ 2 *
                (⨍ z in Metric.ball (0 : E) Rplus, DeGiorgi.weakEnergyDensity vy z)) ∧
            DeGiorgi.weakSymmetryEnergy vy Q 0 r ≤
              2 * (1 / (1 - 2 * η)) ^ d *
                DeGiorgi.weakSymmetryEnergy vx P a R +
              10 * η ^ 2 * (1 / (1 - 2 * η)) ^ d * R ^ 2 *
                (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  intro x hx y hy
  have hy4 : y ∈ riemannianClosedBallOf g x (ρ / 4) :=
    hy.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨Fx, Fy, hxsrc, hxtgt, hFx, hysrc, hytgt, hFy,
    Ψx, Ψy, hxUsrc, hyUsrc, hxUtgt, hyUtgt, hxval, hyval, Axy, hAxy, hmap⟩ :=
    exists_original_map_normal_chart_weak_transition_comparison
      g p U hBU hK hι hinj hsec x hx y hy4
  have hy0 : (0 : E) ∈ Fy.source := by
    rw [hysrc]
    simpa only [Metric.mem_ball, dist_self] using (by positivity : 0 < 2 * ρ)
  let yU : U := Ψy (0 : E)
  have hyUval : (yU : M) = y := by
    change (Ψy (0 : E) : M) = y
    rw [hyval 0 hy0, hFy, framedExpMap_apply, map_zero, expMap_zero]
  have hyxt : y ∈ Fx.target := by
    rw [hxtgt]
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < 2 * ρ)).mpr (by linarith))
  have hyUtarget : yU ∈ Ψx.target := by
    rw [hxUtgt]
    change (yU : M) ∈ Fx.target
    simpa only [hyUval] using hyxt
  have hinverse : Ψx.symm yU = Fx.symm y := by
    have h := Topology.PartialDiffeomorph.symm_apply_eq_of_sourcewise_corestriction
      Fx U Ψx hxUsrc hxval hyUtarget
    simpa only [hyUval] using h
  have hnormalx : ∀ z ∈ Ψx.source, (Ψx z : M) = framedExpMap g x z := by
    intro z hz
    exact (hxval z (hxUsrc ▸ hz)).trans (congrFun hFx z)
  have hanorm : ‖Fx.symm y‖ = (riemannianEDistOf g x y).toReal := by
    have h := norm_symm_eq_riemannianEDist_of_open_normal_chart g x U Ψx
      (hxUsrc.trans hxsrc) hnormalx hyUtarget
    simpa only [hinverse, hyUval] using h
  have hanchor : (Ψx.trans Ψy.symm) (Fx.symm y) = (0 : E) := by
    change Ψy.symm (Ψx (Fx.symm y)) = 0
    rw [← hinverse, Ψx.apply_symm_apply hyUtarget]
    exact Ψy.symm_apply_apply (hyUsrc.symm ▸ hy0)
  refine ⟨Fx, Fy, hxsrc, hxtgt, hFx, hysrc, hytgt, hFy,
    Ψx, Ψy, hxUsrc, hyUsrc, hxUtgt, hyUtgt, hxval, hyval, Axy, hAxy,
    hanorm, hanchor, ?_⟩
  intro n u hu
  obtain ⟨vx, vy, hgradx, hgrady, hgeo⟩ := hmap hu
  have hpairx := weakDifferential_eq_parametric_pairing Ψx vx hgradx
  have hpairy := weakDifferential_eq_parametric_pairing Ψy vy hgrady
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hk := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith only [hm, hk]
  have hysource : Metric.ball (0 : E) (2 * ρ) ⊆ Ψy.source := by
    simpa only [hyUsrc, hysrc] using (Subset.refl (Metric.ball (0 : E) (2 * ρ)))
  have htransition : ∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖Fx.symm y‖ ≤ r →
      ∀ z ∈ Metric.closedBall (0 : E) r,
        z ∈ (Ψx.trans Ψy.symm).source ∧
        ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
          Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
        ‖(Ψx.trans Ψy.symm) z - Axy (z - Fx.symm y)‖ ≤
          64 * K ^ 2 * r ^ 2 * ‖z - Fx.symm y‖ := by
    intro r hr hrρ har z hz
    have hxyr : (riemannianEDistOf g x y).toReal ≤ r := by
      simpa only [hanorm] using har
    have hg := hgeo r hr hrρ hxyr z hz
    exact ⟨hg.1, hg.2.2.1, hg.2.2.2.1⟩
  refine ⟨vx, vy, hgradx, hgrady, ?_⟩
  intro R hR hRρ hxyR
  exact two_sided_symmetry_comparison_of_normal_chart_transition
    (g := g.restrictOpen U) (G := fun j q => (hu j).weakGrad q)
    Ψx Ψy vx vy (fun z _ w j => hpairx z w j) (fun z _ w j => hpairy z w j)
    Axy (Fx.symm y) hρ hK hKρ hysource hanchor htransition
    R hR hRρ (hanorm.le.trans hxyR)

open DifferentialGeometry.Integral.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same original-source stationary map has two-sided retained-chart score
comparison with explicit quartic errors from its original energy budget.
The charts and isometry precede the map, and its coordinate witnesses precede
all radius and plane queries. No chart, weak witness or plane is reselected. -/
theorem two_sided_symmetry_comparison_on_retained_uniform_normal_charts
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let unitBallVolume := volume.real (Metric.ball (0 : E) 1)
    let Γ := (161 / 160 : ℝ) ^ 2 / ((159 / 160 : ℝ) ^ d * unitBallVolume) *
      (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2)
    let D := (2 : ℝ) ^ ((d : ℝ) - 2) * Γ
    ∀ x : U, (x : M) ∈ riemannianBallOf g p (3 / 2) →
    ∀ y : U, (y : M) ∈ riemannianBallOf g p (3 / 2) →
    ∀ Ψx : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψx.source = Metric.ball (0 : E) (2 * ρ) →
      Ψx.target = Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) →
      (∀ z ∈ Ψx.source, (Ψx z : M) = framedExpMap g x.val z) →
    ∀ Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψy.source = Metric.ball (0 : E) (2 * ρ) →
      Ψy.target = Subtype.val ⁻¹' riemannianBallOf g y.val (2 * ρ) →
      (∀ z ∈ Ψy.source, (Ψy z : M) = framedExpMap g y.val z) →
    ∀ (Axy : E ≃ₗᵢ[ℝ] E) (a : E),
      (Ψx.trans Ψy.symm) a = (0 : E) →
      (∀ r : ℝ, 0 < r → r ≤ ρ / 4 → ‖a‖ ≤ r →
        ∀ z ∈ Metric.closedBall (0 : E) r,
          z ∈ (Ψx.trans Ψy.symm).source ∧
          ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
            Axy.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 64 * K ^ 2 * r ^ 2 ∧
          ‖(Ψx.trans Ψy.symm) z - Axy (z - a)‖ ≤
            64 * K ^ 2 * r ^ 2 * ‖z - a‖) →
    ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j))
      (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
      (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source),
      (∀ j z i, (vx j).weakGrad z i = (g.restrictOpen U).inner (Ψx z)
        ((hu j).weakGrad (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z (EuclideanSpace.single i 1))) →
      (∀ j z i, (vy j).weakGrad z i = (g.restrictOpen U).inner (Ψy z)
        ((hu j).weakGrad (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z (EuclideanSpace.single i 1))) →
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ q in riemannianBallOf g p 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
      let M₀ := Real.exp (((d : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
        ρ ^ (2 - (d : ℝ)) * Λ
      ∀ R : ℝ, 0 < R → R ≤ ρ / 8 → ‖a‖ ≤ R →
        let η := 256 * K ^ 2 * R ^ 2
        let Rplus := (1 + η) * R
        let rminus := (1 - η) * R
        let ηinv := η / (1 - η)
        let Cplus := ((1 + η) / (1 - η)) ^ d
        let Cminus := (1 / (1 - 2 * η)) ^ d
        0 ≤ η ∧ η ≤ 1 / 64 ∧ 0 < rminus ∧ (1 + ηinv) * rminus = R ∧
        Metric.closedBall a R ⊆ (Ψx.trans Ψy.symm).source ∧
        Metric.ball (0 : E) Rplus ⊆ Ψy.source ∧
        Metric.ball (0 : E) rminus ⊆ (Ψy.trans Ψx.symm).source ∧
        Metric.ball a R ⊆ Ψx.source ∧
        ∀ P : Submodule ℝ E,
          let Q := P.map Axy.toLinearEquiv.toLinearMap
          Module.finrank ℝ Q = Module.finrank ℝ P ∧
          (DeGiorgi.weakSymmetryEnergy vx P a R ≤
            2 * Cplus * DeGiorgi.weakSymmetryEnergy vy Q 0 Rplus +
              10 * (256 : ℝ) ^ 2 * D * Cplus * M₀ * K ^ 4 * R ^ 4) ∧
          DeGiorgi.weakSymmetryEnergy vy Q 0 rminus ≤
            2 * Cminus * DeGiorgi.weakSymmetryEnergy vx P a R +
              10 * (256 : ℝ) ^ 2 * D * Cminus * M₀ * K ^ 4 * R ^ 4 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro x hx y hy Ψx hsrcx htgtx hvalx Ψy hsrcy htgty hvaly Axy a hanchor hgeo
    n u hu vx vy hgradx hgrady hs Λ henergy
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let unitBallVolume := volume.real (Metric.ball (0 : E) 1)
  let Γ := (161 / 160 : ℝ) ^ 2 / ((159 / 160 : ℝ) ^ d * unitBallVolume) *
    (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2)
  let D := (2 : ℝ) ^ ((d : ℝ) - 2) * Γ
  let M₀ := Real.exp (((d : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
    ρ ^ (2 - (d : ℝ)) * Λ
  let G : Fin n → (q : U) → TangentSpace I q := fun j q => (hu j).weakGrad q
  have hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential vx z w) j =
        (g.restrictOpen U).inner (Ψx z) (G j (Ψx z))
          (mfderiv 𝓘(ℝ, E) I Ψx z w) := by
    intro z _hz w j
    exact weakDifferential_eq_parametric_pairing
      (g := g.restrictOpen U) (G := G) Ψx vx hgradx z w j
  have hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential vy z w) j =
        (g.restrictOpen U).inner (Ψy z) (G j (Ψy z))
          (mfderiv 𝓘(ℝ, E) I Ψy z w) := by
    intro z _hz w j
    exact weakDifferential_eq_parametric_pairing
      (g := g.restrictOpen U) (G := G) Ψy vy hgrady z w j
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hk := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hcompare := two_sided_symmetry_comparison_of_normal_chart_transition
    (g := g.restrictOpen U) (G := G) Ψx Ψy vx vy hpairx hpairy Axy a
    hρ hK hKρ (by rw [hsrcy]) hanchor hgeo
  intro R hR hRρ ha
  let η := 256 * K ^ 2 * R ^ 2
  let Cplus := ((1 + η) / (1 - η)) ^ d
  let Cminus := (1 / (1 - 2 * η)) ^ d
  obtain ⟨hη, hη64, hrminus, hinvRadius, hclosed, hplusSource,
    hminusSource, hsource, hplanes⟩ := hcompare R hR hRρ ha
  change 0 ≤ η at hη
  change η ≤ 1 / 64 at hη64
  have hηone : η ≤ 1 := hη64.trans (by norm_num)
  obtain ⟨hxenergy, hyenergy⟩ :=
    scaled_average_weakEnergyDensity_bounds_on_retained_normal_transition_balls
      g p U hBU hK hι hinj hsec x hx y hy Ψx hsrcx htgtx hvalx
      Ψy hsrcy htgty hvaly hu vx vy hs henergy a R η hR hRρ ha hη hηone
  have hden : 0 < 1 - η := by linarith
  have hden2 : 0 < 1 - 2 * η := by linarith
  have hCplus : 0 ≤ Cplus :=
    pow_nonneg (div_nonneg (by linarith : 0 ≤ 1 + η) hden.le) d
  have hCminus : 0 ≤ Cminus :=
    pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hden2.le) d
  have herror (C b : ℝ) (hC : 0 ≤ C) (hb : R ^ 2 * b ≤ D * M₀) :
      10 * η ^ 2 * C * R ^ 2 * b ≤
        10 * (256 : ℝ) ^ 2 * D * C * M₀ * K ^ 4 * R ^ 4 := by
    calc
      _ = (10 * η ^ 2 * C) * (R ^ 2 * b) := by ring
      _ ≤ (10 * η ^ 2 * C) * (D * M₀) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp only [η]; ring
  refine ⟨hη, hη64, hrminus, hinvRadius, hclosed, hplusSource,
    hminusSource, hsource, ?_⟩
  intro P
  obtain ⟨hrank, _, hforward, hreverse⟩ := hplanes P
  refine ⟨hrank, ?_, ?_⟩
  · exact hforward.trans (add_le_add le_rfl (herror Cplus _ hCplus hyenergy))
  · exact hreverse.trans (add_le_add le_rfl (herror Cminus _ hCminus hxenergy))

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
