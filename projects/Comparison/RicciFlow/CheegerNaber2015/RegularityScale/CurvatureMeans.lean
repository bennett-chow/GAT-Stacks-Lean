/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.DyadicCover
import RicciFlow.CheegerNaber2015.RegularityScale.RicciDoubling
import RicciFlow.CheegerNaber2015.RegularityScale.GeometricMoments

/-!
# Subcritical means of curvature from (7.15) and (7.16)

The dimension-dependent doubling factor comes from the global Ricci lower bound.
The two analytic inputs concern the harmonic radius and the measured curvature
on individual interior balls in (7.15). The conclusion is the mean on the
original unit ball in (7.19).
-/

noncomputable section
open Set MeasureTheory Manifold
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure RegularityScale

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem average_curvature_unitBall_of_harmonicRadius_local_integral
    (hn : 2 ≤ n) (g : SmoothRiemannianMetric (𝓡 n) M) (o : M)
    (hg : RiemannianMetricComplete g) (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1)))
    {p q A C v : ℝ} (hq : 0 < q) (hqp : q < p) (hA : 0 ≤ A) (hC : 0 ≤ C) (hv : 0 < v)
    (hV : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1))
    (hlocal : ∀ x ∈ riemannianBallOf g o 1, ∀ t : ℝ, 0 < t → t ≤ 1 / 8 →
      ENNReal.ofReal (2 * t) < harmonicRadius g x →
      ∫⁻ y in riemannianBallOf g x t, ENNReal.ofReal (riemannCurvatureNorm g y ^ q)
        ∂riemannianVolumeMeasure (𝓡 n) M g ≤ ENNReal.ofReal C * ENNReal.ofReal (t ^ (-(2*q))) *
          riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g x t))
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g
      (riemannianTube g r (riemannianBallOf g o 1 ∩ {x | harmonicRadius g x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal A * ENNReal.ofReal (r ^ (2*p))) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) (riemannianBallOf g o 1)
        (riemannianVolumeMeasure (𝓡 n) M g) ∧
      (∫ x in riemannianBallOf g o 1, riemannCurvatureNorm g x ^ q
        ∂riemannianVolumeMeasure (𝓡 n) M g) /
        (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1) ≤
        C * (unitDoublingFactor n)^3 * (8:ℝ)^(2*q) *
          (unitDoublingFactor n + (A / (1 - (1/2 : ℝ)^(2*(p-q)))) / v) := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g o 1
  let f (x : M) := riemannCurvatureNorm g x ^ q
  let F (x : M) := ENNReal.ofReal (f x)
  let D := unitDoublingFactor n
  let θ := (1/2 : ℝ) ^ (2*(p-q))
  let B := C * D^3 * (8:ℝ)^(2*q)
  let E := A / (1 - θ)
  have hm (x : M) (r : ℝ) : MeasurableSet (riemannianBallOf g x r) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have hb := measure_le_of_tube_and_local_energy g μ (μ.withDensity F) U hq hqp
    (ENNReal.ofReal C) ((ENNReal.ofReal D)^3) (ENNReal.ofReal A) ENNReal.ofReal_ne_top
    (withDensity_absolutelyContinuous μ F)
    (fun x _ _ ha ha1 => volume_sixfold_of_ricci_lower hn g hg hRic x ha ha1)
    (fun x hx t ht ht1 hr => by rw [withDensity_apply F (hm x t)]; exact hlocal x hx t ht ht1 hr)
    hT
  rw [withDensity_apply F (hm o 1)] at hb
  have hT2 : riemannianTube g 1 U ⊆ riemannianBallOf g o 2 := by
    rintro y ⟨x, hx, hy⟩
    change riemannianEDistOf g o x < ENNReal.ofReal 1 at hx
    change riemannianEDistOf g x y < ENNReal.ofReal 1 at hy
    change riemannianEDistOf g o y < ENNReal.ofReal 2
    refine (riemannianEDistOf_triangle g o x y).trans_lt ((ENNReal.add_lt_add hx hy).trans_eq ?_)
    norm_num
  have hTvol : μ (riemannianTube g 1 U) ≤ ENNReal.ofReal D * μ U :=
    (measure_mono hT2).trans (by
      simpa using volume_double_of_ricci_lower hn g hg hRic o (a := 1) zero_lt_one le_rfl)
  have hD : 0 < D := unitDoublingFactor_pos hn
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
  have hθ : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hD.le _)) (Real.rpow_nonneg (by norm_num) _)
  have hE : 0 ≤ E := div_nonneg hA (sub_pos.mpr hθ).le
  have hU : 0 < μ.real U := hv.trans_le hV
  have hUf : μ U ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hU).2.ne
  have he : ENNReal.ofReal E = ENNReal.ofReal A * (1 - ENNReal.ofReal θ)⁻¹ := by
    dsimp only [E]
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hθ), ENNReal.ofReal_sub _ hθ0,
      ENNReal.ofReal_one, div_eq_mul_inv]
  have hbound : ∫⁻ x in U, F x ∂μ ≤ ENNReal.ofReal (B * (D * μ.real U + E)) := by
    refine hb.trans ?_
    simp only [ENNReal.ofReal_mul hB,
      ENNReal.ofReal_add (mul_nonneg hD.le ENNReal.toReal_nonneg) hE,
      ENNReal.ofReal_mul hD.le, measureReal_def, ENNReal.ofReal_toReal hUf, he]
    rw [show ENNReal.ofReal B = ENNReal.ofReal C * (ENNReal.ofReal D)^3 *
        ENNReal.ofReal ((8:ℝ)^(2*q)) by
      dsimp only [B]
      rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hD.le _)), ENNReal.ofReal_mul hC,
        ENNReal.ofReal_pow hD.le]]
    exact mul_le_mul' le_rfl (add_le_add hTvol le_rfl)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hmf : Measurable f := (continuous_riemannCurvatureNorm g).measurable.pow_const q
  have hf : 0 ≤ᵐ[μ.restrict U] f :=
    .of_forall fun x => Real.rpow_nonneg (riemannCurvatureNorm_nonneg g x) _
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmf.aestronglyMeasurable hf).mp hfin, ?_⟩
  change (∫ x in U, f x ∂μ) / μ.real U ≤ B * (D + E / v)
  rw [integral_eq_lintegral_of_nonneg_ae hf hmf.aestronglyMeasurable]
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  have hR := mul_nonneg hB (add_nonneg (mul_nonneg hD.le (measureReal_nonneg (μ := μ) (s := U))) hE)
  rw [ENNReal.toReal_ofReal hR] at hr
  calc
    _ ≤ (B * (D * μ.real U + E)) / μ.real U := div_le_div_of_nonneg_right hr hU.le
    _ = B * (D + E / μ.real U) := by field_simp [hU.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_left hE hv hV) D) hB

end DifferentialGeometry
