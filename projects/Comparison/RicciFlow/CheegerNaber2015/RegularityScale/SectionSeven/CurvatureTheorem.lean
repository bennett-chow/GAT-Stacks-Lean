/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.LocalMeasure

/-! # Curvature integrability from the harmonic-radius tubular estimate -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Tensor0SBundle Integral.Measure HarmonicRadius RegularityScale

/-- The subcritical curvature bound for a prescribed tube exponent 2p and moment q<p. -/
def curvatureBoundFromTubes (n : ℕ) (m L p q A v : ℝ) :=
  let D := unitDoublingFactor n
  let C := chartCurvatureMomentConstant n m L (n - 1 : ℝ)
  let S := (A / v + D) * (harmonicInteriorFactor m) ^ (2 * p)
  C * D ^ 3 * (8 : ℝ) ^ (2 * q) * (D + S / (1 - (1 / 2 : ℝ) ^ (2 * (p - q))))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
    [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Equations (7.13)–(7.19) from geometric data and the single tubular estimate (7.16),
with a fixed pair of chart ellipticity factors in arbitrary dimension. -/
theorem average_curvature_of_elliptic_harmonic_radius_tubes
    (hn : 2 ≤ n) (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1)
    (o : M) {m L p q A v : ℝ} (hm : 0 < m) (hq : 0 < q) (hq2 : q ≤ 2) (hqp : q < p)
    (hA : 0 ≤ A) (hv : 0 < v)
    (hV : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1))
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g
      (riemannianTube g r (riemannianBallOf g o 1 ∩
        {x | ellipticHarmonicRadius g m L x ≤ ENNReal.ofReal r})) ≤
          ENNReal.ofReal A * ENNReal.ofReal (r ^ (2 * p))) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) (riemannianBallOf g o 1)
        (riemannianVolumeMeasure (𝓡 n) M g) ∧
      (∫ x in riemannianBallOf g o 1, riemannCurvatureNorm g x ^ q
        ∂riemannianVolumeMeasure (𝓡 n) M g) /
          (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1) ≤
            curvatureBoundFromTubes n m L p q A v := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g o 1
  let ρ := ellipticHarmonicRadius g m L
  let a := harmonicInteriorFactor m
  let C := chartCurvatureMomentConstant n m L ((n : ℝ) - 1)
  let D := unitDoublingFactor n
  let V := μ.real U
  let S := (A / v + D) * a ^ (2 * p)
  let θ := (1 / 2 : ℝ) ^ (2 * (p - q))
  let E := S / (1 - θ)
  let B := C * D ^ 3 * (8 : ℝ) ^ (2 * q)
  let f (x : M) := riemannCurvatureNorm g x ^ q
  let F (x : M) := ENNReal.ofReal (f x)
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hκ : 0 ≤ (n : ℝ) - 1 := by linarith
  have hC : 0 ≤ C := chartCurvatureMomentConstant_nonneg hn m L hκ
  have hD : 0 < D := unitDoublingFactor_pos hn
  have ha : 1 ≤ a := harmonicInteriorFactor_ge_one hm
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hS : 0 ≤ S := mul_nonneg (add_nonneg (div_nonneg hA hv.le) hD.le) (Real.rpow_nonneg ha0 _)
  have hθ : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
  have hE : 0 ≤ E := div_nonneg hS (sub_pos.mpr hθ).le
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hD.le _)) (Real.rpow_nonneg (by norm_num) _)
  have hV0 : 0 < V := hv.trans_le hV
  have hUf : μ U ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hV0).2.ne
  have hUeq : ENNReal.ofReal V = μ U := ENNReal.ofReal_toReal hUf
  have hRic' := ricciLower_of_hilbertSchmidt_bound g hRic
  have htU : riemannianTube g 1 U ⊆ riemannianBallOf g o 2 := by
    rintro y ⟨x, hx, hy⟩
    change riemannianEDistOf g o x < ENNReal.ofReal 1 at hx
    change riemannianEDistOf g x y < ENNReal.ofReal 1 at hy
    change riemannianEDistOf g o y < ENNReal.ofReal 2
    exact (riemannianEDistOf_triangle g o x y).trans_lt
      ((ENNReal.add_lt_add hx hy).trans_eq (by norm_num))
  have hvol : μ (riemannianTube g 1 U) ≤ ENNReal.ofReal (D * V) := by
    rw [ENNReal.ofReal_mul hD.le, hUeq]
    exact (measure_mono htU).trans (by
      simpa using volume_double_of_ricci_lower hn g hg hRic' o (a := 1) zero_lt_one le_rfl)
  have hmax : max A (D * V) ≤ (A / v + D) * V := by
    rw [add_mul]
    refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg (div_nonneg hA hv.le) hV0.le))
    have hAv : A / v * v = A := div_mul_cancel₀ _ hv.ne'
    nlinarith [mul_le_mul_of_nonneg_left hV (div_nonneg hA hv.le), mul_nonneg hD.le hV0.le]
  have hmeas (x : M) (r : ℝ) : MeasurableSet (riemannianBallOf g x r) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have ht (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      μ (riemannianTube g r (U ∩ {x | cappedInteriorRadius ρ a x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal (S * V) * ENNReal.ofReal (r ^ (2 * p)) := by
    apply (tube_bound_cappedInteriorRadius g μ U ρ ha (by linarith : 0 ≤ 2 * p)
      (ENNReal.ofReal A) (ENNReal.ofReal (D * V)) hvol hT hr hr1).trans
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (hA.trans (le_max_left _ _))]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg ha0 _)).trans_eq (by dsimp [S]; ring)
  have hb := measure_le_of_tube_and_local_energy g μ (μ.withDensity F) U hq hqp
    (ENNReal.ofReal C) ((ENNReal.ofReal D)^3) (ENNReal.ofReal (S * V)) ENNReal.ofReal_ne_top
    (withDensity_absolutelyContinuous μ F)
    (fun x _ _ ha' ha1 => volume_sixfold_of_ricci_lower hn g hg hRic' x ha' ha1)
    (fun x _ _ hR _ hρ => by
      rw [withDensity_apply F (hmeas x _)]
      exact lintegral_curvature_of_elliptic_radius hn g hg hRic' hm hκ x hR hq.le hq2 hρ
        (fun y _ => hRic y))
    ht
  rw [withDensity_apply F (hmeas o 1)] at hb
  have hBE : ENNReal.ofReal B = ENNReal.ofReal C * (ENNReal.ofReal D) ^ 3 *
      ENNReal.ofReal ((8 : ℝ) ^ (2 * q)) := by
    dsimp only [B]
    rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hD.le _)), ENNReal.ofReal_mul hC,
      ENNReal.ofReal_pow hD.le]
  have hEE : ENNReal.ofReal (E * V) =
      ENNReal.ofReal (S * V) * (1 - ENNReal.ofReal θ)⁻¹ := by
    have heq : E * V = (S * V) / (1 - θ) := by dsimp [E]; ring
    rw [heq, ENNReal.ofReal_div_of_pos (sub_pos.mpr hθ), ENNReal.ofReal_sub _ hθ0,
      ENNReal.ofReal_one, div_eq_mul_inv]
  have hraw : ∫⁻ x in U, F x ∂μ ≤ ENNReal.ofReal (B * ((D + E) * V)) := by
    rw [add_mul, ENNReal.ofReal_mul hB,
      ENNReal.ofReal_add (mul_nonneg hD.le hV0.le) (mul_nonneg hE hV0.le), hBE, hEE]
    exact hb.trans (mul_le_mul' le_rfl (add_le_add hvol le_rfl))
  have hmf : Measurable f := (continuous_riemannCurvatureNorm g).measurable.pow_const q
  have hf : 0 ≤ᵐ[μ.restrict U] f := .of_forall fun x =>
    Real.rpow_nonneg (riemannCurvatureNorm_nonneg g x) _
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmf.aestronglyMeasurable hf).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw), ?_⟩
  change (∫ x in U, f x ∂μ) / V ≤ B * (D + E)
  rw [integral_eq_lintegral_of_nonneg_ae hf hmf.aestronglyMeasurable, div_le_iff₀ hV0]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [ENNReal.toReal_ofReal (mul_nonneg hB (mul_nonneg (add_nonneg hD.le hE) hV0.le))] at hreal
  exact hreal.trans_eq (mul_assoc _ _ _).symm

end DifferentialGeometry
