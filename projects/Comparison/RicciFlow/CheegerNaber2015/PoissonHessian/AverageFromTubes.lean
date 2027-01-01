/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.RescaledTube
import RicciFlow.CheegerNaber2015.RegularityScale.RicciDoubling

/-! # Global subcritical moments from local radius charges and tubular bounds -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Tensor0SBundle Integral.Measure RegularityScale

/-- The dimensional packing factor and the geometric series for a prescribed scale. -/
def momentBoundFromTubes (n : ℕ) (a C s q A v : ℝ) :=
  let D := unitDoublingFactor n
  let S := (A / v + D) * a ^ s
  C * D ^ 3 * (8 : ℝ) ^ q * (D + S / (1 - (1 / 2 : ℝ) ^ (s-q)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
    [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The dyadic disjoint-ball argument for a nonnegative local energy density. The
tube exponent s exceeds the power q of the local charge. The function need only be
measurable on the original unit ball. -/
theorem average_of_radius_charges (hn : 2 ≤ n) (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (o : M)
    (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1))) (ρ : M → ℝ≥0∞)
    {a C s q A v : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hq : 0 < q) (hqs : q < s)
    (hA : 0 ≤ A) (hv : 0 < v)
    (hV : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1))
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g
      (riemannianTube g r (riemannianBallOf g o 1 ∩ {x | ρ x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal A * ENNReal.ofReal (r ^ s))
    (f : M → ℝ) (h0 : ∀ x ∈ riemannianBallOf g o 1, 0 ≤ f x)
    (hfm : AEStronglyMeasurable f ((riemannianVolumeMeasure (𝓡 n) M g).restrict
      (riemannianBallOf g o 1)))
    (hlocal : ∀ x ∈ riemannianBallOf g o 1, ∀ t : ℝ, 0 < t → t ≤ 1/8 →
      ENNReal.ofReal (2*t) < cappedInteriorRadius ρ a x →
      (∫⁻ y in riemannianBallOf g x t, ENNReal.ofReal (f y) ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
        ENNReal.ofReal C * ENNReal.ofReal (t ^ (-q)) *
          riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g x t)) :
    IntegrableOn f (riemannianBallOf g o 1) (riemannianVolumeMeasure (𝓡 n) M g) ∧
      (⨍ x in riemannianBallOf g o 1, f x ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
        momentBoundFromTubes n a C s q A v := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let U := riemannianBallOf g o 1
  let D := unitDoublingFactor n
  let V := μ.real U
  let S := (A / v + D) * a ^ s
  let θ := (1 / 2 : ℝ) ^ (s-q)
  let E := S / (1 - θ)
  let B := C * D ^ 3 * (8 : ℝ) ^ q
  let F (x : M) := ENNReal.ofReal (f x)
  have hD : 0 < D := unitDoublingFactor_pos hn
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
      simpa using volume_double_of_ricci_lower hn g hg hRic o (a := 1) zero_lt_one le_rfl)
  have hmax : max A (D * V) ≤ (A / v + D) * V := by
    rw [add_mul]
    refine max_le ?_ (le_add_of_nonneg_left (mul_nonneg (div_nonneg hA hv.le) hV0.le))
    have hAv : A / v * v = A := div_mul_cancel₀ _ hv.ne'
    nlinarith [mul_le_mul_of_nonneg_left hV (div_nonneg hA hv.le), mul_nonneg hD.le hV0.le]
  have hmeas (x : M) (r : ℝ) : MeasurableSet (riemannianBallOf g x r) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have ht (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      μ (riemannianTube g r (U ∩ {x | cappedInteriorRadius ρ a x ≤ ENNReal.ofReal r})) ≤
        ENNReal.ofReal (S * V) * ENNReal.ofReal (r ^ s) := by
    apply (tube_bound_cappedInteriorRadius g μ U ρ ha (by linarith : 0 ≤ s)
      (ENNReal.ofReal A) (ENNReal.ofReal (D * V)) hvol hT hr hr1).trans
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (hA.trans (le_max_left _ _))]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg ha0 _)).trans_eq (by dsimp [S]; ring)
  have hb := measure_le_of_tube_and_local_energy g μ (μ.withDensity F) U (p := s/2) (q := q/2)
    (by linarith) (by linarith)
    (ENNReal.ofReal C) ((ENNReal.ofReal D)^3) (ENNReal.ofReal (S * V)) ENNReal.ofReal_ne_top
    (withDensity_absolutelyContinuous μ F)
    (fun x _ _ ha' ha1 => volume_sixfold_of_ricci_lower hn g hg hRic x ha' ha1)
    (fun x hx t hR ht hρ => by
      rw [withDensity_apply F (hmeas x _)]
      simpa only [show 2*(q/2) = q by ring] using hlocal x hx t hR ht hρ)
    (by simpa only [show 2*(s/2) = s by ring] using ht)
  simp only [show 2*(q/2) = q by ring,show 2*(s/2-q/2) = s-q by ring] at hb
  rw [withDensity_apply F (hmeas o 1)] at hb
  have hBE : ENNReal.ofReal B = ENNReal.ofReal C * (ENNReal.ofReal D) ^ 3 *
      ENNReal.ofReal ((8 : ℝ) ^ q) := by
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
  have hf : 0 ≤ᵐ[μ.restrict U] f := by
    filter_upwards [ae_restrict_mem (μ := μ) (hmeas o 1)] with x hx
    exact h0 x hx
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hfm hf).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw), ?_⟩
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul]
  change (∫ x in U, f x ∂μ) / V ≤ B * (D + E)
  rw [integral_eq_lintegral_of_nonneg_ae hf hfm, div_le_iff₀ hV0]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [ENNReal.toReal_ofReal (mul_nonneg hB (mul_nonneg (add_nonneg hD.le hE) hV0.le))] at hreal
  exact hreal.trans_eq (mul_assoc _ _ _).symm

end DifferentialGeometry.PoissonHessian
