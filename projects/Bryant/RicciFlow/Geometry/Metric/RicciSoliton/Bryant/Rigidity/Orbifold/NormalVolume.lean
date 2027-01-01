/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.NormalDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.DensityPullback
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.ChartVolume

/-! # Exponentially weighted integrals in coordinates on the cylindrical end -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint Real
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The same Euclidean volume can be used with the default product measurable
space or its equal Borel presentation in the integration library. -/
theorem integrableOn_defaultVolume_of_borel_exists [mV : MeasurableSpace V] [BorelSpace V]
    (F : V → ℝ) (s : ℝ) (h : let _ : MeasurableSpace V := borel V
      let _ : BorelSpace V := ⟨rfl⟩
      ∃ R > s, IntegrableOn F {x | R < ‖x‖} volume) :
    ∃ R > s, IntegrableOn F {x | R < ‖x‖} volume := by
  have hV : mV = borel V := BorelSpace.measurable_eq
  subst mV
  exact h

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Coordinate volume density relative to ordinary Euclidean Lebesgue measure. -/
def volumeDensity (x : V) : ℝ :=
  (Measure.addHaarScalarFactor (modelHaar (E := V)) volume : ℝ) * paramDensity g C.chart x

/-- Changing the reference measure cancels the constant from the fixed Haar basis. -/
theorem lint_volumeDensity (U : Set V) (H : V → ℝ≥0∞) :
    ∫⁻ x in U, ENNReal.ofReal (C.volumeDensity x) * H x ∂volume =
      ∫⁻ x in U, ENNReal.ofReal (paramDensity g C.chart x) * H x ∂modelHaar := by
  let K := Measure.addHaarScalarFactor (modelHaar (E := V)) volume
  have hnorm := Measure.isAddLeftInvariant_eq_smul (modelHaar (E := V)) volume
  conv_rhs => rw [hnorm, setLIntegral_smul_measure]
  change _ = (K : ℝ≥0∞) * _
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro x
  rw [volumeDensity, ENNReal.ofReal_mul (NNReal.coe_nonneg _), mul_assoc,
      ENNReal.ofReal_coe_nnreal]

/-- With any realization of the coordinate volume on a measured ambient space,
a positive exponential weight survives after conversion to Euclidean measure.
The proof uses only polynomial inverse coercivity, and allows arbitrary integrable
scalars with no independently assumed measurable representative. -/
theorem integrable_half_exp_of_area {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (χ : V → Y) (q u : Y → ℝ) {b : ℝ} (hb : 0 < b)
    (hu : Integrable (fun p => exp (b * q p) * |u p|) ν)
    (hpotential : ∀ x ∈ C.chart.source, q (χ x) = ‖x‖)
    (hmeas : ∀ R > C.start, AEMeasurable χ (volume.restrict {x : V | R < ‖x‖}))
    (harea : ∀ R > C.start, ∀ H : Y → ℝ≥0∞,
      ∫⁻ x in {x : V | R < ‖x‖}, ENNReal.ofReal (C.volumeDensity x) * H (χ x) ∂volume ≤
        ∫⁻ y, H y ∂ν)
    {m : ℕ} {S : ℝ} (hco : ∀ x : V, S < ‖x‖ → ∀ z : V, ‖z‖ ^ 2 ≤ ‖x‖ ^ m * C.gram x z z) :
    ∃ R > C.start, IntegrableOn (fun x : V => exp (b / 2 * ‖x‖) * |u (χ x)|)
      {x | R < ‖x‖} volume := by
  have hpoly := (isLittleO_pow_exp_pos_mul_atTop (m * 2) (half_pos hb)).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  let R := max C.start (max S T) + 1
  let U := {x : V | R < ‖x‖}
  have hR : C.start < R := (le_max_left ..).trans_lt (lt_add_one _)
  have hS : S < R := ((le_max_left ..).trans (le_max_right ..)).trans_lt (lt_add_one _)
  have hT' : T < R := ((le_max_right ..).trans (le_max_right ..)).trans_lt (lt_add_one _)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hsub : U ⊆ C.chart.source := fun x hx => C.source_eq ▸ hR.trans hx
  have hdens (x : V) (hx : x ∈ U) : 0 < C.volumeDensity x ∧
      exp (b / 2 * ‖x‖) ≤ C.volumeDensity x * exp (b * ‖x‖) := by
    have hx₀ := C.start_pos.trans (hR.trans hx)
    have hJ := C.volume_density_lower x (pow_pos hx₀ m) (hco x (hS.trans hx))
    change (‖x‖ ^ m)⁻¹ ^ 2 ≤ C.volumeDensity x at hJ
    have hpol := hT ‖x‖ (hT'.trans hx).le
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx₀.le _),
      abs_of_pos (exp_pos _), one_mul] at hpol
    have hinv : (exp (b / 2 * ‖x‖))⁻¹ ≤ (‖x‖ ^ m)⁻¹ ^ 2 := by
      rw [inv_pow, ← pow_mul]
      exact (inv_le_inv₀ (exp_pos _) (pow_pos hx₀ _)).mpr hpol
    refine ⟨(by positivity : 0 < (‖x‖ ^ m)⁻¹ ^ 2).trans_le hJ, ?_⟩
    have he : (exp (b / 2 * ‖x‖))⁻¹ * exp (b * ‖x‖) = exp (b / 2 * ‖x‖) := by
      rw [← exp_neg, ← exp_add]
      congr 1
      ring
    exact he ▸ mul_le_mul_of_nonneg_right (hinv.trans hJ) (exp_pos _).le
  let F := fun p => exp (b * q p) * |u p|
  let Q := fun x : V => exp (b / 2 * ‖x‖) * |u (χ x)|
  let w := fun x : V => exp (-(b / 2 * ‖x‖))
  have hw : Continuous w := continuous_exp.comp ((continuous_const.mul continuous_norm).neg)
  have hD : AEMeasurable (fun x => ENNReal.ofReal (C.volumeDensity x)) (volume.restrict U) := by
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    have hv : ContinuousOn C.volumeDensity U :=
      continuousOn_const.mul ((paramDensity_contOn g (massChartC1 C.chart)).mono hsub)
    exact hv.aemeasurable hU.measurableSet
  refine ⟨R, hR, BryantOrbifold.integrable_of_density_pullback (hmeas R hR) hD ?_
    (harea R hR) hu (w := w) hw.measurable.aemeasurable ?_ ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with x hx
    exact (ENNReal.ofReal_pos.mpr (hdens x hx).1).ne'
  · filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with x hx
    change Q x = w x * F (χ x)
    simp only [Q, w, F, hpotential x (hsub hx), ← mul_assoc, ← exp_add]
    congr 2
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) hU.measurableSet] with x hx
    change ‖Q x‖ₑ ≤ ENNReal.ofReal (C.volumeDensity x) * ‖F (χ x)‖ₑ
    simp only [Q, F, hpotential x (hsub hx),
      Real.enorm_eq_ofReal (mul_nonneg (exp_pos _).le (abs_nonneg _)),
      ← ENNReal.ofReal_mul (hdens x hx).1.le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hdens x hx).2 (abs_nonneg _))

variable [T2Space M] [SigmaCompactSpace M]

/-- A smooth normal end inherits exponentially weighted Lebesgue integrability
of an intrinsically integrable field component. -/
theorem integrable_half_exp (u : M → ℝ) {b : ℝ} (hb : 0 < b)
    (hu : Integrable (fun p => exp (b * f p) * |u p|)
      (riemannianVolumeMeasure (I := I₄) (M := M) g))
    {m : ℕ} {S : ℝ} (hco : ∀ x : V, S < ‖x‖ → ∀ z : V, ‖z‖ ^ 2 ≤ ‖x‖ ^ m * C.gram x z z) :
    ∃ R > C.start, IntegrableOn (fun x : V => exp (b / 2 * ‖x‖) * |u (C.chart x)|)
      {x | R < ‖x‖} volume := by
  apply C.integrable_half_exp_of_area C.chart f u hb hu C.potential_eq _ _ hco
  · intro R hR
    have hU : IsOpen {x : V | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have he : ContinuousOn (C.chart : V → M) {x : V | R < ‖x‖} :=
      C.chart.contMDiffOn_toFun.continuousOn.mono (fun x hx => C.source_eq ▸ hR.trans hx)
    exact he.aemeasurable hU.measurableSet
  · intro R hR H
    have hU : IsOpen {x : V | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
    have hsub : {x : V | R < ‖x‖} ⊆ C.chart.source := fun x hx => C.source_eq ▸ hR.trans hx
    rw [C.lint_volumeDensity]
    have he := riemVol_param_lint g (massChartC1 C.chart) H hU.measurableSet hsub
    exact he.symm.le.trans (setLIntegral_le_lintegral _ _)

end BryantBlueprint.NormalEndChart
