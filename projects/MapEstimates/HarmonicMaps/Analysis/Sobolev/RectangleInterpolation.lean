/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CylinderInterpolation
import HarmonicMaps.Analysis.Calculus.AbsolutelyContinuousInterpolation
import HarmonicMaps.Analysis.Sobolev.CylindricalExtension
import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous.Energy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Actual interval witnesses and rectangle interpolation

Absolute continuity and actual square-integrable derivatives construct the
coordinate H1 witnesses by integration by parts and measure-preserving interval
coordinates. The same witnesses produce the literal affine rectangle, its
stored derivatives, its energy bound and all four exact edge values.

The square-rectangle endpoint combines energy and distance control with one
budget. Neither target membership nor boundary collar agreement is assumed or
concluded. The interval coordinate helper is shared by the AC and energy proofs.
-/

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal ContDiff

namespace DeGiorgi

private def intervalCoordinate : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem intervalCoordinate_apply (x : EuclideanSpace ℝ (Fin 1)) :
    intervalCoordinate x = x 0 := rfl

private theorem intervalCoordinate_measurePreserving :
    MeasurePreserving intervalCoordinate := by
  convert (volume_preserving_funUnique (Fin 1) ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 1)) using 1
  rfl

private theorem ac_coordinate_deriv_ae {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hab : a ≤ b) (j : Fin n) :
    deriv (fun t => u t j) =ᵐ[volume.restrict (Icc a b)]
      (fun t => deriv u t j) := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hu.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht htab
  have hdiff := ht (by simpa only [uIcc_of_le hab] using htab)
  simpa only [EuclideanSpace.coe_proj, Function.comp_def] using!
    (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp_hasDerivAt t hdiff.hasDerivAt).deriv

/-- An actual coordinate `H¹` witness on an interval, constructed from the given
AC curve. Its stored gradient is the corresponding coordinate of the actual
vector derivative, at every point. -/
def MemW1pWitness.ofAbsolutelyContinuousComponent {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b))) (j : Fin n) :
    MemW1pWitness 2 (fun x : EuclideanSpace ℝ (Fin 1) => u (x 0) j)
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo a b} := by
  let e := intervalCoordinate
  have he : MeasurePreserving e
      (volume.restrict (e ⁻¹' Ioo a b)) (volume.restrict (Ioo a b)) :=
    intervalCoordinate_measurePreserving.restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (Ioo a b)
  have huc : ContinuousOn u (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hu.continuousOn
  have hum : MemLp u 2 (volume.restrict (Ioo a b)) :=
    (huc.memLp_restrict_compact isCompact_Icc 2).mono_measure
      (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
  have hdum : MemLp (deriv u) 2 (volume.restrict (Ioo a b)) :=
    hdu.mono_measure (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
  refine
    { memLp := (hum.continuousLinearMap_comp
        (EuclideanSpace.proj (𝕜 := ℝ) j)).comp_measurePreserving he
      weakGrad := fun x => WithLp.toLp 2 (fun _ : Fin 1 => deriv u (x 0) j)
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · intro i
    exact (hdum.continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) j)).comp_measurePreserving he
  · intro i
    change HasWeakPartialDeriv i ((fun t => deriv u t j) ∘ e)
      ((fun t => u t j) ∘ e) (e ⁻¹' Ioo a b)
    apply hasWeakPartialDeriv_comp_continuousLinearEquiv e
      intervalCoordinate_measurePreserving i
    intro φ hφ _ hφs
    have hedir : e (EuclideanSpace.single i 1) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)) 0 = 1
      rw [Subsingleton.elim i 0]
      simp
    rw [hedir]
    simp only [fderiv_apply_one_eq_deriv]
    have hφa : φ a = 0 := by
      by_contra h
      exact (lt_irrefl a) (hφs (subset_tsupport φ h)).1
    have hφb : φ b = 0 := by
      by_contra h
      exact (lt_irrefl b) (hφs (subset_tsupport φ h)).2
    have hφac : AbsolutelyContinuousOnInterval φ a b :=
      (hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hju : AbsolutelyContinuousOnInterval (fun t => u t j) a b :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).lipschitzWith.comp_absolutelyContinuousOnInterval hu
    have hibp := hju.integral_mul_deriv_eq_deriv_mul hφac
    rw [hφa, hφb, mul_zero, mul_zero, sub_self, zero_sub,
      intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
    refine hibp.trans ?_
    congr 1
    apply integral_congr_ae
    have hc := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
      (ac_coordinate_deriv_ae hu hab.le j)
    filter_upwards [hc] with t ht
    rw [ht]

theorem MemW1pWitness.ofAbsolutelyContinuousComponent_weakGrad {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (MemW1pWitness.ofAbsolutelyContinuousComponent hab hu hdu j).weakGrad x i =
      deriv u (x 0) j := rfl

theorem weakEnergyDensity_ofAbsolutelyContinuousComponents {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (x : EuclideanSpace ℝ (Fin 1)) :
    weakEnergyDensity (MemW1pWitness.ofAbsolutelyContinuousComponent hab hu hdu) x =
      ‖deriv u (x 0)‖ ^ 2 := by
  have hcol : weakGradientColumn
      (MemW1pWitness.ofAbsolutelyContinuousComponent hab hu hdu) x 0 = deriv u (x 0) := by
    ext j
    rfl
  simp only [weakEnergyDensity, Fin.sum_univ_one, hcol]

/-- The literal rectangle interpolation, with height coordinate `x 0` and base
coordinate `x 1`. This includes all four edges as pointwise values. -/
def rectangleInterpolation {n : ℕ}
    (u v : ℝ → EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin n) :=
  (1 - x 0 / h) • u (x 1) + (x 0 / h) • v (x 1)

/-- Actual `H¹` coordinate witnesses for two AC interval curves with `L²`
derivatives. The construction uses no assumed trace or weak derivative law. -/
def rectangleInterpolationWitness {n : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n)} {a b h : ℝ}
    (hab : a < b) (hh : 0 < h)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b))) (j : Fin n) :
    MemW1pWitness 2 (fun x => rectangleInterpolation u v h x j)
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b} :=
  linearCylinderInterpolationWitness
    (d := 1) (n := n)
    (Ω := {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Ioo a b})
    (u := fun z : EuclideanSpace ℝ (Fin 1) => u (z 0))
    (v := fun z : EuclideanSpace ℝ (Fin 1) => v (z 0))
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
    (MemW1pWitness.ofAbsolutelyContinuousComponent hab hu hdu)
    (MemW1pWitness.ofAbsolutelyContinuousComponent hab hv hdv) hh j

/-- The constructed rectangle has the actual affine axial derivative. -/
theorem rectangleInterpolationWitness_weakGrad_zero {n : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n)} {a b h : ℝ}
    (hab : a < b) (hh : 0 < h)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b)))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin 2)) :
    (rectangleInterpolationWitness hab hh hu hv hdu hdv j).weakGrad x 0 =
      (v (x 1) j - u (x 1) j) / h := rfl

/-- The constructed rectangle has the actual affine spatial derivative. -/
theorem rectangleInterpolationWitness_weakGrad_one {n : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n)} {a b h : ℝ}
    (hab : a < b) (hh : 0 < h)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b)))
    (j : Fin n) (x : EuclideanSpace ℝ (Fin 2)) :
    (rectangleInterpolationWitness hab hh hu hv hdu hdv j).weakGrad x 1 =
      (1 - x 0 / h) * deriv u (x 1) j + (x 0 / h) * deriv v (x 1) j := rfl

theorem rectangleInterpolation_boundary {n : ℕ}
    (u v : ℝ → EuclideanSpace ℝ (Fin n)) {h : ℝ} (hh : 0 < h)
    (a b s t : ℝ) :
    rectangleInterpolation u v h (WithLp.toLp 2 ![0, s]) = u s ∧
    rectangleInterpolation u v h (WithLp.toLp 2 ![h, s]) = v s ∧
    rectangleInterpolation u v h (WithLp.toLp 2 ![t, a]) =
      (1 - t / h) • u a + (t / h) • v a ∧
    rectangleInterpolation u v h (WithLp.toLp 2 ![t, b]) =
      (1 - t / h) • u b + (t / h) • v b := by
  simp [rectangleInterpolation, hh.ne']

private theorem intervalCoordinate_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ z in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo a b}, f (z 0)) =
      ∫ s in Icc a b, f s := by
  have he := intervalCoordinate_measurePreserving.restrict_preimage_emb
    intervalCoordinate.toHomeomorph.measurableEmbedding (Ioo a b)
  exact (he.integral_comp intervalCoordinate.toHomeomorph.measurableEmbedding f).trans
    integral_Icc_eq_integral_Ioo.symm

/-- The energy of the actual rectangle witness is bounded by the boundary
derivative energies and the actual `L²` discrepancy, with no factor `1/2`. -/
theorem integral_weakEnergyDensity_rectangleInterpolation_le {n : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n)} {a b h : ℝ}
    (hab : a < b) (hh : 0 < h)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b))) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b},
      weakEnergyDensity (rectangleInterpolationWitness hab hh hu hv hdu hdv) x) ≤
      h * ((∫ s in Icc a b, ‖deriv u s‖ ^ 2) +
        ∫ s in Icc a b, ‖deriv v s‖ ^ 2) +
      h⁻¹ * (∫ s in Icc a b, ‖u s - v s‖ ^ 2) := by
  have hbound :
      (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b},
        weakEnergyDensity (rectangleInterpolationWitness hab hh hu hv hdu hdv) x) ≤
      h * (∫ z in {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Ioo a b},
        weakEnergyDensity (MemW1pWitness.ofAbsolutelyContinuousComponent hab hu hdu) z +
          weakEnergyDensity (MemW1pWitness.ofAbsolutelyContinuousComponent hab hv hdv) z) +
      h⁻¹ * (∫ z in {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Ioo a b},
        ‖v (z 0) - u (z 0)‖ ^ 2) :=
    integral_weakEnergyDensity_linearCylinderInterpolation_le
      (d := 1) (n := n)
      (Ω := {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ Ioo a b})
      (u := fun z : EuclideanSpace ℝ (Fin 1) => u (z 0))
      (v := fun z : EuclideanSpace ℝ (Fin 1) => v (z 0))
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
      (MemW1pWitness.ofAbsolutelyContinuousComponent hab hu hdu)
      (MemW1pWitness.ofAbsolutelyContinuousComponent hab hv hdv) hh
  have hEu : weakEnergyDensity (MemW1pWitness.ofAbsolutelyContinuousComponent hab hu hdu) =
      (fun z => ‖deriv u (z 0)‖ ^ 2) :=
    funext (weakEnergyDensity_ofAbsolutelyContinuousComponents hab hu hdu)
  have hEv : weakEnergyDensity (MemW1pWitness.ofAbsolutelyContinuousComponent hab hv hdv) =
      (fun z => ‖deriv v (z 0)‖ ^ 2) :=
    funext (weakEnergyDensity_ofAbsolutelyContinuousComponents hab hv hdv)
  rw [hEu, hEv] at hbound
  rw [intervalCoordinate_integral (fun s => ‖deriv u s‖ ^ 2 + ‖deriv v s‖ ^ 2),
    intervalCoordinate_integral (fun s => ‖v s - u s‖ ^ 2)] at hbound
  rw [integral_add hdu.norm.integrable_sq hdv.norm.integrable_sq] at hbound
  simpa only [norm_sub_rev] using hbound

/-- Distance control for the same rectangle map whose actual Sobolev witness
and energy bound were constructed above. -/
theorem infDist_rectangleInterpolation_sq_le {n : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n)} {a b ε h : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hεab : ε ≤ b - a) (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x 0 ∈ Icc 0 h ∧ x 1 ∈ Icc a b) :
    Metric.infDist (rectangleInterpolation u v h x) (u '' Icc a b ∪ v '' Icc a b) ^ 2 ≤
      4 * ε * ((∫ s in Icc a b, ‖deriv u s‖ ^ 2) +
        ∫ s in Icc a b, ‖deriv v s‖ ^ 2) +
      2 * ε⁻¹ * (∫ s in Icc a b, ‖u s - v s‖ ^ 2) :=
  DifferentialGeometry.Analysis.infDist_affine_interpolation_sq_le_ac_energy_and_discrepancy
    hu hv hdu hdv hε hεab hh hx.2 hx.1

/-- The square-rectangle form used in the single-valued interpolation step.
Both estimates use the same actual rectangle witness and the common budget
`E + ε⁻² D`. This does not impose a target constraint on the interpolant. -/
theorem rectangleInterpolation_energy_and_distance {n : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n)} {a b ε : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hdu : MemLp (deriv u) 2 (volume.restrict (Icc a b)))
    (hdv : MemLp (deriv v) 2 (volume.restrict (Icc a b)))
    (hε : 0 < ε) (hεab : ε ≤ b - a) :
    let hab : a < b := by linarith
    let hh : 0 < b - a := sub_pos.mpr hab
    let E := (∫ s in Icc a b, ‖deriv u s‖ ^ 2) +
      ∫ s in Icc a b, ‖deriv v s‖ ^ 2
    let D := ∫ s in Icc a b, ‖u s - v s‖ ^ 2
    (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo 0 (b - a) ∧ x 1 ∈ Ioo a b},
      weakEnergyDensity (rectangleInterpolationWitness hab hh hu hv hdu hdv) x) ≤
        (b - a) * (E + ε⁻¹ ^ 2 * D) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), x 0 ∈ Icc 0 (b - a) ∧ x 1 ∈ Icc a b →
      Metric.infDist (rectangleInterpolation u v (b - a) x)
        (u '' Icc a b ∪ v '' Icc a b) ^ 2 ≤ 4 * ε * (E + ε⁻¹ ^ 2 * D) := by
  dsimp only
  have hh : 0 < b - a := lt_of_lt_of_le hε hεab
  have hab : a < b := sub_pos.mp hh
  have hD : 0 ≤ ∫ s in Icc a b, ‖u s - v s‖ ^ 2 :=
    integral_nonneg fun s => sq_nonneg _
  have hcoef : (b - a)⁻¹ ≤ (b - a) * ε⁻¹ ^ 2 := by
    have hi : (b - a)⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hh hε).2 hεab
    have hm := mul_le_mul_of_nonneg_right hεab (sq_nonneg ε⁻¹)
    have he : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp [hε.ne']
    rw [he] at hm
    exact hi.trans hm
  constructor
  · refine (integral_weakEnergyDensity_rectangleInterpolation_le
      hab hh hu hv hdu hdv).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hcoef hD]
  · intro x hx
    refine (infDist_rectangleInterpolation_sq_le hu hv hdu hdv hε hεab hh x hx).trans ?_
    have he : 4 * ε * ε⁻¹ ^ 2 = 4 * ε⁻¹ := by field_simp [hε.ne']
    nlinarith [mul_nonneg (inv_nonneg.mpr hε.le) hD,
      congrArg (fun c => c * (∫ s in Icc a b, ‖u s - v s‖ ^ 2)) he]

end DeGiorgi

end
