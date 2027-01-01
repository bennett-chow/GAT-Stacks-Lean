/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.MeasureTheory.Affine
import HarmonicMaps.QuantitativeStratification.TangentialEnergyMeasure

/-!
# Scale invariance of quantitative symmetry

Tangential weak energy scales quadratically with the differential. Both terms in
the symmetry integrand transform together, and normalized averages cancel the
spatial Jacobian. The result is an exact equivalence of the symmetry predicates,
including their positive-radius and domain-containment requirements.

Source convention: Chow--Jiang--Naber, `Chapter1.tex`, `eq: 1.23 11262024`,
snapshot `received-2026-10-23`; the scale reduction in `Chapter7.tex`, `t:L2_subspace`.
-/

open MeasureTheory Set
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
/-- Tangential energy scales by the square of a nonzero scalar dilation. -/
theorem weakTangentialEnergyDensity_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : E) {r : ℝ} (hr : r ≠ 0) (L : Submodule ℝ E) (x : E) :
    weakTangentialEnergyDensity (fun j => (hu j).compAddSmul b hr) L x =
      r ^ 2 * weakTangentialEnergyDensity hu L (b + r • x) := by
  simp only [weakTangentialEnergyDensity_eq_sum _ L (stdOrthonormalBasis ℝ L),
    weakDifferential_compAddSmul, smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

/-- The symmetry score is invariant under matching positive spatial scaling. -/
theorem weakSymmetryEnergy_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (b a : E) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    weakSymmetryEnergy (fun j => (hu j).compAddSmul b hr.ne') L a s =
      weakSymmetryEnergy hu L (b + r • a) (r * s) := by
  let f : E → ℝ := fun z => (r * s) ^ 2 * weakTangentialEnergyDensity hu L z +
    ‖weakDifferential hu z (Lᗮ.starProjection (z - (b + r • a)))‖ ^ 2
  have hpair (x : E) : s ^ 2 *
      weakTangentialEnergyDensity (fun j => (hu j).compAddSmul b hr.ne') L x +
      ‖weakDifferential (fun j => (hu j).compAddSmul b hr.ne') x
        (Lᗮ.starProjection (x - a))‖ ^ 2 = f (b + r • x) := by
    simp only [f, weakTangentialEnergyDensity_compAddSmul, weakDifferential_compAddSmul,
      smul_apply, add_sub_add_left_eq_sub, ← smul_sub, map_smul]
    ring
  unfold weakSymmetryEnergy
  simp_rw [hpair]
  rw [← Metric.preimage_add_smul_ball b a hr s]
  exact setAverage_comp_add_smul volume f b hr.ne' _

/-- Quantitative symmetry is exactly preserved under positive affine rescaling. -/
theorem isQuantitativelySymmetric_compAddSmul_iff
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (k : ℕ) (ε : ℝ) (b a : E) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IsQuantitativelySymmetric (fun j => (hu j).compAddSmul b hr.ne') k ε a s ↔
      IsQuantitativelySymmetric hu k ε (b + r • a) (r * s) := by
  have hsurj : Function.Surjective (fun x : E => b + r • x) := by
    intro z
    refine ⟨r⁻¹ • (z - b), ?_⟩
    simp [smul_smul, hr.ne']
  have hball : Metric.ball a s ⊆ (fun x : E => b + r • x) ⁻¹' Ω ↔
      Metric.ball (b + r • a) (r * s) ⊆ Ω := by
    rw [← Metric.preimage_add_smul_ball b a hr s]
    exact hsurj.preimage_subset_preimage_iff
  simp only [IsQuantitativelySymmetric, weakSymmetryEnergy_compAddSmul hu _ b a hr s,
    hball, mul_pos_iff_of_pos_left hr]
end DeGiorgi

/-!
# Low-dimensional derivative symmetry from local Sobolev energy

In dimensions zero and one the energy normalization
vanishes at small scales. This does not need stationarity or a tangent pair.
This supplies the low-dimensional branch of the tangent-pair symmetry theorem.
-/
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Total source energy controls the actual derivative symmetry score on an
admissible ball, with its literal Euclidean volume. -/
theorem weakSymmetryEnergy_le_two_mul_total_energy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) (a : E) {r : ℝ}
    (hball : ball a r ⊆ Ω) :
    weakSymmetryEnergy hu L a r ≤
      (volume.real (ball a r))⁻¹ * (2 * r ^ 2 * ∫ y in Ω, weakEnergyDensity hu y) := by
  have he := (integrable_weakEnergyDensity hu).mono_set hball
  have ht := (integrable_weakTangentialEnergyDensity hu L).mono_set hball
  have hp := (memLp_weakDifferential_apply_linear_sub_on_ball
    hu a hball Lᗮ.starProjection).norm.integrable_sq
  have hi : weakSymmetryEnergy hu L a r ≤
      ⨍ y in ball a r, 2 * r ^ 2 * weakEnergyDensity hu y := by
    apply average_mono_ae ((ht.const_mul _).add hp) (he.const_mul _)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with y hy
    have hy : ‖y - a‖ ≤ r := (show ‖y - a‖ < r by
      simpa only [mem_ball, dist_eq_norm] using hy).le
    have hproj := Lᗮ.norm_starProjection_apply_le (y - a)
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (hproj.trans hy) 2
    have hrad := (norm_weakDifferential_apply_sq_le hu y (Lᗮ.starProjection (y - a))).trans
      (mul_le_mul_of_nonneg_left hnorm (weakEnergyDensity_nonneg hu y))
    have htan := mul_le_mul_of_nonneg_left
      (weakTangentialEnergyDensity_le_weakEnergyDensity hu L y) (sq_nonneg r)
    simp only [Pi.add_apply]
    nlinarith only [hrad, htan]
  have htotal := setIntegral_mono_set (integrable_weakEnergyDensity hu)
    (Eventually.of_forall (weakEnergyDensity_nonneg hu)) (Eventually.of_forall hball)
  apply hi.trans
  rw [setAverage_eq, smul_eq_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htotal (by positivity)) (by positivity)

/-- In source dimension at most one, every fixed plane's actual derivative
symmetry score tends to zero along positive radii shrinking to an interior point. -/
theorem tendsto_weakSymmetryEnergy_of_dimension_le_one
    (hd : d ≤ 1) (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (L : Submodule ℝ E) (a : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball a ρ ⊆ Ω) {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => weakSymmetryEnergy hu L a (r i)) atTop (𝓝 0) := by
  let V := volume.real (ball (0 : E) 1)
  let C := V⁻¹ * (2 * ∫ y in Ω, weakEnergyDensity hu y)
  have hsmall : ∀ᶠ i in atTop, r i ≤ ρ :=
    ((tendsto_order.mp hlim).2 ρ hρ).mono fun _ h => h.le
  have hbound : ∀ᶠ i in atTop, weakSymmetryEnergy hu L a (r i) ≤
      C * (r i) ^ (2 - d) := by
    filter_upwards [hsmall] with i hi
    have hh := weakSymmetryEnergy_le_two_mul_total_energy hu L a
      ((ball_subset_ball hi).trans hball)
    have hvol : volume.real (ball a (r i)) = (r i) ^ d * V := by
      simp only [V, measureReal_def, Measure.addHaar_ball_of_pos volume a (hr i),
        ENNReal.toReal_mul, finrank_euclideanSpace_fin,
        ENNReal.toReal_ofReal (pow_nonneg (hr i).le d)]
    rw [hvol] at hh
    convert hh using 1
    dsimp only [C]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hzero | hone
    · simp only [hzero, pow_zero, one_mul, Nat.sub_zero]
      ring
    · simp only [hone, pow_one, show 2 - 1 = (1 : ℕ) by omega, mul_inv_rev]
      field_simp [(hr i).ne']
  have hpow : 0 < 2 - d := by omega
  have hz : Tendsto (fun i => C * (r i) ^ (2 - d)) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hpow), mul_zero] using
      (hlim.pow (2 - d)).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun i => weakSymmetryEnergy_nonneg hu L a (r i))
    hbound hz

end DeGiorgi
end
