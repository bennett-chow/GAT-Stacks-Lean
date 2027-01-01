/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.BestAffineApproximation
import Mathlib.MeasureTheory.Integral.Average
import HarmonicMaps.MeasureTheory.Distance

/-!
# Best affine approximation for finite measures

A nonzero finite measure is first normalized by its total mass. The minimum
squared-distance error is the mass times the normalized covariance spectral tail.
Integrability of distance is derived from the second moment, allowing the same
minimum to be expressed using extended nonnegative integrals.

This supplies the mass-normalization step for Chow--Jiang--Naber,
`Chapter7.tex`, `p:beta_second_moment`, snapshot `received-2026-10-23`, and
its later applications to arbitrary finite measures. Zero local mass is handled
separately by the Jones-beta consumer.
-/

open ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E}

/-- For a nonzero finite measure, the best squared-distance error is its mass
 times the covariance spectral tail of its probability normalization. -/
theorem isLeast_integral_infDist_sq_of_finite [IsFiniteMeasure μ] [NeZero μ]
    (hμ : MemLp id 2 μ) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    IsLeast {r : ℝ | ∃ s : AffineSubspace ℝ E, (s : Set E).Nonempty ∧
      Module.finrank ℝ s.direction = k ∧ (∫ z, Metric.infDist z (s : Set E) ^ 2 ∂μ) = r}
      ((μ Set.univ).toReal *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
          (isPositive_centeredCovarianceOperator
            (μ := (μ Set.univ)⁻¹ • μ)).isSymmetric.eigenvalues rfl i) := by
  have hnorm : MemLp id 2 ((μ Set.univ)⁻¹ • μ) :=
    hμ.smul_measure (ENNReal.inv_ne_top.mpr (NeZero.ne _))
  have hleast := isLeast_integral_infDist_sq hnorm k hk
  have hcost (f : E → ℝ) : (∫ z, f z ∂μ) =
      (μ Set.univ).toReal * ∫ z, f z ∂((μ Set.univ)⁻¹ • μ) := by
    simpa only [Measure.real, average, smul_eq_mul] using
      (measure_smul_average (μ := μ) (f := f)).symm
  constructor
  · rcases hleast.1 with ⟨s, hne, hdim, hval⟩
    refine ⟨s, hne, hdim, ?_⟩
    rw [hcost, hval]
  rintro r ⟨s, hne, hdim, rfl⟩
  rw [hcost]
  exact mul_le_mul_of_nonneg_left (hleast.2 ⟨s, hne, hdim, rfl⟩) ENNReal.toReal_nonneg

/-- Extended nonnegative integral form of finite-measure best affine
approximation, with genuine finite-dimensional affine planes as competitors. -/
theorem iInf_lintegral_infDist_sq_of_finite [IsFiniteMeasure μ] [NeZero μ]
    (hμ : MemLp id 2 μ) (k : ℕ) (hk : k ≤ Module.finrank ℝ E) :
    (⨅ (s : AffineSubspace ℝ E) (_ : (s : Set E).Nonempty)
      (_ : FiniteDimensional ℝ s.direction) (_ : Module.finrank ℝ s.direction = k),
        ∫⁻ z, ENNReal.ofReal (Metric.infDist z (s : Set E) ^ 2) ∂μ) =
      μ Set.univ * ENNReal.ofReal
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
          (isPositive_centeredCovarianceOperator
            (μ := (μ Set.univ)⁻¹ • μ)).isSymmetric.eigenvalues rfl i) := by
  have hleast := isLeast_integral_infDist_sq_of_finite hμ k hk
  have hbridge (s : AffineSubspace ℝ E) :
      (∫⁻ z, ENNReal.ofReal (Metric.infDist z (s : Set E) ^ 2) ∂μ) =
        ENNReal.ofReal (∫ z, Metric.infDist z (s : Set E) ^ 2 ∂μ) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · simpa only [id_eq] using hμ.integrable_sq_infDist (s : Set E)
    exact Filter.Eventually.of_forall fun z ↦ sq_nonneg _
  conv_rhs =>
    lhs
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply le_antisymm
  · rcases hleast.1 with ⟨s, hne, hdim, hval⟩
    refine iInf_le_of_le s (iInf_le_of_le hne
      (iInf_le_of_le (inferInstance : FiniteDimensional ℝ s.direction)
        (iInf_le_of_le hdim ?_)))
    rw [hbridge, hval]
  refine le_iInf fun s ↦ le_iInf fun hne ↦ le_iInf fun _ ↦ le_iInf fun hdim ↦ ?_
  rw [hbridge]
  exact ENNReal.ofReal_le_ofReal (hleast.2 ⟨s, hne, hdim, rfl⟩)

end MeasureTheory
