/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.FiniteMeasureApproximation

/-!
# Jones beta numbers and normalized second moments

`Measure.jonesBetaSq` is the squared `L²` Jones number, using open balls and
extended nonnegative integrals. Its competitors are nonempty finite-dimensional
affine planes, so the definition does not misuse `finrank` on infinite-dimensional
subspaces. The usual geometric meaning is for positive radii.

For locally finite mass in a ball, the spectral formula is proved after explicit
probability normalization; zero mass is handled separately. The unit-ball
probability corollaries give both the value and eigenplane attainment in
Chow--Jiang--Naber, `Chapter7.tex`, `p:beta_second_moment`, with the convention
from `Chapter2.tex`, `d:jones_beta`, snapshot `received-2026-10-23`.
-/

open ProbabilityTheory
open scoped ENNReal
namespace MeasureTheory
section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The squared `L²` Jones beta number. For `r > 0`, this is the infimum of
`r^(-k-2)` times squared distance integrated on the open ball, over genuine affine
`k`-planes. Extended values permit arbitrary measures without totalized real integrals. -/
noncomputable def Measure.jonesBetaSq (μ : Measure E) (k : ℕ) (x : E) (r : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
    ⨅ (s : AffineSubspace ℝ E) (_ : (s : Set E).Nonempty)
      (_ : FiniteDimensional ℝ s.direction) (_ : Module.finrank ℝ s.direction = k),
        ∫⁻ y in Metric.ball x r, ENNReal.ofReal (Metric.infDist y (s : Set E) ^ 2) ∂μ

/-- The Jones number depends only on the restriction of the measure to its ball. -/
theorem Measure.jonesBetaSq_restrict_ball [OpensMeasurableSpace E]
    (μ : Measure E) (k : ℕ) (x : E) (r : ℝ) :
    (μ.restrict (Metric.ball x r)).jonesBetaSq k x r = μ.jonesBetaSq k x r := by
  simp only [Measure.jonesBetaSq, Measure.restrict_restrict measurableSet_ball, Set.inter_self]

end Basic

section Finite
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E]

/-- Zero mass in the ball gives zero beta whenever an affine `k`-plane exists. -/
theorem Measure.jonesBetaSq_eq_zero_of_measure_ball_eq_zero (μ : Measure E)
    (k : ℕ) (x : E) (r : ℝ) (hk : k ≤ Module.finrank ℝ E)
    (hzero : μ (Metric.ball x r) = 0) : μ.jonesBetaSq k x r = 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hk
  let s := AffineSubspace.mk' (0 : E) (Submodule.span ℝ (Set.range w))
  have hne : (s : Set E).Nonempty := ⟨0, AffineSubspace.self_mem_mk' _ _⟩
  have hdim : Module.finrank ℝ s.direction = k := by
    dsimp only [s]
    rw [AffineSubspace.direction_mk']
    simpa only [Fintype.card_fin] using finrank_span_eq_card hw
  have hres : μ.restrict (Metric.ball x r) = 0 := Measure.restrict_eq_zero.mpr hzero
  have hmin : (⨅ (t : AffineSubspace ℝ E) (_ : (t : Set E).Nonempty)
      (_ : FiniteDimensional ℝ t.direction) (_ : Module.finrank ℝ t.direction = k),
        ∫⁻ y, ENNReal.ofReal (Metric.infDist y (t : Set E) ^ 2) ∂(0 : Measure E)) = 0 := by
    apply le_antisymm ?_ bot_le
    refine iInf_le_of_le s (iInf_le_of_le hne
      (iInf_le_of_le (inferInstance : FiniteDimensional ℝ s.direction)
        (iInf_le_of_le hdim ?_)))
    simp
  simp only [Measure.jonesBetaSq, hres, hmin, mul_zero]

/-- Full-dimensional affine approximation has zero error for every measure. -/
theorem Measure.jonesBetaSq_finrank (μ : Measure E) (x : E) (r : ℝ) :
    μ.jonesBetaSq (Module.finrank ℝ E) x r = 0 := by
  unfold Measure.jonesBetaSq
  have hz : (⨅ (s : AffineSubspace ℝ E) (_ : (s : Set E).Nonempty)
      (_ : FiniteDimensional ℝ s.direction) (_ : Module.finrank ℝ s.direction = Module.finrank ℝ E),
      ∫⁻ y in Metric.ball x r, ENNReal.ofReal (Metric.infDist y (s : Set E) ^ 2) ∂μ) = 0 := by
    have hdim : Module.finrank ℝ (⊤ : AffineSubspace ℝ E).direction = Module.finrank ℝ E := by
      rw [AffineSubspace.direction_top, finrank_top]
    apply le_antisymm _ bot_le
    refine iInf_le_of_le ⊤ (iInf_le_of_le (by simp) (iInf_le_of_le
      (inferInstance : FiniteDimensional ℝ (⊤ : AffineSubspace ℝ E).direction)
      (iInf_le_of_le hdim ?_)))
    simp [Metric.infDist_zero_of_mem]
  rw [hz, mul_zero]

end Finite

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The local Jones number is the radius factor times local mass times the
covariance spectral tail of the normalized restriction. Nonzero ball mass forces
its radius to be positive, so no separate radius hypothesis is needed here. -/
theorem Measure.jonesBetaSq_eq_mass_mul_sum_eigenvalues (μ : Measure E)
    (k : ℕ) (x : E) (r : ℝ) (hk : k ≤ Module.finrank ℝ E)
    (hfinite : μ (Metric.ball x r) ≠ ∞) (hzero : μ (Metric.ball x r) ≠ 0) :
    let ν := (μ (Metric.ball x r))⁻¹ • μ.restrict (Metric.ball x r)
    μ.jonesBetaSq k x r = (ENNReal.ofReal r)⁻¹ ^ (k + 2) * μ (Metric.ball x r) *
      ENNReal.ofReal
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
          (isPositive_centeredCovarianceOperator (μ := ν)).isSymmetric.eigenvalues rfl i) := by
  let : IsFiniteMeasure (μ.restrict (Metric.ball x r)) := isFiniteMeasure_restrict.mpr hfinite
  let : NeZero (μ.restrict (Metric.ball x r)) := ⟨by
    simpa only [ne_eq, Measure.restrict_eq_zero] using hzero⟩
  have hLp := memLp_id_restrict_of_isBounded (Metric.isBounded_ball (x := x) (r := r)) hfinite 2
  rw [Measure.jonesBetaSq, iInf_lintegral_infDist_sq_of_finite hLp k hk]
  simp only [Measure.restrict_apply_univ, mul_assoc]

/-- A finite-mass ball of positive radius has finite Jones beta. -/
theorem Measure.jonesBetaSq_ne_top (μ : Measure E) (k : ℕ) (x : E) (r : ℝ)
    (hk : k ≤ Module.finrank ℝ E) (hr : 0 < r)
    (hfinite : μ (Metric.ball x r) ≠ ∞) : μ.jonesBetaSq k x r ≠ ∞ := by
  by_cases hzero : μ (Metric.ball x r) = 0
  · rw [μ.jonesBetaSq_eq_zero_of_measure_ball_eq_zero k x r hk hzero]
    exact ENNReal.zero_ne_top
  rw [μ.jonesBetaSq_eq_mass_mul_sum_eigenvalues k x r hk hfinite hzero]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_ne_zero_iff.mpr hr))) hfinite) ENNReal.ofReal_ne_top

/-- The manuscript's unit-ball probability formula, with concentration expressed
almost everywhere so no boundary-mass convention is implicit. -/
theorem Measure.jonesBetaSq_unit_eq_sum_eigenvalues (μ : Measure E) [IsProbabilityMeasure μ]
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E)
    (hsupp : ∀ᵐ z ∂μ, z ∈ Metric.ball (0 : E) 1) :
    μ.jonesBetaSq k 0 1 = ENNReal.ofReal
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
        (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric.eigenvalues rfl i) := by
  have hres : μ.restrict (Metric.ball (0 : E) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem hsupp
  have hmass : μ (Metric.ball (0 : E) 1) = 1 := by
    rw [← Measure.restrict_apply_univ, hres, measure_univ]
  rw [μ.jonesBetaSq_eq_mass_mul_sum_eigenvalues k 0 1 hk
    (measure_ne_top _ _) (by rw [hmass]; exact one_ne_zero)]
  simp only [hmass, hres, ENNReal.ofReal_one, inv_one, one_pow, one_mul, one_smul]

/-- The real-valued form of the unit-ball second-moment formula. -/
theorem Measure.jonesBetaSq_unit_toReal_eq_sum_eigenvalues (μ : Measure E)
    [IsProbabilityMeasure μ] (k : ℕ) (hk : k ≤ Module.finrank ℝ E)
    (hsupp : ∀ᵐ z ∂μ, z ∈ Metric.ball (0 : E) 1) :
    (μ.jonesBetaSq k 0 1).toReal =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) ↦ k ≤ i.val),
        (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric.eigenvalues rfl i := by
  rw [μ.jonesBetaSq_unit_eq_sum_eigenvalues k hk hsupp, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ ↦
    (isPositive_centeredCovarianceOperator (μ := μ)).nonneg_eigenvalues rfl i

/-- The barycenter eigenplane attains the unit-ball Jones number. -/
theorem Measure.jonesBetaSq_unit_eq_lintegral_eigenplane (μ : Measure E)
    [IsProbabilityMeasure μ] (k : ℕ) (hk : k ≤ Module.finrank ℝ E)
    (hsupp : ∀ᵐ z ∂μ, z ∈ Metric.ball (0 : E) 1) :
    let hQ := (isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric
    let w : Fin k → E := hQ.eigenvectorBasis rfl ∘ Fin.castLE hk
    μ.jonesBetaSq k 0 1 =
      ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal
        (Metric.infDist z (AffineSubspace.mk' (∫ u, u ∂μ)
          (Submodule.span ℝ (Set.range w)) : Set E) ^ 2) ∂μ := by
  have hres : μ.restrict (Metric.ball (0 : E) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem hsupp
  have hμ : MemLp id 2 μ := by
    rw [← hres]
    exact memLp_id_restrict_of_isBounded Metric.isBounded_ball (measure_ne_top _ _) 2
  dsimp only
  rw [μ.jonesBetaSq_unit_eq_sum_eigenvalues k hk hsupp, hres]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · exact congrArg ENNReal.ofReal (integral_infDist_sq_eigenplane hμ k hk).symm
  · simpa only [id_eq] using hμ.integrable_sq_infDist
      (AffineSubspace.mk' (∫ u, u ∂μ) (Submodule.span ℝ (Set.range
        ((isPositive_centeredCovarianceOperator (μ := μ)).isSymmetric.eigenvectorBasis rfl ∘
          Fin.castLE hk))) : Set E)
  exact Filter.Eventually.of_forall fun z ↦ sq_nonneg _

end Inner
end MeasureTheory

/-! Finite local mass gives actual attainment, including beta zero. Source:
working2026-10-26-v77, Chapter6, `d:reifenberg:approximating_planes`. This
does not identify minimizing planes with a selected annular family. -/

open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The Jones infimum on a finite-mass ball is attained by an actual affine
plane. No strictly positive beta or nonzero ball mass is required. -/
theorem Measure.exists_affineSubspace_jonesBetaSq_eq
    (μ : Measure E) (k : ℕ) (x : E) (r : ℝ)
    (hk : k ≤ Module.finrank ℝ E) (hfinite : μ (Metric.ball x r) ≠ ∞) :
    ∃ P : AffineSubspace ℝ E, (P : Set E).Nonempty ∧
      Module.finrank ℝ P.direction = k ∧
      (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
        (∫⁻ y in Metric.ball x r,
          ENNReal.ofReal (Metric.infDist y (P : Set E) ^ 2) ∂μ) =
        μ.jonesBetaSq k x r := by
  classical
  by_cases hzero : μ (Metric.ball x r) = 0
  · obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hk
    let P := AffineSubspace.mk' (0 : E) (Submodule.span ℝ (Set.range w))
    have hne : (P : Set E).Nonempty := ⟨0, AffineSubspace.self_mem_mk' _ _⟩
    have hdim : Module.finrank ℝ P.direction = k := by
      dsimp only [P]
      rw [AffineSubspace.direction_mk']
      simpa only [Fintype.card_fin] using finrank_span_eq_card hw
    refine ⟨P, hne, hdim, ?_⟩
    have hres : μ.restrict (Metric.ball x r) = 0 := Measure.restrict_eq_zero.mpr hzero
    rw [μ.jonesBetaSq_eq_zero_of_measure_ball_eq_zero k x r hk hzero, hres]
    simp
  let : IsFiniteMeasure (μ.restrict (Metric.ball x r)) :=
    isFiniteMeasure_restrict.mpr hfinite
  let : NeZero (μ.restrict (Metric.ball x r)) := ⟨by
    simpa only [ne_eq, Measure.restrict_eq_zero] using hzero⟩
  have hLp := memLp_id_restrict_of_isBounded
    (Metric.isBounded_ball (x := x) (r := r)) hfinite 2
  have hleast := isLeast_integral_infDist_sq_of_finite hLp k hk
  obtain ⟨P, hne, hdim, hval⟩ := hleast.1
  have hbridge (Q : AffineSubspace ℝ E) :
      (∫⁻ y in Metric.ball x r,
        ENNReal.ofReal (Metric.infDist y (Q : Set E) ^ 2) ∂μ) =
      ENNReal.ofReal (∫ y in Metric.ball x r,
        Metric.infDist y (Q : Set E) ^ 2 ∂μ) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · simpa only [id_eq] using hLp.integrable_sq_infDist (Q : Set E)
    exact Filter.Eventually.of_forall fun y => sq_nonneg _
  have hmin :
      (⨅ (Q : AffineSubspace ℝ E) (_ : (Q : Set E).Nonempty)
        (_ : FiniteDimensional ℝ Q.direction) (_ : Module.finrank ℝ Q.direction = k),
          ∫⁻ y in Metric.ball x r,
            ENNReal.ofReal (Metric.infDist y (Q : Set E) ^ 2) ∂μ) =
      ∫⁻ y in Metric.ball x r,
        ENNReal.ofReal (Metric.infDist y (P : Set E) ^ 2) ∂μ := by
    apply le_antisymm
    · exact iInf_le_of_le P (iInf_le_of_le hne
        (iInf_le_of_le (inferInstance : FiniteDimensional ℝ P.direction)
          (iInf_le_of_le hdim le_rfl)))
    refine le_iInf fun Q => le_iInf fun hQne =>
      le_iInf fun _ => le_iInf fun hQdim => ?_
    rw [hbridge P, hbridge Q]
    apply ENNReal.ofReal_le_ofReal
    rw [hval]
    exact hleast.2 ⟨Q, hQne, hQdim, rfl⟩
  refine ⟨P, hne, hdim, ?_⟩
  rw [Measure.jonesBetaSq, hmin]

end MeasureTheory
