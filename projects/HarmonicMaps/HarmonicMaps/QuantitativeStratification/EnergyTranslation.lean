/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SpatialEnergyCenter
import HarmonicMaps.QuantitativeStratification.Symmetry

/-!
# Almost translational invariance of the energy measure

Small tangential energy controls energy tests translated along the plane.
The admissible radius and support window are explicit.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `c:spatial_weighted_estimate`,
snapshot `received-2026-10-23`.
-/
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Spatial comparison along a plane is controlled by its total tangential energy. -/
theorem IsDomainStationary.norm_spatialWeightedDirichletEnergy_sub_le_tangential
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) {M : ℝ}
    (hM : ∀ᵐ y ∂volume, ‖gradient φ y‖ ≤ M) (L : Submodule ℝ E) (a b : E)
    (hab : b - a ∈ L) {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    ‖spatialWeightedDirichletEnergy hu φ b r - spatialWeightedDirichletEnergy hu φ a r‖ ≤
      2 * M / r * Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y) *
        Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakTangentialEnergyDensity hu L y) *
          ‖b - a‖ := by
  obtain ⟨y, hy⟩ := hM.exists
  have hM0 : 0 ≤ M := (norm_nonneg (gradient φ y)).trans hy
  have hJ : (∫ y in Ω, ‖weakDifferential hu y (b - a)‖ ^ 2) ≤
      (∫ y in Ω, weakTangentialEnergyDensity hu L y) * ‖b - a‖ ^ 2 := by
    rw [← integral_mul_const]
    exact integral_mono_ae (memLp_weakDifferential_apply hu (b - a)).norm.integrable_sq
      ((integrable_weakTangentialEnergyDensity hu L).mul_const _)
      (Eventually.of_forall fun y =>
        norm_weakDifferential_apply_sq_le_tangentialEnergyDensity hu L y hab)
  have hT : 0 ≤ r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakTangentialEnergyDensity hu L y :=
    mul_nonneg (Real.rpow_nonneg hr.le _)
      (integral_nonneg (weakTangentialEnergyDensity_nonneg hu L))
  have hs : Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω,
      ‖weakDifferential hu y (b - a)‖ ^ 2) ≤
      Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakTangentialEnergyDensity hu L y) *
        ‖b - a‖ := by
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hJ (Real.rpow_nonneg hr.le _))).trans_eq
    rw [← mul_assoc, Real.sqrt_mul hT, Real.sqrt_sq (norm_nonneg _)]
  apply (h.norm_spatialWeightedDirichletEnergy_sub_le
    hΩ hΩb hφ hφc hφs hM a b hr hballs).trans
  calc
    _ ≤ 2 * M / r * Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y) *
        (Real.sqrt (r ^ (2 - (d : ℝ)) * ∫ y in Ω, weakTangentialEnergyDensity hu L y) *
          ‖b - a‖) := by gcongr
    _ = _ := by ring

/-- At each admissible radius, a single positive tangential-energy tolerance controls all
translations along any plane, uniformly over maps and test profiles. The energy budget
and smallness assumption use the manuscript's averages on B₂. -/
theorem exists_translation_energy_measure_comparison_tolerance (d : ℕ) (Λ : ℝ)
    {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {n : ℕ} {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (Metric.ball 0 2)),
      IsDomainStationary hu →
      (⨍ y in Metric.ball 0 2, weakEnergyDensity hu y) ≤ Λ →
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      (⨍ y in Metric.ball 0 2, weakTangentialEnergyDensity hu L y) ≤ δ →
      ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ≥0}, LipschitzWith C φ →
      HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 1 →
      ∀ {M : ℝ}, (∀ᵐ y ∂volume, ‖gradient φ y‖ ≤ M) →
      ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → b - a ∈ L →
      ‖spatialWeightedDirichletEnergy hu φ b r -
          spatialWeightedDirichletEnergy hu φ a r‖ ≤ ε * M := by
  let V : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 2)).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  let p : ℝ := r ^ (2 - (d : ℝ))
  have hp : 0 ≤ p := Real.rpow_nonneg hr.le _
  let A : ℝ := 4 / r * Real.sqrt (p * (V * Λ)) * Real.sqrt (p * V)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let δ : ℝ := (ε / (A + 1)) ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro n u hu h hΛ L hsmall φ C hφ hφc hφs M hM a b ha hb hab
  obtain ⟨y, hy⟩ := hM.exists
  have hM0 : 0 ≤ M := (norm_nonneg (gradient φ y)).trans hy
  have he : (∫ y in Metric.ball 0 2, weakEnergyDensity hu y) ≤ V * Λ := by
    rw [setAverage_eq, smul_eq_mul] at hΛ
    exact (inv_mul_le_iff₀ hV).mp hΛ
  have ht : (∫ y in Metric.ball 0 2, weakTangentialEnergyDensity hu L y) ≤ V * δ := by
    rw [setAverage_eq, smul_eq_mul] at hsmall
    exact (inv_mul_le_iff₀ hV).mp hsmall
  have hs : Real.sqrt (p * ∫ y in Metric.ball 0 2, weakTangentialEnergyDensity hu L y) ≤
      Real.sqrt (p * V) * (ε / (A + 1)) := by
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hp)).trans_eq
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hp hV.le)]
    exact congrArg (Real.sqrt (p * V) * ·) (Real.sqrt_sq (by positivity))
  have heS : Real.sqrt (p * ∫ y in Metric.ball 0 2, weakEnergyDensity hu y) ≤
      Real.sqrt (p * (V * Λ)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hp)
  have hnorm : ‖b - a‖ ≤ 2 := (norm_sub_le b a).trans (by linarith)
  have hballs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Metric.ball (a + t • (b - a)) r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    have haz : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    have hbz : b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb
    have hz := (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).add_smul_sub_mem
      haz hbz ht
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith
  have hh := h.norm_spatialWeightedDirichletEnergy_sub_le_tangential
    Metric.isOpen_ball Metric.isBounded_ball hφ hφc hφs hM L a b hab hr hballs
  apply hh.trans
  change 2 * M / r * Real.sqrt (p * ∫ y in Metric.ball 0 2, weakEnergyDensity hu y) *
    Real.sqrt (p * ∫ y in Metric.ball 0 2, weakTangentialEnergyDensity hu L y) * ‖b - a‖ ≤ _
  calc
    _ ≤ 2 * M / r * Real.sqrt (p * (V * Λ)) *
        (Real.sqrt (p * V) * (ε / (A + 1))) * 2 := by gcongr
    _ = M * (A * (ε / (A + 1))) := by dsimp only [A]; ring
    _ ≤ M * ε := by
      apply mul_le_mul_of_nonneg_left _ hM0
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < A + 1)).mpr
      nlinarith
    _ = ε * M := mul_comm _ _

end DeGiorgi
