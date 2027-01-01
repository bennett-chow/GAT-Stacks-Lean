/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.L2ApproximationUnit
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.Analysis.Sobolev.EnergyScaling
/-!
# The Euclidean weak-map L² subspace-approximation theorem

Outer quantitative symmetry and inner non-symmetry control the squared Jones
beta number by the local regularized energy drop. Constants depend only on the
source dimension and ε, uniformly in the map, target dimension, measure, center,
and positive radius. Zero mass and the endpoints k=0 and k=d are included.

The proof uses the checked unit-scale theorem and exact affine transport of weak
stationarity, quantitative symmetry, regularized energy, and Jones beta numbers.
The measure need only have finite mass in the relevant open ball.

Source: Chow--Jiang--Naber, `Chapter7.tex`, `t:L2_subspace`,
`e:best_approx:L2_estimate`, snapshot `received-2026-10-23`. The theorem uses the
book's fixed Euclidean ambient realization of the target and the distributional
domain-stationary equation. Intrinsic/curved-source adapters and equivalence with
variational criticality are not asserted by this theorem.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem bounded_preimage_add_smul (hΩb : Bornology.IsBounded Ω)
    (b : E) {r : ℝ} (hr : r ≠ 0) :
    Bornology.IsBounded ((fun y => b + r • y) ⁻¹' Ω) := by
  obtain ⟨M, hM⟩ := hΩb.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨‖r⁻¹‖ * (M + ‖b‖), fun x hx => ?_⟩
  calc
    ‖x‖ = ‖r⁻¹ • (b + r • x - b)‖ := by simp [smul_smul, hr]
    _ = ‖r⁻¹‖ * ‖b + r • x - b‖ := norm_smul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hM _ hx) le_rfl)) (norm_nonneg _)

private theorem IsDomainStationary.jonesBetaSq_le_of_symmetry_of_lt
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ ε / (8 * (5 : ℝ) ^ d))
    {a : E} {r : ℝ} (hr : 0 < r)
    (hsym : IsQuantitativelySymmetric hu k δ a (10 * r))
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε a (2 * r))
    (μ : Measure E) (hfinite : μ (Metric.ball a r) ≠ ∞) :
    μ.jonesBetaSq k a r ≤ ENNReal.ofReal (l2ApproximationConstant d ε * r⁻¹ ^ k *
      ∫ x in Metric.ball a r,
        (regularizedDirichletEnergy hu x (4 * r) - regularizedDirichletEnergy hu x r) ∂μ) := by
  let hu' := fun j => (hu j).compAddSmul a hr.ne'
  let T : E → E := fun x => r⁻¹ • (x - a)
  let c := (ENNReal.ofReal r)⁻¹ ^ k
  let ν := c • μ.map T
  have hT : Measurable T := by fun_prop
  have hball : T ⁻¹' Metric.ball (0 : E) 1 = Metric.ball a r := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, T, dist_eq_norm, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [← div_eq_inv_mul, div_lt_iff₀ hr, one_mul]
  have hcfinite : c ≠ ∞ := ENNReal.pow_ne_top
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hr))
  have hνfinite : ν (Metric.ball (0 : E) 1) ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hT measurableSet_ball, hball]
    exact ENNReal.mul_ne_top hcfinite hfinite
  have hsym' : IsQuantitativelySymmetric hu' k δ 0 10 := by
    apply (isQuantitativelySymmetric_compAddSmul_iff hu k δ a 0 hr 10).mpr
    simpa only [smul_zero, add_zero, mul_comm r] using hsym
  have hn' : ¬ IsQuantitativelySymmetric hu' (k + 1) ε 0 2 := by
    intro hs
    apply hn
    simpa only [smul_zero, add_zero, mul_comm r] using
      (isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε a 0 hr 2).mp hs
  have hh := (h.compAddSmul a hr.ne').jonesBetaSq_unit_le_of_local_symmetry
    (hΩ.preimage (by fun_prop)) (bounded_preimage_add_smul hΩb a hr.ne')
    hk hε hδ hsym' hn' ν hνfinite
  have hdrop (x : E) : regularizedDirichletEnergy hu' (T x) 4 -
      regularizedDirichletEnergy hu' (T x) 1 =
      regularizedDirichletEnergy hu x (4 * r) - regularizedDirichletEnergy hu x r := by
    rw [regularizedDirichletEnergy_compAddSmul hu a (T x) hr (by norm_num : (0 : ℝ) < 4),
      regularizedDirichletEnergy_compAddSmul hu a (T x) hr (by norm_num : (0 : ℝ) < 1)]
    simp only [T, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel, mul_one,
      mul_comm r 4]
  have hint : (∫ x in Metric.ball (0 : E) 1,
      (regularizedDirichletEnergy hu' x 4 - regularizedDirichletEnergy hu' x 1) ∂ν) =
      r⁻¹ ^ k * ∫ x in Metric.ball a r,
        (regularizedDirichletEnergy hu x (4 * r) - regularizedDirichletEnergy hu x r) ∂μ := by
    rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      setIntegral_map measurableSet_ball]
    · rw [hball]
      simp only [c, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
      congr 1
      exact integral_congr_ae (Eventually.of_forall hdrop)
    · exact ((continuous_regularizedDirichletEnergy_center hu' 4).sub
        (continuous_regularizedDirichletEnergy_center hu' 1)).aestronglyMeasurable
    · exact hT.aemeasurable
  change (c • μ.map T).jonesBetaSq k 0 1 ≤ _ at hh
  rw [μ.jonesBetaSq_rescale k a r hr, hint, ← mul_assoc] at hh
  exact hh
/-- The local L² subspace-approximation estimate with an explicit uniform constant. -/
theorem IsDomainStationary.jonesBetaSq_le_of_symmetry
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k ≤ d) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ ε / (8 * (5 : ℝ) ^ d))
    {a : E} {r : ℝ} (hr : 0 < r)
    (hsym : IsQuantitativelySymmetric hu k δ a (10 * r))
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε a (2 * r))
    (μ : Measure E) (hfinite : μ (Metric.ball a r) ≠ ∞) :
    μ.jonesBetaSq k a r ≤ ENNReal.ofReal (l2ApproximationConstant d ε * r⁻¹ ^ k *
      ∫ x in Metric.ball a r,
        (regularizedDirichletEnergy hu x (4 * r) - regularizedDirichletEnergy hu x r) ∂μ) := by
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact h.jonesBetaSq_le_of_symmetry_of_lt hΩ hΩb hlt hε hδ hr hsym hn μ hfinite
  · subst k
    have hz : μ.jonesBetaSq d a r = 0 := by
      simpa only [finrank_euclideanSpace_fin] using μ.jonesBetaSq_finrank a r
    rw [hz]
    exact bot_le

/-- The L² subspace-approximation theorem with constants chosen before every map and measure. -/
theorem exists_l2_subspace_approximation_constants (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
      IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
      ∀ {k : ℕ}, k ≤ d → ∀ {δ : ℝ}, δ ≤ δ₀ →
      ∀ {a : EuclideanSpace ℝ (Fin d)} {r : ℝ}, 0 < r →
      IsQuantitativelySymmetric hu k δ a (10 * r) →
      ¬ IsQuantitativelySymmetric hu (k + 1) ε a (2 * r) →
      ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), μ (Metric.ball a r) ≠ ∞ →
      μ.jonesBetaSq k a r ≤ ENNReal.ofReal (C * r⁻¹ ^ k *
        ∫ x in Metric.ball a r,
          (regularizedDirichletEnergy hu x (4 * r) - regularizedDirichletEnergy hu x r) ∂μ) := by
  refine ⟨ε / (8 * (5 : ℝ) ^ d), by positivity,
    l2ApproximationConstant d ε, l2ApproximationConstant_pos hd hε, ?_⟩
  intro n Ω u hu h hΩ hΩb k hk δ hδ a r hr hsym hn μ hfinite
  exact h.jonesBetaSq_le_of_symmetry hΩ hΩb hk hε hδ hr hsym hn μ hfinite
end DeGiorgi
