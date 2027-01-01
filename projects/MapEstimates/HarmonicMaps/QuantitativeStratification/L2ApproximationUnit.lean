/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CovarianceEnergy
import HarmonicMaps.QuantitativeStratification.SymmetryScale
import HarmonicMaps.Geometry.JonesBetaScaling
/-!
# L² subspace approximation at unit scale

For a genuine weakly domain-stationary map, outer quantitative symmetry and inner
non-symmetry bound the Jones beta number by the regularized energy drop integrated
against the measure. The covariance eigenbasis connects analytic directional energy
to the geometric best-affine-plane theorem. The final result allows arbitrary
measures with finite mass in the unit ball, including zero local mass.

The constant is explicit and depends only on the source dimension and ε. The
corrected perpendicular/full radial comparison fixes δ ≤ ε/(8*5^d). No target
Euler--Lagrange equation or numerical total-energy bound is required.

Source: Chow--Jiang--Naber, `Chapter7.tex`, `t:L2_subspace` and its proof, snapshot
`received-2026-10-23`. This module proves the unit-scale version; arbitrary-scale
transport is a separate dependency, not an implicit `without loss of generality`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
private theorem spectral_tail_le_of_directional_bounds
    {d k : ℕ} (hk : k < d) (a e : Fin d → ℝ) (ha : Antitone a)
    (ha0 : ∀ i, 0 ≤ a i) (he0 : ∀ i, 0 ≤ e i) {K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hfront : K ≤ ∑ j : Fin (k + 1), e (Fin.castLE (Nat.succ_le_iff.mpr hk) j))
    (hdir : ∀ i, a i * e i ≤ B) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), a i) ≤ (d : ℝ) ^ 2 * B / K := by
  let hk1 := Nat.succ_le_iff.mpr hk
  let q : Fin d := ⟨k, hk⟩
  have hsum : a q * ∑ j : Fin (k + 1), e (Fin.castLE hk1 j) ≤ (k + 1 : ℕ) * B := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j : Fin (k + 1), a (Fin.castLE hk1 j) * e (Fin.castLE hk1 j) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (he0 _)
        apply ha
        exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp j.isLt)
      _ ≤ ∑ _j : Fin (k + 1), B := Finset.sum_le_sum fun j _ => hdir _
      _ = _ := by simp
  have hq : a q ≤ (d : ℝ) * B / K := by
    apply (le_div_iff₀ hK).mpr
    have hh := (mul_le_mul_of_nonneg_left hfront (ha0 q)).trans hsum
    have hkcast : ((k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hk1
    nlinarith only [hh, mul_le_mul_of_nonneg_right hkcast hB]
  calc
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), (d : ℝ) * B / K := by
      apply Finset.sum_le_sum
      intro i hi
      apply (ha ?_).trans hq
      exact Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hi).2
    _ ≤ ∑ _i : Fin d, (d : ℝ) * B / K := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      positivity
    _ = _ := by simp; ring

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- An explicit dimension/ε constant for the L² subspace-approximation bound. -/
def l2ApproximationConstant (d : ℕ) (ε : ℝ) : ℝ :=
  24 * (d : ℝ) ^ 2 * ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) /
    (ε * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))

/-- Unit-scale L² approximation for a probability measure concentrated in the unit ball. -/
theorem IsDomainStationary.jonesBetaSq_unit_le_of_symmetry
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ ε / (8 * (5 : ℝ) ^ d))
    (hsym : IsQuantitativelySymmetric hu k δ 0 10)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε 0 2)
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) 1) :
    (μ.jonesBetaSq k 0 1).toReal ≤ l2ApproximationConstant d ε *
      ∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ := by
  classical
  have hd : 0 < d := (Nat.zero_le k).trans_lt hk
  have hkdim : k < Module.finrank ℝ E := by simpa using hk
  let hp := isPositive_centeredCovarianceOperator (μ := μ)
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let eigen := hp.isSymmetric.eigenvalues rfl
  let energy : Fin (Module.finrank ℝ E) → ℝ := fun i => ∫ y in Metric.ball (0 : E) 2,
    ‖weakDifferential hu y (b i)‖ ^ 2
  let V : ℝ := volume.real (Metric.ball (0 : E) 2)
  let K : ℝ := ε * V / 24
  let C : ℝ := (d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let D : ℝ := ∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 2)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := 2)).ne
  have hK : 0 < K := div_pos (mul_pos hε hV) (by norm_num)
  have hball5 : Metric.ball (0 : E) 5 ⊆ Ω :=
    (Metric.ball_subset_ball (by norm_num : (5 : ℝ) ≤ 10)).trans hsym.2.1
  have hball2 : Metric.ball (0 : E) 2 ⊆ Ω :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5)).trans hball5
  have hD : 0 ≤ D := by
    apply integral_nonneg_of_ae
    filter_upwards [hμ] with x hx
    have hxn : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have h4 : Metric.ball x 4 ⊆ Ω := (Metric.ball_subset_ball'
      (show (4 : ℝ) + dist x 0 ≤ 5 by rw [dist_zero_right]; linarith)).trans hball5
    exact sub_nonneg.mpr (h.monotoneOn_regularizedDirichletEnergy hΩ hΩb x h4
      (by norm_num : (1 : ℝ) ∈ Ioc 0 4) (by norm_num : (4 : ℝ) ∈ Ioc 0 4) (by norm_num))
  have hC : 0 ≤ C := by
    apply div_nonneg (Nat.cast_nonneg d)
    apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num)
      (neg_nonpos.mpr (Nat.cast_nonneg d)))
  have hfront : K ≤ ∑ j : Fin (k + 1), energy (Fin.castLE (Nat.succ_le_iff.mpr hkdim) j) := by
    let w : Fin (k + 1) → E := b ∘ Fin.castLE (Nat.succ_le_iff.mpr hkdim)
    have hw : Orthonormal ℝ w := b.orthonormal.comp _ (Fin.castLE_injective _)
    let L := Submodule.span ℝ (Set.range w)
    have hL : Module.finrank ℝ L = k + 1 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hw.linearIndependent
    have hbw : Orthonormal ℝ (Module.Basis.span hw.linearIndependent) := by
      convert orthonormal_span hw using 1
      funext i
      exact Subtype.ext (Module.Basis.coe_span_apply hw.linearIndependent i)
    let ob := (Module.Basis.span hw.linearIndependent).toOrthonormalBasis hbw
    have hb (i : Fin (k + 1)) : (ob i : E) = w i := by
      simp only [ob, Module.Basis.coe_toOrthonormalBasis, Module.Basis.span_apply]
    have hδ' : 2 * ((10 : ℝ) / 2) ^ d * δ ≤ ε / 4 := by
      have hpos : (0 : ℝ) < 8 * 5 ^ d := by positivity
      have hh := (le_div_iff₀ hpos).mp hδ
      norm_num
      nlinarith only [hh]
    have hlower := tangential_energy_lower_bound_of_symmetry_on_larger_ball
      hsym hΩb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 10) hn hδ' L hL
    have heq : (∫ y in Metric.ball (0 : E) 2, weakTangentialEnergyDensity hu L y) =
        ∑ j : Fin (k + 1), energy (Fin.castLE (Nat.succ_le_iff.mpr hkdim) j) := by
      simp_rw [weakTangentialEnergyDensity_eq_sum hu L ob, hb]
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact ((memLp_weakDifferential_apply hu (w i)).mono_measure
          (Measure.restrict_mono hball2 le_rfl)).norm.integrable_sq
    rw [setAverage_eq] at hlower
    change ε / 6 ≤ 2 ^ 2 * (V⁻¹ * _) at hlower
    have hh := mul_le_mul_of_nonneg_right hlower hV.le
    have hcancel : (2 ^ 2 * (V⁻¹ *
        (∫ y in Metric.ball (0 : E) 2, weakTangentialEnergyDensity hu L y))) * V =
        4 * ∫ y in Metric.ball (0 : E) 2, weakTangentialEnergyDensity hu L y := by
      field_simp
      ring
    rw [hcancel, heq] at hh
    dsimp only [K]
    nlinarith only [hh]
  have hdir (i : Fin (Module.finrank ℝ E)) : eigen i * energy i ≤ C * D := by
    exact h.covariance_eigenvalue_mul_integral_le_energyDrop hd hΩ hΩb hball5 hμ
      (b.orthonormal.norm_eq_one i) (hp.isSymmetric.apply_eigenvectorBasis _ i)
  have htail := spectral_tail_le_of_directional_bounds hkdim eigen energy
    (hp.isSymmetric.eigenvalues_antitone _) (hp.nonneg_eigenvalues _)
    (fun i => integral_nonneg fun y => sq_nonneg _) hK (mul_nonneg hC hD) hfront hdir
  calc
    (μ.jonesBetaSq k 0 1).toReal =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ E) => k ≤ i.val), eigen i :=
      μ.jonesBetaSq_unit_toReal_eq_sum_eigenvalues k (by simpa using hk.le) hμ
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (C * D) / K := htail
    _ = _ := by
      rw [finrank_euclideanSpace_fin]
      dsimp only [l2ApproximationConstant, K, C, D, V]
      field_simp

/-- The approximation constant is positive in positive dimension for ε > 0. -/
theorem l2ApproximationConstant_pos {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    0 < l2ApproximationConstant d ε := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (4 : ℝ) ^ (-(d : ℝ)) < (3 : ℝ) ^ (-(d : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_neg_of_pos hdpos)
  have hV : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 2)).ne'
      (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  unfold l2ApproximationConstant
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hdpos))
    (div_pos hdpos (mul_pos (by norm_num) (sub_pos.mpr hpow)))) (mul_pos hε hV)

/-- Unit-scale L² approximation for finite measures concentrated in the unit ball. -/
theorem IsDomainStationary.jonesBetaSq_unit_le_of_symmetry_of_finite
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ ε / (8 * (5 : ℝ) ^ d))
    (hsym : IsQuantitativelySymmetric hu k δ 0 10)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε 0 2)
    {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) 1) :
    μ.jonesBetaSq k 0 1 ≤ ENNReal.ofReal (l2ApproximationConstant d ε *
      ∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ) := by
  by_cases hzero : μ = 0
  · rw [μ.jonesBetaSq_eq_zero_of_measure_ball_eq_zero k 0 1 (by simpa using hk.le)
      (by simp [hzero])]
    exact bot_le
  let : NeZero μ := ⟨hzero⟩
  let ν := (μ Set.univ)⁻¹ • μ
  have hν : ∀ᵐ x ∂ν, x ∈ Metric.ball (0 : E) 1 :=
    hμ.filter_mono (Measure.ae_smul_measure_le _)
  have hb := h.jonesBetaSq_unit_le_of_symmetry hΩ hΩb hk hε hδ hsym hn hν
  have hβ : (ν.jonesBetaSq k 0 1).toReal =
      (μ.real Set.univ)⁻¹ * (μ.jonesBetaSq k 0 1).toReal := by
    rw [μ.jonesBetaSq_smul (μ Set.univ)⁻¹ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (NeZero.ne _)), ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [hβ] at hb
  change _ ≤ l2ApproximationConstant d ε *
    (∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1)
      ∂(μ Set.univ)⁻¹ • μ) at hb
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hb
  have hmass : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hineq : (μ.jonesBetaSq k 0 1).toReal ≤ l2ApproximationConstant d ε *
      ∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ := by
    apply (mul_le_mul_iff_right₀ (inv_pos.mpr hmass)).mp
    calc
      _ ≤ l2ApproximationConstant d ε * ((μ.real Set.univ)⁻¹ *
          ∫ x, (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ) := hb
      _ = _ := by ring
  calc
    μ.jonesBetaSq k 0 1 = ENNReal.ofReal (μ.jonesBetaSq k 0 1).toReal :=
      (ENNReal.ofReal_toReal (μ.jonesBetaSq_ne_top k 0 1 (by simpa using hk.le)
        (by norm_num) (measure_ne_top _ _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hineq
/-- Unit-scale local L² approximation for every measure with finite local mass. -/
theorem IsDomainStationary.jonesBetaSq_unit_le_of_local_symmetry
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ ε / (8 * (5 : ℝ) ^ d))
    (hsym : IsQuantitativelySymmetric hu k δ 0 10)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε 0 2)
    (μ : Measure E) (hfinite : μ (Metric.ball (0 : E) 1) ≠ ∞) :
    μ.jonesBetaSq k 0 1 ≤ ENNReal.ofReal (l2ApproximationConstant d ε *
      ∫ x in Metric.ball (0 : E) 1,
        (regularizedDirichletEnergy hu x 4 - regularizedDirichletEnergy hu x 1) ∂μ) := by
  let ν := μ.restrict (Metric.ball (0 : E) 1)
  let : IsFiniteMeasure ν := ⟨by simpa only [ν, Measure.restrict_apply_univ] using hfinite.lt_top⟩
  have hh := h.jonesBetaSq_unit_le_of_symmetry_of_finite hΩ hΩb hk hε hδ hsym hn
    (ae_restrict_mem (μ := μ) measurableSet_ball)
  simpa only [Measure.jonesBetaSq_restrict_ball] using hh
end DeGiorgi
