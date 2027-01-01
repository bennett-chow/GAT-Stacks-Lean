/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.MonotoneDecrements
import HarmonicMaps.QuantitativeStratification.EnergySymmetry
/-!
# Quantitative differentiation of weak domain-stationary maps

At each center only finitely many dyadic scales fail actual approximate radial
symmetry. The proof uses a finite telescoping energy budget, with no tangent-map
compactness. The initial scale is handled directly when its doubled ball is not
known to lie in the source domain.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:quantitative_differentiation` and
`c:finiteNONsymmetric`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Set Filter
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Only finitely many dyadic scales below an admissible radius fail approximate radial symmetry. -/
theorem IsDomainStationary.finite_bad_dyadic_scales
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hball : Metric.ball a R ⊆ Ω) :
    {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a (R * (1 / 2 : ℝ) ^ (j + 1))}.Finite ∧
      ({j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a
        (R * (1 / 2 : ℝ) ^ (j + 1))}.ncard : ℝ) ≤
        radialSymmetryConstant d * regularizedDirichletEnergy hu a R / ε := by
  let f : ℕ → ℝ := fun j => regularizedDirichletEnergy hu a (R * (1 / 2 : ℝ) ^ j)
  have hr (j : ℕ) : 0 < R * (1 / 2 : ℝ) ^ j := by positivity
  have hrR (j : ℕ) : R * (1 / 2 : ℝ) ^ j ≤ R := by
    exact mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hmono : Antitone f := by
    intro i j hij
    exact h.monotoneOn_regularizedDirichletEnergy hΩ hΩb a hball
      ⟨hr j, hrR j⟩ ⟨hr i, hrR i⟩
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) hR.le)
  have hnonneg (j : ℕ) : 0 ≤ f j := regularizedDirichletEnergy_nonneg hu a (hr j).le
  have hA := radialSymmetryConstant_pos hd
  obtain ⟨hfin, hcount⟩ := hmono.finite_large_decrements hnonneg (div_pos hε hA)
  have hsub : {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a
      (R * (1 / 2 : ℝ) ^ (j + 1))} ⊆
      {j | ε / radialSymmetryConstant d ≤ f j - f (j + 1)} := by
    intro j hj
    have he : 2 * (R * (1 / 2 : ℝ) ^ (j + 1)) = R * (1 / 2 : ℝ) ^ j := by
      rw [pow_succ]
      ring
    apply (div_le_iff₀ hA).mpr
    have hh : ε ≤ radialSymmetryConstant d * (f j - f (j + 1)) := by
      apply le_of_not_gt
      intro hlt
      apply hj
      apply h.isQuantitativelySymmetric_zero_of_energyDrop_lt hd hΩ hΩb a (hr (j + 1))
      · rw [he]
        exact (Metric.ball_subset_ball (hrR j)).trans hball
      · simpa only [he, f] using hlt
    simpa only [mul_comm] using hh
  refine ⟨hfin.subset hsub, ?_⟩
  calc
    _ ≤ ({j | ε / radialSymmetryConstant d ≤ f j - f (j + 1)}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)
    _ ≤ (f 0 - 0) / (ε / radialSymmetryConstant d) := hcount
    _ = _ := by simp only [f, pow_zero, mul_one, sub_zero]; field_simp

/-- A dimensional constant including the initial unit scale. -/
def quantitativeDifferentiationConstant (d : ℕ) : ℝ :=
  radialSymmetryConstant d +
    (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹

theorem quantitativeDifferentiationConstant_pos {d : ℕ} (hd : 0 < d) :
    0 < quantitativeDifferentiationConstant d :=
  add_pos_of_pos_of_nonneg (radialSymmetryConstant_pos hd) (by positivity)

/-- The full bad-scale bound, including radius one without requiring its doubled ball. -/
theorem IsDomainStationary.finite_bad_dyadic_scales_unit
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {ε Λ : ℝ} (hε : 0 < ε) (hball : Metric.ball a 1 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a ((1 / 2 : ℝ) ^ j)}.Finite ∧
      ({j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a ((1 / 2 : ℝ) ^ j)}.ncard : ℝ) ≤
        quantitativeDifferentiationConstant d * Λ / ε := by
  classical
  let B := {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a ((1 / 2 : ℝ) ^ j)}
  let T := {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a ((1 / 2 : ℝ) ^ (j + 1))}
  let I : Set ℕ := if 0 ∈ B then {0} else ∅
  have hΛ : 0 ≤ Λ := (integral_nonneg fun y => weakEnergyDensity_nonneg hu y).trans henergy
  have hV : 0 < volume.real (Metric.ball (0 : E) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hθ : regularizedDirichletEnergy hu a 1 ≤ Λ := by
    apply (le_abs_self _).trans
    apply (norm_regularizedDirichletEnergy_le hu a 1).trans
    simpa only [Real.one_rpow, norm_one, one_mul] using henergy
  obtain ⟨hTf, hTc⟩ := h.finite_bad_dyadic_scales hd hΩ hΩb a
    (by norm_num : (0 : ℝ) < 1) hε hball
  simp only [one_mul] at hTf hTc
  have hIf : I.Finite := by dsimp only [I]; split_ifs <;> simp
  have hcover : B ⊆ I ∪ Nat.succ '' T := by
    intro j hj
    cases j with
    | zero => exact Or.inl (by simp [I, hj])
    | succ j => exact Or.inr ⟨j, hj, rfl⟩
  have hBf : B.Finite := (hIf.union (hTf.image Nat.succ)).subset hcover
  have hIc : (I.ncard : ℝ) ≤ (volume.real (Metric.ball (0 : E) 1))⁻¹ * Λ / ε := by
    by_cases hzero : 0 ∈ B
    · have hbad : ¬ IsQuantitativelySymmetric hu 0 ε a 1 := by
        simpa [B] using hzero
      have hs : ε ≤ ⨍ y in Metric.ball a 1, ‖weakDifferential hu y (y - a)‖ ^ 2 := by
        apply le_of_not_gt
        intro hl
        exact hbad ((isQuantitativelySymmetric_zero_iff hu ε a 1).mpr
          ⟨by norm_num, hball, hl⟩)
      have hh := hs.trans ((radial_average_unit_le_total_energy hu a hball).trans
        (mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hV.le)))
      simp only [I, ite_eq_left hzero, Set.ncard_singleton, Nat.cast_one]
      exact (le_div_iff₀ hε).mpr (by simpa only [one_mul] using hh)
    · simp only [I, ite_eq_right hzero, Set.ncard_empty, Nat.cast_zero]
      positivity
  refine ⟨hBf, ?_⟩
  calc
    (B.ncard : ℝ) ≤ ((I ∪ Nat.succ '' T).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hcover (hIf.union (hTf.image Nat.succ)))
    _ ≤ (I.ncard : ℝ) + T.ncard := by
      exact_mod_cast (Set.ncard_union_le I (Nat.succ '' T)).trans_eq
        (congrArg (I.ncard + ·) (Set.ncard_image_of_injective T Nat.succ_injective))
    _ ≤ (volume.real (Metric.ball (0 : E) 1))⁻¹ * Λ / ε +
        radialSymmetryConstant d * regularizedDirichletEnergy hu a 1 / ε := add_le_add hIc hTc
    _ ≤ (volume.real (Metric.ball (0 : E) 1))⁻¹ * Λ / ε +
        radialSymmetryConstant d * Λ / ε := by
      apply add_le_add le_rfl
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hθ (radialSymmetryConstant_pos hd).le) hε.le
    _ = _ := by unfold quantitativeDifferentiationConstant; ring

/-- A good dyadic scale occurs by the integer part of the quantitative bad-scale bound. -/
theorem IsDomainStationary.exists_good_dyadic_scale
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : E) {ε Λ : ℝ} (hε : 0 < ε) (hball : Metric.ball a 1 ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    ∃ j ≤ ⌊quantitativeDifferentiationConstant d * Λ / ε⌋₊,
      IsQuantitativelySymmetric hu 0 ε a ((1 / 2 : ℝ) ^ j) := by
  obtain ⟨hf, hc⟩ := h.finite_bad_dyadic_scales_unit hd hΩ hΩb a hε hball henergy
  let K := quantitativeDifferentiationConstant d * Λ / ε
  by_contra! hn
  have hsub : (Finset.range (⌊K⌋₊ + 1) : Set ℕ) ⊆
      {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a ((1 / 2 : ℝ) ^ j)} := by
    intro j hj
    exact hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hh : ((⌊K⌋₊ + 1 : ℕ) : ℝ) ≤ K := by
    apply le_trans _ hc
    exact_mod_cast (show ⌊K⌋₊ + 1 ≤ _ from by
      simpa only [Set.ncard_coe_finset, Finset.card_range] using Set.ncard_le_ncard hsub hf)
  have hh' : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
  norm_num only [Nat.cast_add, Nat.cast_one] at hh
  exact (not_le_of_gt hh') hh

/-- A positive good-scale lower bound is uniform over all maps and admissible centers. -/
theorem exists_uniform_radial_symmetry_scale (d : ℕ) (hd : 0 < d)
    (Λ ε : ℝ) (hε : 0 < ε) :
    ∃ rε > (0 : ℝ), ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
      IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
      (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ →
      ∀ a, Metric.ball a 1 ⊆ Ω → ∃ r ∈ Icc rε 1,
        IsQuantitativelySymmetric hu 0 ε a r := by
  refine ⟨(1 / 2 : ℝ) ^ ⌊quantitativeDifferentiationConstant d * Λ / ε⌋₊, by positivity, ?_⟩
  intro n Ω u hu h hΩ hΩb henergy a hball
  obtain ⟨j, hj, hs⟩ := h.exists_good_dyadic_scale hd hΩ hΩb a hε hball henergy
  refine ⟨(1 / 2 : ℝ) ^ j, ⟨?_, ?_⟩, hs⟩
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  · exact pow_le_one₀ (by norm_num) (by norm_num)
end DeGiorgi
end

open MeasureTheory Set Filter

noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A good dyadic scale below an arbitrary positive starting radius, with an
explicit index bound from the actual total-energy budget. -/
theorem IsDomainStationary.exists_good_dyadic_scale_below
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (a : EuclideanSpace ℝ (Fin d)) {R ε Λ : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hball : Metric.ball a R ⊆ Ω)
    (henergy : (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ) :
    ∃ j ≤ ⌊radialSymmetryConstant d * (R ^ (2 - (d : ℝ)) * Λ) / ε⌋₊,
      IsQuantitativelySymmetric hu 0 ε a (R * (1 / 2 : ℝ) ^ (j + 1)) := by
  have hscale : 0 ≤ R ^ (2 - (d : ℝ)) := Real.rpow_nonneg hR.le _
  have hθ : regularizedDirichletEnergy hu a R ≤ R ^ (2 - (d : ℝ)) * Λ := by
    calc
      regularizedDirichletEnergy hu a R ≤ ‖regularizedDirichletEnergy hu a R‖ :=
        le_abs_self _
      _ ≤ ‖R ^ (2 - (d : ℝ))‖ * ∫ y in Ω, weakEnergyDensity hu y :=
        norm_regularizedDirichletEnergy_le hu a R
      _ = R ^ (2 - (d : ℝ)) * ∫ y in Ω, weakEnergyDensity hu y := by
        rw [Real.norm_of_nonneg hscale]
      _ ≤ R ^ (2 - (d : ℝ)) * Λ := mul_le_mul_of_nonneg_left henergy hscale
  obtain ⟨hf, hc⟩ := h.finite_bad_dyadic_scales hd hΩ hΩb a hR hε hball
  have hc' :
      ({j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a
        (R * (1 / 2 : ℝ) ^ (j + 1))}.ncard : ℝ) ≤
        radialSymmetryConstant d * (R ^ (2 - (d : ℝ)) * Λ) / ε :=
    hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hθ (radialSymmetryConstant_pos hd).le) hε.le)
  let K := radialSymmetryConstant d * (R ^ (2 - (d : ℝ)) * Λ) / ε
  by_contra! hn
  have hsub : (Finset.range (⌊K⌋₊ + 1) : Set ℕ) ⊆
      {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a
        (R * (1 / 2 : ℝ) ^ (j + 1))} := by
    intro j hj
    exact hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hcard : ⌊K⌋₊ + 1 ≤
      {j : ℕ | ¬ IsQuantitativelySymmetric hu 0 ε a
        (R * (1 / 2 : ℝ) ^ (j + 1))}.ncard := by
    simpa only [Set.ncard_coe_finset, Finset.card_range] using Set.ncard_le_ncard hsub hf
  have hh : ((⌊K⌋₊ + 1 : ℕ) : ℝ) ≤ K :=
    (Nat.cast_le.mpr hcard).trans hc'
  have hh' : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
  norm_num only [Nat.cast_add, Nat.cast_one] at hh
  exact (not_le_of_gt hh') hh

/-- The requested upper radius and energy budget determine a positive lower
scale before the source, target, map, and center. The chosen good scale retains
its doubled-ball source containment. -/
theorem exists_uniform_radial_symmetry_scale_below (d : ℕ) (hd : 0 < d)
    (Λ ε R : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    ∃ σ > (0 : ℝ), σ ≤ R / 2 ∧
      ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
        IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
        (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ →
        ∀ a, Metric.ball a R ⊆ Ω → ∃ s ∈ Icc σ R,
          Metric.ball a (2 * s) ⊆ Ω ∧ IsQuantitativelySymmetric hu 0 ε a s := by
  let K : ℕ := ⌊radialSymmetryConstant d * (R ^ (2 - (d : ℝ)) * Λ) / ε⌋₊
  have hhalf (j : ℕ) : R * (1 / 2 : ℝ) ^ (j + 1) ≤ R / 2 := by
    calc
      R * (1 / 2 : ℝ) ^ (j + 1) = (R / 2) * (1 / 2 : ℝ) ^ j := by
        rw [pow_succ]
        ring
      _ ≤ R / 2 := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨R * (1 / 2 : ℝ) ^ (K + 1), by positivity, hhalf K, ?_⟩
  intro n Ω u hu h hΩ hΩb henergy a hball
  obtain ⟨j, hj, hs⟩ :=
    h.exists_good_dyadic_scale_below hd hΩ hΩb a hR hε hball henergy
  have hjK : j ≤ K := hj
  refine ⟨R * (1 / 2 : ℝ) ^ (j + 1), ⟨?_, ?_⟩, ?_, hs⟩
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hjK 1)) hR.le
  · exact (hhalf j).trans (by linarith)
  · exact (Metric.ball_subset_ball (by linarith [hhalf j])).trans hball

end DeGiorgi
end
