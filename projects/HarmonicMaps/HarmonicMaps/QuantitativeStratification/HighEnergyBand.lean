/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.EnergySymmetry
import HarmonicMaps.Analysis.Sobolev.MovingSpatialEnergy

/-!
# Radial control on a fixed high-energy band

The dyadic radial estimate, anchor radial moment and moving
center comparison are existing public engines. A separate energy band can be
chosen after the actual family's good-radius tolerance is fixed. All choices
here precede the map and construction. No new Good predicate or limit image is
introduced, and no covering of the complementary low-energy tube is asserted.

Source: Chow--Jiang--Naber, Chapter9, working v65,
`l:annular_decomp:high_energy_band`. The full terminal refinement is separate.
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- An actual upper energy and a smaller-radius lower energy control the radial
average on the intervening ball. This is a thin monotonicity consequence of the
canonical dyadic estimate, with its exact dimensional constant. -/
theorem IsDomainStationary.radial_average_le_of_regularized_energy_band
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (x : EuclideanSpace ℝ (Fin d)) {c R M e b : ℝ}
    (hc : 0 < c) (hcR : c ≤ R) (hball : ball x (2 * R) ⊆ Ω)
    (hupper : regularizedDirichletEnergy hu x (2 * R) ≤ M + e)
    (hband : M - b ≤ regularizedDirichletEnergy hu x c) :
    (⨍ y in ball x R, ‖weakDifferential hu y (y - x)‖ ^ 2) ≤
      radialSymmetryConstant d * (e + b) := by
  have hR : 0 < R := hc.trans_le hcR
  have hR2 : R ≤ 2 * R := by linarith only [hR]
  have hmono := h.monotoneOn_regularizedDirichletEnergy hΩ hΩb x hball
    ⟨hc, hcR.trans hR2⟩ ⟨hR, hR2⟩ hcR
  have hdrop : regularizedDirichletEnergy hu x (2 * R) -
      regularizedDirichletEnergy hu x R ≤ e + b := by
    linarith only [hupper, hband, hmono]
  exact (h.radial_average_le_energyDrop hd hΩ hΩb x hR hball).trans
    (mul_le_mul_of_nonneg_left hdrop (radialSymmetryConstant_pos hd).le)

private theorem exists_high_band_center_budget (d : ℕ) {Λ J e : ℝ}
    (hΛ : 0 ≤ Λ) (hJ : 0 < J) (he : 0 < e) :
    ∃ t κ : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < κ ∧
      2 * (12 : ℝ) ^ (1 - (d : ℝ)) * Λ * t * (5 / 2) +
        4 * (12 : ℝ) ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
          Real.sqrt Λ * Real.sqrt (J * κ) ≤ e := by
  let Q : ℝ := (12 : ℝ) ^ (1 - (d : ℝ))
  have hQ : 0 < Q := Real.rpow_pos_of_pos (by norm_num) _
  let A : ℝ := 2 * Q * Λ * (5 / 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let t := min (1 : ℝ) (e / (4 * (A + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos he (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hAt : A * t ≤ e / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (A + 1))).mp
      (min_le_right (1 : ℝ) (e / (4 * (A + 1))))
    change t * (4 * (A + 1)) ≤ e at hh
    nlinarith only [hh, ht.le]
  let C : ℝ := 4 * Q * t ^ (-(d : ℝ)) * Real.sqrt Λ * Real.sqrt J
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let b := e / (4 * (C + 1))
  have hb : 0 < b := div_pos he (by positivity)
  have hbeq : b * (4 * (C + 1)) = e := by
    dsimp only [b]
    exact div_mul_cancel₀ _ (by positivity)
  have hCb : C * b ≤ e / 4 := by nlinarith only [hbeq, hb.le]
  refine ⟨t, b ^ 2, ht, ht1, sq_pos_of_pos hb, ?_⟩
  have hsqrt : Real.sqrt (J * b ^ 2) = Real.sqrt J * b := by
    rw [Real.sqrt_mul hJ.le, Real.sqrt_sq hb.le]
  rw [hsqrt]
  change 2 * Q * Λ * t * (5 / 2) +
    4 * Q * t ^ (-(d : ℝ)) * Real.sqrt Λ * (Real.sqrt J * b) ≤ e
  have hid : 2 * Q * Λ * t * (5 / 2) +
      4 * Q * t ^ (-(d : ℝ)) * Real.sqrt Λ * (Real.sqrt J * b) = A * t + C * b := by
    dsimp only [A, C]
    ring
  rw [hid]
  linarith only [hAt, hCb, he]

/-- Original-source application mechanics. The baseline at the anchor is
derived from its membership in the ORIGINAL unit ball. The restriction to
B15(a) is used only to call the existing moving-center theorem; every energy
in the conclusion is transported back to the original witness. -/
private theorem exists_original_baseline_center_upper_tolerance
    (d : ℕ) (hd : 0 < d) {Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 < e) :
    ∃ κ > (0 : ℝ), ∀ (n : ℕ)
      (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (o : EuclideanSpace ℝ (Fin d))
      (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
      IsDomainStationary hu →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      ∀ a ∈ ball o 1,
      sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) - κ ≤
        regularizedDirichletEnergy hu a 1 →
      ∀ x, dist x a ≤ 5 / 2 → regularizedDirichletEnergy hu x 12 ≤
        sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) + e := by
  let J : ℝ := ((d : ℝ) / 4) /
    ((15 : ℝ) ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ)))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (15 : ℝ) ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
      (neg_neg_of_pos hd'))
  have hJ : 0 < J := div_pos (div_pos hd' (by norm_num)) hden
  obtain ⟨t, κ, ht, ht1, hκ, hbudget⟩ := exists_high_band_center_budget d hΛ hJ he
  refine ⟨κ, hκ, ?_⟩
  intro n u o hu h henergy a ha hanchor x hx
  let M := sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1)
  have hbounded : BddAbove ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) := by
    refine ⟨‖(16 : ℝ) ^ (2 - (d : ℝ))‖ *
      (∫ y in ball o 20, weakEnergyDensity hu y), ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using norm_regularizedDirichletEnergy_le hu y 16)
  have h16 : regularizedDirichletEnergy hu a 16 ≤ M :=
    le_csSup hbounded ⟨a, ha, rfl⟩
  have hball16 : ball a 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hao : dist a o < 1 := ha
    linarith only [hao]
  have h15 : ball a 15 ⊆ ball o 20 :=
    (ball_subset_ball (by norm_num : (15 : ℝ) ≤ 16)).trans hball16
  have hI := h.radial_energy_le_of_anchor hd measurableSet_ball isBounded_ball a
    (r := 1) (q := 15) (R := 16) (M := M) (ξ := κ)
    (by norm_num) (by norm_num) (by norm_num) hball16 h16 hanchor
  change (∫ y in ball a 15, ‖weakDifferential hu y (y - a)‖ ^ 2) ≤ J * κ at hI
  have h12 : regularizedDirichletEnergy hu a 12 ≤ M :=
    (h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball a hball16
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)).trans h16
  let hv (j : Fin n) := (hu j).restrict isOpen_ball h15
  have hstat : IsDomainStationary hv := h.restrict measurableSet_ball isOpen_ball h15
  have henergyv : (∫ y in ball a 15, weakEnergyDensity hv y) ≤ Λ := by
    simp only [hv, weakEnergyDensity_restrict]
    exact (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Filter.Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Filter.Eventually.of_forall h15)).trans henergy
  have hIv : (∫ y in ball a 15, ‖weakDifferential hv y (y - a)‖ ^ 2) ≤ J * κ := by
    simpa only [hv, weakDifferential_restrict] using hI
  have heq (z : EuclideanSpace ℝ (Fin d)) (hz : ball z 12 ⊆ ball a 15) :
      regularizedDirichletEnergy hv z 12 = regularizedDirichletEnergy hu z 12 :=
    regularizedDirichletEnergy_restrict measurableSet_ball isOpen_ball h15 hu z
      (by norm_num) hz
  have hquery : ball x 12 ⊆ ball a 15 := by
    apply ball_subset_ball'
    linarith only [hx]
  have hcenter := hstat.regularizedDirichletEnergy_le_center_add_radial_error
    (A := (5 / 2 : ℝ)) (q := 12) hx (by norm_num) (by norm_num) ht ht1
  rw [heq x hquery, heq a (ball_subset_ball (by norm_num))] at hcenter
  apply hcenter.trans
  calc
    _ ≤ M + (2 * (12 : ℝ) ^ (1 - (d : ℝ)) * Λ * t * (5 / 2) +
        4 * (12 : ℝ) ^ (1 - (d : ℝ)) * t ^ (-(d : ℝ)) *
          Real.sqrt Λ * Real.sqrt (J * κ)) := by
      rw [add_assoc]
      gcongr
    _ ≤ M + e := by linarith only [hbudget]

/-- Choose a high-energy band and a smaller permitted initial anchor loss
without changing any preselected family. The upper baseline and radial symmetry
are conclusions on the ORIGINAL source. The scale cap is explicit: `s ≤ 3/5`
ensures that the doubling query `20*s` lies below the controlled radius 12.

The parameter `g` is an already fixed good-radius tolerance. The output band
is at most `g/2`, so its lower-energy condition implies the old maximality (f3).
`hcap` is the already returned anchor-loss allowance; choosing a smaller input
loss takes place before the map and its construction. No low-band cover follows.
-/
theorem exists_original_baseline_high_energy_band_radial_parameters
    (d : ℕ) (hd : 0 < d) {Λ σ g hcap : ℝ}
    (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hg : 0 < g) (hcap_pos : 0 < hcap) :
    ∃ κ > (0 : ℝ), κ ≤ hcap ∧ ∃ b > (0 : ℝ), b ≤ g / 2 ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)),
        IsDomainStationary hu →
        (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
        ∀ a ∈ ball o 1,
        sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) - κ ≤
          regularizedDirichletEnergy hu a 1 →
        (∀ x, dist x a ≤ 5 / 2 → regularizedDirichletEnergy hu x 12 ≤
          sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) +
            σ / (4 * radialSymmetryConstant d)) ∧
        ∀ x, dist x a ≤ 5 / 2 → ∀ c s : ℝ,
          0 < c → c ≤ s → s ≤ 3 / 5 →
          sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) - b ≤
            regularizedDirichletEnergy hu x c →
          IsQuantitativelySymmetric hu 0 σ x (10 * s) := by
  let C := radialSymmetryConstant d
  have hC : 0 < C := radialSymmetryConstant_pos hd
  let e := σ / (4 * C)
  have he : 0 < e := div_pos hσ (by positivity)
  obtain ⟨κ₀, hκ₀, hupper⟩ := exists_original_baseline_center_upper_tolerance d hd hΛ he
  let κ := min hcap κ₀
  let b := min (g / 2) e
  have hκ : 0 < κ := lt_min hcap_pos hκ₀
  have hb : 0 < b := lt_min (by positivity) he
  refine ⟨κ, hκ, min_le_left _ _, b, hb, min_le_left _ _, ?_⟩
  intro n u o hu h henergy a ha hanchor
  have hanchor₀ : sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) - κ₀ ≤
      regularizedDirichletEnergy hu a 1 := by
    have hk : κ ≤ κ₀ := min_le_right _ _
    linarith only [hk, hanchor]
  have hup := hupper n u o hu h henergy a ha hanchor₀
  refine ⟨hup, ?_⟩
  intro x hx c s hc hcs hs hband
  have hspos : 0 < s := hc.trans_le hcs
  have h10 : 0 < 10 * s := by positivity
  have h20 : 2 * (10 * s) ≤ (12 : ℝ) := by linarith only [hs]
  have hball12 : ball x 12 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hao : dist a o < 1 := ha
    have hxo := dist_triangle x a o
    linarith only [hx, hao, hxo]
  have hball20 : ball x (2 * (10 * s)) ⊆ ball o 20 :=
    (ball_subset_ball h20).trans hball12
  have hup20 : regularizedDirichletEnergy hu x (2 * (10 * s)) ≤
      sSup ((fun y => regularizedDirichletEnergy hu y 16) '' ball o 1) + e :=
    (h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball x hball12
      ⟨by positivity, h20⟩ ⟨by norm_num, le_rfl⟩ h20).trans (hup x hx)
  have hrad := h.radial_average_le_of_regularized_energy_band hd
    measurableSet_ball isBounded_ball x hc
    (by linarith only [hcs, hspos] : c ≤ 10 * s) hball20 hup20 hband
  have hbe : b ≤ e := min_le_right _ _
  have hbudget : C * (e + b) < σ := by
    have heq : (4 * C) * e = σ := by
      dsimp only [e]
      field_simp [hC.ne']
    have hm := mul_le_mul_of_nonneg_left hbe hC.le
    nlinarith only [heq, hm, hσ]
  apply (isQuantitativelySymmetric_zero_iff hu σ x (10 * s)).mpr
  exact ⟨h10, (ball_subset_ball (by linarith only [h10])).trans hball20,
    hrad.trans_lt hbudget⟩

end DeGiorgi
