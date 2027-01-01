/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.QuantitativeDifferentiation
import HarmonicMaps.QuantitativeStratification.SymmetryComparison

import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.QuantitativeStratification.SymmetryScaling

/-!
# Quantitative dimension reduction at an off-plane point

An actual small outer-plane score and a uniformly selected radial good scale
produce symmetry along the original plane enlarged by the point's normal
displacement. The upper radius is prescribed before the map. The averaged B2
specialization includes every source dimension and the original input-tolerance
threshold. No compactness or target-space regularity is required.

Source: Chow--Jiang--Naber, Chapter4 `thm: quant dim reduct 4.21` and
`eq 4.45 04292025`, complete working book V112. The direct normal-vector
comparison replaces the earlier unit-vector approximation in that proof.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section

private theorem offPlane_score_lt_of_separate_budgets
    {S D H ε γ ρ r : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (hr : r ^ 2 ≤ 1) (hρ : γ ^ 2 ≤ ρ) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hscore : S * ρ ≤ (3 * ρ + 18 * r ^ 2) * D + (2 * ρ + 9 * r ^ 2) * H)
    (hDsmall : (3 * γ ^ 2 + 18) * D ≤ ε * γ ^ 2 / 4)
    (hHsmall : (2 * γ ^ 2 + 9) * H < ε * γ ^ 2 / 4) : S < ε := by
  have hγsq : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hρpos : 0 < ρ := hγsq.trans_le hρ
  have hrγ : r ^ 2 * γ ^ 2 ≤ ρ :=
    (mul_le_mul_of_nonneg_right hr hγsq.le).trans (by simpa using hρ)
  have hcD : (3 * ρ + 18 * r ^ 2) * γ ^ 2 ≤ (3 * γ ^ 2 + 18) * ρ := by
    nlinarith only [hrγ]
  have hcH : (2 * ρ + 9 * r ^ 2) * γ ^ 2 ≤ (2 * γ ^ 2 + 9) * ρ := by
    nlinarith only [hrγ]
  have hs : S * (ρ * γ ^ 2) ≤
      ((3 * γ ^ 2 + 18) * D + (2 * γ ^ 2 + 9) * H) * ρ := by
    calc
      S * (ρ * γ ^ 2) = (S * ρ) * γ ^ 2 := by ring
      _ ≤ ((3 * ρ + 18 * r ^ 2) * D + (2 * ρ + 9 * r ^ 2) * H) * γ ^ 2 :=
        mul_le_mul_of_nonneg_right hscore hγsq.le
      _ = ((3 * ρ + 18 * r ^ 2) * γ ^ 2) * D +
          ((2 * ρ + 9 * r ^ 2) * γ ^ 2) * H := by ring
      _ ≤ ((3 * γ ^ 2 + 18) * ρ) * D + ((2 * γ ^ 2 + 9) * ρ) * H :=
        add_le_add (mul_le_mul_of_nonneg_right hcD hD)
          (mul_le_mul_of_nonneg_right hcH hH)
      _ = ((3 * γ ^ 2 + 18) * D + (2 * γ ^ 2 + 9) * H) * ρ := by ring
  have hbudget : (3 * γ ^ 2 + 18) * D + (2 * γ ^ 2 + 9) * H < ε * γ ^ 2 := by
    have hh := add_lt_add_of_le_of_lt hDsmall hHsmall
    have hp := mul_pos hε hγsq
    linarith only [hh, hp]
  have hfinal : S * (ρ * γ ^ 2) < ε * (ρ * γ ^ 2) := by
    calc
      S * (ρ * γ ^ 2) ≤
          ((3 * γ ^ 2 + 18) * D + (2 * γ ^ 2 + 9) * H) * ρ := hs
      _ < (ε * γ ^ 2) * ρ := mul_lt_mul_of_pos_right hbudget hρpos
      _ = ε * (ρ * γ ^ 2) := by ring
  exact lt_of_mul_lt_mul_right hfinal (mul_pos hρpos hγsq).le

namespace DeGiorgi

/-- A stationary map with small score relative to an actual plane gains the
normal displacement direction at every quantitatively off-plane point, on an
admissible scale bounded both below and by a prescribed upper radius. All scalar
choices precede the target, source, map, plane, and comparison point. -/
theorem exists_uniform_off_plane_symmetry_scale (d : ℕ) (hd : 0 < d)
    (Λ γ ε Rmax : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hRmax : 0 < Rmax) (hRmax1 : Rmax ≤ 1) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ Rmax ∧
      ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
        IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆ Ω →
        (∫ y in Ω, weakEnergyDensity hu y) ≤ Λ →
        ∀ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
          (x : EuclideanSpace ℝ (Fin d)),
          x ∈ Metric.ball 0 1 → weakSymmetryEnergy hu P 0 2 < δ →
          γ ≤ ‖Pᗮ.starProjection x‖ →
          ∃ s ∈ Icc σ Rmax, Metric.ball x s ⊆ Ω ∧
            Module.finrank ℝ ↥(P ⊔ Submodule.span ℝ ({Pᗮ.starProjection x} : Set _)) =
              Module.finrank ℝ P + 1 ∧
            weakSymmetryEnergy hu (P ⊔ Submodule.span ℝ ({Pᗮ.starProjection x} : Set _))
              x s < ε := by
  let A : ℝ := 3 * γ ^ 2 + 18
  let B : ℝ := 2 * γ ^ 2 + 9
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  let η : ℝ := (ε * γ ^ 2 / 4) / B
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨σ, hσ, hσhalf, hgood⟩ :=
    exists_uniform_radial_symmetry_scale_below d hd Λ η Rmax hη hRmax
  let W : ℝ := (2 / σ) ^ d
  have hW : 0 < W := by dsimp only [W]; positivity
  let δ : ℝ := (ε * γ ^ 2 / 4) / (A * W)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨σ, hσ, δ, hδ, (hσhalf.trans ?_), ?_⟩
  · linarith only [hRmax]
  intro n Ω u hu h hΩ hΩb houter henergy P x hx hscore hsep
  have hballMax : Metric.ball x Rmax ⊆ Ω := by
    apply Set.Subset.trans ?_ houter
    apply Metric.ball_subset_ball'
    have hx0 : dist x 0 < 1 := hx
    linarith only [hx0, hRmax1]
  obtain ⟨s, hsσ, hsouter, hsrad⟩ := hgood hu h hΩ hΩb henergy x hballMax
  have hs : 0 < s := hσ.trans_le hsσ.1
  have hs1 : s ≤ 1 := hsσ.2.trans hRmax1
  have hs2 : s ≤ 2 := by linarith only [hs1]
  have hcontain : Metric.ball x s ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    apply Metric.ball_subset_ball'
    have hx0 : dist x 0 < 1 := hx
    linarith only [hx0, hs1]
  obtain ⟨_, hinner, hrad⟩ := (isQuantitativelySymmetric_zero_iff hu η x s).mp hsrad
  let v := Pᗮ.starProjection x
  let Q := P ⊔ Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin d)))
  have hv : v ≠ 0 := by
    intro hvzero
    have hvnorm : ‖v‖ = 0 := by rw [hvzero, norm_zero]
    change γ ≤ ‖v‖ at hsep
    linarith only [hsep, hvnorm, hγ]
  have hvP : v ∈ Pᗮ := Pᗮ.starProjection_apply_mem x
  have hQ : Module.finrank ℝ Q = Module.finrank ℝ P + 1 := by
    apply Submodule.finrank_sup_span_singleton
    intro hv'
    exact hv (inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal hv' hvP))
  let D : ℝ := (2 / s) ^ d * δ
  let H : ℝ := ⨍ y in Metric.ball x s, ‖weakDifferential hu y (y - x)‖ ^ 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hH : 0 ≤ H := average_nonneg fun y => sq_nonneg _
  have hratio : 2 / s ≤ 2 / σ :=
    div_le_div_of_nonneg_left (by norm_num) hσ hsσ.1
  have hpow : (2 / s) ^ d ≤ W :=
    pow_le_pow_left₀ (by positivity) hratio d
  have hDsmall : A * D ≤ ε * γ ^ 2 / 4 := by
    calc
      A * D ≤ A * (W * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hδ.le) hA.le
      _ = (A * W) * ((ε * γ ^ 2 / 4) / (A * W)) := by dsimp only [δ]; ring
      _ = ε * γ ^ 2 / 4 := mul_div_cancel₀ _ (mul_pos hA hW).ne'
  have hHsmall : B * H < ε * γ ^ 2 / 4 := by
    have hh := mul_lt_mul_of_pos_left hrad hB
    simpa only [η, mul_div_cancel₀ _ hB.ne'] using hh
  have hscoreQ := weakSymmetryEnergy_orthogonal_extension_mul_norm_sq_le hu P
    hs hs2 houter hcontain hscore
  simp only [sub_zero] at hscoreQ
  change weakSymmetryEnergy hu Q x s * ‖v‖ ^ 2 ≤
    (3 * ‖v‖ ^ 2 + 18 * s ^ 2) * D + (2 * ‖v‖ ^ 2 + 9 * s ^ 2) * H at hscoreQ
  have hrSq : s ^ 2 ≤ 1 := by nlinarith only [hs, hs1]
  have hρ : γ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hγ.le hsep 2
  have hfinal : weakSymmetryEnergy hu Q x s < ε :=
    offPlane_score_lt_of_separate_budgets hε hγ hrSq hρ hD hH hscoreQ hDsmall hHsmall
  exact ⟨s, hsσ, hinner, hQ, hfinal⟩

end DeGiorgi
end

open MeasureTheory Metric Set
noncomputable section
namespace DeGiorgi

/-- Quantitative dimension reduction with the book's averaged B2 energy budget.
Both scale bounds and the permitted input tolerance are selected before the
target, map, symmetry dimension, original plane, and off-plane query point. -/
theorem exists_quantitative_dimension_reduction_parameters (d : ℕ)
    (Λ ε Rmax : ℝ) (hε : 0 < ε) (hRmax : 0 < Rmax) (hRmax1 : Rmax ≤ 1) :
    ∃ σ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), σ ≤ Rmax ∧
      ∀ {n : ℕ}
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball 0 2)),
        IsDomainStationary hu →
        (⨍ y in ball 0 2, weakEnergyDensity hu y) ≤ Λ →
        ∀ {k : ℕ} {δ : ℝ} (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          Module.finrank ℝ P = k → δ ≤ δ₀ → weakSymmetryEnergy hu P 0 2 < δ →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            ε < infDist x (P : Set (EuclideanSpace ℝ (Fin d))) →
            ∃ r ∈ Icc σ Rmax, IsQuantitativelySymmetric hu (k + 1) ε x r := by
  by_cases hd : d = 0
  · subst d
    refine ⟨Rmax / 2, by positivity, 1, by norm_num, by linarith, ?_⟩
    intro n u hu h henergy k δ P hP hδ hscore x hx hsep
    have hxzero : x = 0 := Subsingleton.elim _ _
    have hdist : infDist x (P : Set (EuclideanSpace ℝ (Fin 0))) = 0 := by
      rw [hxzero]
      exact infDist_zero_of_mem P.zero_mem
    rw [hdist] at hsep
    exact False.elim ((not_lt_of_ge hε.le) hsep)
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let V : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2)
  obtain ⟨σ, hσ, δ₀, hδ₀, hσcap, hparameters⟩ :=
    exists_uniform_off_plane_symmetry_scale d hdpos (V * Λ) ε ε Rmax
      hε hε hRmax hRmax1
  refine ⟨σ, hσ, δ₀, hδ₀, hσcap, ?_⟩
  intro n u hu h henergy k δ P hP hδ hscore x hx hsep
  have htotal : (∫ y in ball 0 2, weakEnergyDensity hu y) ≤ V * Λ := by
    have heq := measure_smul_setAverage (μ := (volume : Measure _))
      (weakEnergyDensity hu) (s := ball 0 2) (measure_ball_lt_top (μ := volume)).ne
    rw [smul_eq_mul] at heq
    rw [← heq]
    exact mul_le_mul_of_nonneg_left henergy measureReal_nonneg
  have hnormal : infDist x (P : Set (EuclideanSpace ℝ (Fin d))) =
      ‖Pᗮ.starProjection x‖ := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Pᗮ.norm_starProjection_eq_infDist x).symm
  obtain ⟨r, hr, hball, hrank, hgain⟩ := hparameters hu h
    measurableSet_ball isBounded_ball Subset.rfl htotal P x hx
      (hscore.trans_le hδ) (by simpa only [hnormal] using hsep.le)
  exact ⟨r, hr, hσ.trans_le hr.1, hball, P ⊔ Submodule.span ℝ {Pᗮ.starProjection x},
    by simpa only [hP] using hrank, hgain⟩

end DeGiorgi
end

/-!
# Original-source off-plane scale transport

Original-source scale transport for the near branch of actual annular localization.
All normalized scale/tolerance choices precede the original map and query. The
local energy budget is derived from the original B20 energy by stationary
monotonicity on B8 at the actual query center, before restricting the pullback
to B2. The original plane and its actual normal extension are retained.
-/

open Set Metric MeasureTheory Filter
noncomputable section
namespace DeGiorgi

/-- Original-source off-plane symmetry on a relative scale window. The tolerance
and relative lower scale are chosen uniformly before the map and physical scale.
The gained direction is the actual normal displacement from the original plane. -/
theorem exists_original_source_off_plane_symmetry_scale
    (d : ℕ) (hd : 0 < d) (Λ γ ε Rmax : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hRmax : 0 < Rmax) (hRmax1 : Rmax ≤ 1) :
    ∃ σ > (0 : ℝ), ∃ δ > (0 : ℝ), σ ≤ Rmax ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)),
        IsDomainStationary hu →
        (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ →
        ∀ y ∈ ball o 2, ∀ {R : ℝ}, 0 < R → R ≤ 4 →
        ∀ (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
          (x : EuclideanSpace ℝ (Fin d)),
          x ∈ ball y R → weakSymmetryEnergy hu P y (2 * R) < δ →
          γ * R ≤ ‖Pᗮ.starProjection (x - y)‖ →
          ∃ s ∈ Icc (σ * R) (Rmax * R), ball x s ⊆ ball o 20 ∧
            Module.finrank ℝ
              ↥(P ⊔ Submodule.span ℝ ({Pᗮ.starProjection (x - y)} : Set _)) =
              Module.finrank ℝ P + 1 ∧
            weakSymmetryEnergy hu
              (P ⊔ Submodule.span ℝ ({Pᗮ.starProjection (x - y)} : Set _)) x s < ε := by
  obtain ⟨σ, hσ, δ, hδ, hσmax, hparameters⟩ :=
    exists_uniform_off_plane_symmetry_scale d hd
      ((4 : ℝ) ^ (2 - (d : ℝ)) * Λ) γ ε Rmax hγ hε hRmax hRmax1
  refine ⟨σ, hσ, δ, hδ, hσmax, ?_⟩
  intro n o u hu hstat henergy y hy R hR hR4 P x hx hscore hsep
  have hy8 : ball y 8 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hyo : dist y o < 2 := hy
    linarith only [hyo]
  have hR2 : R * 2 ≤ (8 : ℝ) := by linarith only [hR4]
  have hpull : ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆
      (fun z => y + R • z) ⁻¹' ball o 20 :=
    ball_subset_blowup_domain y hy8 hR hR2
  let hv (j : Fin n) := ((hu j).compAddSmul y hR.ne').restrict isOpen_ball hpull
  have hstatv : IsDomainStationary hv :=
    (hstat.compAddSmul y hR.ne').restrict
      (measurableSet_ball.preimage (by fun_prop)) isOpen_ball hpull
  have hint : (∫ z in ball y 8, weakEnergyDensity hu z) ≤ Λ :=
    (setIntegral_mono_set (integrable_weakEnergyDensity hu)
      (Eventually.of_forall (weakEnergyDensity_nonneg hu))
      (Eventually.of_forall hy8)).trans henergy
  have houter : scaledDirichletEnergy hu y 8 ≤ (8 : ℝ) ^ (2 - (d : ℝ)) * Λ :=
    mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (by norm_num) _)
  have hcoeff : (2 : ℝ) ^ ((d : ℝ) - 2) * (8 : ℝ) ^ (2 - (d : ℝ)) =
      (4 : ℝ) ^ (2 - (d : ℝ)) := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4),
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (d : ℝ) - 2 + (2 - d) = 0 by ring, Real.rpow_zero, one_mul]
  have henergyv : (∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      weakEnergyDensity hv z) ≤ (4 : ℝ) ^ (2 - (d : ℝ)) * Λ := by
    have hb := hstat.integral_weakEnergyDensity_blowup_le measurableSet_ball y
      (by norm_num : (0 : ℝ) < 8) hy8 hR (by norm_num : (0 : ℝ) < 2) hR2
    apply hb.trans
    calc
      (2 : ℝ) ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu y 8 ≤
          (2 : ℝ) ^ ((d : ℝ) - 2) * ((8 : ℝ) ^ (2 - (d : ℝ)) * Λ) :=
        mul_le_mul_of_nonneg_left houter (Real.rpow_nonneg (by norm_num) _)
      _ = (4 : ℝ) ^ (2 - (d : ℝ)) * Λ := by rw [← mul_assoc, hcoeff]
  let z : EuclideanSpace ℝ (Fin d) := R⁻¹ • (x - y)
  have hcenter : y + R • z = x := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff]
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
    exact (div_lt_one hR).mpr (by simpa only [mem_ball, dist_eq_norm] using hx)
  have hscorev : weakSymmetryEnergy hv P 0 2 < δ := by
    rw [weakSymmetryEnergy_restrict,
      weakSymmetryEnergy_compAddSmul hu P y 0 hR 2]
    simpa only [smul_zero, add_zero, mul_comm R 2] using hscore
  have hsepv : γ ≤ ‖Pᗮ.starProjection z‖ := by
    dsimp only [z]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_eq_div]
    exact (le_div_iff₀ hR).mpr hsep
  obtain ⟨s, hs, hsball, hrank, hgain⟩ := hparameters hv hstatv
    measurableSet_ball isBounded_ball Subset.rfl henergyv P z hz hscorev hsepv
  have hplane : P ⊔ Submodule.span ℝ ({Pᗮ.starProjection z} : Set _) =
      P ⊔ Submodule.span ℝ ({Pᗮ.starProjection (x - y)} : Set _) := by
    dsimp only [z]
    rw [map_smul, Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hR.ne'))]
  rw [hplane] at hrank hgain
  have hgainOriginal : weakSymmetryEnergy hu
      (P ⊔ Submodule.span ℝ ({Pᗮ.starProjection (x - y)} : Set _)) x (R * s) < ε := by
    rw [weakSymmetryEnergy_restrict,
      weakSymmetryEnergy_compAddSmul hu _ y z hR s, hcenter] at hgain
    exact hgain
  have hsurj : Function.Surjective
      (fun w : EuclideanSpace ℝ (Fin d) => y + R • w) := by
    intro w
    refine ⟨R⁻¹ • (w - y), ?_⟩
    change y + R • (R⁻¹ • (w - y)) = w
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    abel
  have hball : ball x (R * s) ⊆ ball o 20 := by
    apply hsurj.preimage_subset_preimage_iff.mp
    rw [← hcenter, Metric.preimage_add_smul_ball y z hR s]
    exact hsball.trans hpull
  refine ⟨R * s, ?_, hball, hrank, hgainOriginal⟩
  constructor
  · simpa only [mul_comm R σ] using mul_le_mul_of_nonneg_left hs.1 hR.le
  · simpa only [mul_comm R Rmax] using mul_le_mul_of_nonneg_left hs.2 hR.le

end DeGiorgi
end
