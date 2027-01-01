/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.GeometricEnergyDrop
import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation

import HarmonicMaps.QuantitativeStratification.SymmetryCenterChange
import HarmonicMaps.Analysis.Sobolev.RegularizedSpatialEnergy

/-!
# Old-carrier harmonic data on the actual canonical finite prefix

Source: working v88, Chapter9, `l:annular_decomp:canonical_prefix_harmonic`.
The same-seed witness and the canonical truncation identity are used here.
Old-carrier certificates remain explicit inputs; they are not silently supplied
for a new Gram selection. No measure comparison or uniform upper mass is claimed.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace DeGiorgi

variable {d n : ℕ}

/-- Original-carrier cutoff, pinching, density and all-radii symmetry data
transfer to the SAME canonical prefix inside an explicit physical margin.
The source remains the original B20, and the higher-symmetry tolerance loss is
explicit. The assumed certificates concern only the original actual limit. -/
theorem IsDomainStationary.symmetry_pinching_on_fourfold_canonical_prefix_in_ball
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ≥0}
    (D : Reifenberg.CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (Pcoarse : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = Pcoarse)
    (N : ℕ) (hN : 0 < N) (Rwin : ℝ) (hRwin : Rwin + 1 / 16 ≤ 4)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {o a : EuclideanSpace ℝ (Fin d)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)}
    (h : IsDomainStationary hu) (ha : a ∈ ball o 1)
    {Λ δ₀ ε₀ ζ : ℝ}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    (hε₀ : 0 < ε₀) (hδsmall : δ₀ ≤ (ε₀ / (2 : ℝ) ^ (d + 1)) / 4) :
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let cp := fun z : EuclideanSpace ℝ (Fin d) => 4 * c ((1 / 4 : ℝ) • (z - a))
    LipschitzWith 2 cp →
    (∀ x ∈ K ∩ ball a 4, cp x ≤ 1 / 2) →
    (∀ x ∈ K ∩ ball a 4, 0 < cp x →
      regularizedDirichletEnergy hu x 8 -
        regularizedDirichletEnergy hu x (cp x / 100) ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, cp x = 0 →
      ∃ l : ℝ, Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 l) ∧
        regularizedDirichletEnergy hu x 8 - l ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, ∀ t : ℝ, cp x / 100 < t → t ≤ 4 →
      IsQuantitativelySymmetric hu k δ₀ x t ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) ε₀ x t) →
    ∀ y ∈ ((fun z : EuclideanSpace ℝ (Fin d) => a + (4 : ℝ) • z) ''
      range ((D.truncate N).limitMap (hF.max_stage_cutoff N hN))) ∩ ball a Rwin,
      let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
      let q : ℝ := max (cp y) (8 * (1 / 1000 : ℝ) ^ N)
      0 < q ∧ q ≤ 1 ∧
      0 ≤ regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ∧
      regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ≤
        ζ + (2 + 2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ * κ ∧
      ∀ r : ℝ, q < r → r ≤ 1 / 8 →
        IsQuantitativelySymmetric hu k
          (3 * (2 : ℝ) ^ d * δ₀ + κ ^ 2 *
            ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              (2 : ℝ) ^ (2 - (d : ℝ)) * Λ) / 50) y (10 * r) ∧
        ¬ IsQuantitativelySymmetric hu (k + 1)
          (ε₀ / (2 : ℝ) ^ (d + 1)) y (2 * r) := by
  classical
  dsimp only
  intro hLip hcut hpinch hzero hsym y hy
  let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
  let cp : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z => 4 * c ((1 / 4 : ℝ) • (z - a))
  let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
  let f : ℝ := 8 * (1 / 1000 : ℝ) ^ N
  let q : ℝ := max (cp y) f
  have hf : 0 < f := by dsimp [f]; positivity
  have hstage : 2 * (1 / 1000 : ℝ) ^ N < 2 := by
    have hp : (1 / 1000 : ℝ) ^ N < 1 := by
      simpa only [pow_zero] using pow_lt_pow_right_of_lt_one₀
        (by norm_num : (0 : ℝ) < 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1) hN
    linarith
  have hseed := hF.seed_eq_max_cutoff_of_constant_coarse
    (by positivity : 0 ≤ 2 * (1 / 1000 : ℝ) ^ N) hstage Pcoarse hcoarse
  have hyfinite : y ∈ (fun z : EuclideanSpace ℝ (Fin d) => a + (4 : ℝ) • z) ''
      D.finiteImage hF (N + 1) := by
    rw [← D.range_limitMap_truncate_eq_finiteImage hF N hN hseed]
    exact hy.1
  obtain ⟨b, _hb, htail⟩ :=
    D.exists_common_seed_limit_of_mem_fourfold_finiteImage_succ hF hsmall N a hyfinite
  let x := a + (4 : ℝ) • D.limitMap hF b
  change dist y x ≤ κ * f at htail
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ : κ ≤ 1 / 4 := by
    have hh : ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast hsmall
    dsimp only [κ]
    linarith
  have hfsmall : f ≤ 1 / 4 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    have hp := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (by norm_num : (1 / 1000 : ℝ) ≤ 1) (n := j)
    dsimp only [f]
    rw [pow_succ]
    nlinarith only [hp]
  have htailSmall : dist y x ≤ 1 / 16 := by
    exact htail.trans ((mul_le_mul hκ hfsmall hf.le (by norm_num)).trans_eq (by norm_num))
  have hxa : dist x a < 4 := by
    have hh := dist_triangle x y a
    rw [dist_comm x y] at hh
    have hya : dist y a < Rwin := hy.2
    linarith
  have hxK : x ∈ K := ⟨b, rfl⟩
  have hx : x ∈ K ∩ ball a 4 := ⟨hxK, by change dist x a < 4; linarith⟩
  have hcx0 : 0 ≤ cp x := by
    have hxunit : (1 / 4 : ℝ) • (x - a) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_ball, dist_zero_right, norm_smul]
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hn : ‖x - a‖ < 4 := hxa
      linarith
    exact mul_nonneg (by norm_num) (hF.cutoff_bounds _ hxunit).1
  have hcx : cp x ≤ 1 / 2 := hcut x hx
  have hLipxy : |cp y - cp x| ≤ 2 * dist y x := by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using hLip.dist_le_mul y x
  have hcpy : cp y ≤ 5 / 8 := by
    have hh := le_abs_self (cp y - cp x)
    linarith
  have hq : 0 < q := hf.trans_le (le_max_right _ _)
  have hq1 : q ≤ 1 := max_le (by linarith) (by linarith)
  have hfq : f ≤ q := le_max_right _ _
  have hdist : dist y x ≤ κ * q := htail.trans (mul_le_mul_of_nonneg_left hfq hκ0)
  have hcxq : cp x ≤ 3 * q / 2 := by
    have hh := neg_le_abs (cp y - cp x)
    have hcyq : cp y ≤ q := le_max_left _ _
    have hκq := mul_le_mul_of_nonneg_right hκ hq.le
    linarith only [hh, hLipxy, hcyq, hdist, hκq]
  have hcutq : cp x / 100 < q := by linarith only [hcxq, hq]
  have hxo : dist x o < 5 := by
    have hh := dist_triangle x a o
    have hao : dist a o < 1 := ha
    linarith
  have hx8 : ball x 8 ⊆ ball o 20 := by
    apply ball_subset_ball'
    linarith
  have hy2 : ball y 2 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have hh := dist_triangle y a o
    have hao : dist a o < 1 := ha
    have hya : dist y a < Rwin := hy.2
    linarith
  have hxq : ball x q ⊆ ball o 20 :=
    (ball_subset_ball (by linarith : q ≤ 8)).trans hx8
  have hpinchq : regularizedDirichletEnergy hu x 8 -
      regularizedDirichletEnergy hu x q ≤ ζ := by
    rcases eq_or_lt_of_le hcx0 with hcz | hcp
    · obtain ⟨l, hl, hgap⟩ := hzero x hx hcz.symm
      have hle := h.regularizedEnergy_density_le measurableSet_ball isBounded_ball
        x hl hq hxq
      linarith
    · have hle := h.monotoneOn_regularizedDirichletEnergy measurableSet_ball
        isBounded_ball x hxq
        (show cp x / 100 ∈ Ioc (0 : ℝ) q from ⟨by positivity, hcutq.le⟩)
        (show q ∈ Ioc (0 : ℝ) q from ⟨hq, le_rfl⟩) hcutq.le
      have hgap := hpinch x hx hcp
      linarith
  have hgap := h.regularizedDirichletEnergy_drop_near_center_le
    measurableSet_ball isBounded_ball hq hq1 (by linarith : κ ≤ 1)
    hdist hx8 henergy hpinchq
  have hmono := h.monotoneOn_regularizedDirichletEnergy measurableSet_ball
    isBounded_ball y hy2
    (show q ∈ Ioc (0 : ℝ) 2 from ⟨hq, by linarith⟩)
    (show (2 : ℝ) ∈ Ioc (0 : ℝ) 2 by norm_num) (by linarith : q ≤ 2)
  refine ⟨hq, hq1, sub_nonneg.mpr hmono, hgap, ?_⟩
  intro r hqr hr8
  have hr : 0 < r := hq.trans hqr
  have hdistr : dist y x ≤ κ * r := hdist.trans (mul_le_mul_of_nonneg_left hqr.le hκ0)
  have hposOld := (hsym x hx (20 * r) (by linarith only [hcutq, hqr, hr])
    (by linarith only [hr8])).1
  have hpos := h.isQuantitativelySymmetric_near_center measurableSet_ball
    (show 0 < 10 * r by positivity) (show 10 * r ≤ 2 by linarith only [hr8])
    (show κ / 10 ≤ 1 by linarith only [hκ])
    (show dist y x ≤ (κ / 10) * (10 * r) by nlinarith only [hdistr])
    hy2 henergy (by simpa only [show 2 * (10 * r) = 20 * r by ring] using hposOld)
  have hpos' : IsQuantitativelySymmetric hu k
      (3 * (2 : ℝ) ^ d * δ₀ + κ ^ 2 *
        ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          (2 : ℝ) ^ (2 - (d : ℝ)) * Λ) / 50) y (10 * r) := by
    have heq : 2 * (κ / 10) ^ 2 *
        ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          (2 : ℝ) ^ (2 - (d : ℝ)) * Λ) = κ ^ 2 *
        ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          (2 : ℝ) ^ (2 - (d : ℝ)) * Λ) / 50 := by ring
    simpa only [heq] using hpos
  have hlocal := hsym x hx r (hcutq.trans hqr) (by linarith only [hr8])
  have hε : 0 < ε₀ / (2 : ℝ) ^ (d + 1) := div_pos hε₀ (by positivity)
  have hnon : ¬ IsQuantitativelySymmetric hu (k + 1)
      ((2 : ℝ) ^ (d + 1) * (ε₀ / (2 : ℝ) ^ (d + 1))) x r := by
    simpa only [mul_div_cancel₀ ε₀ (by positivity : (2 : ℝ) ^ (d + 1) ≠ 0)]
      using hlocal.2
  have hxy : dist x y ≤ r := by
    rw [dist_comm]
    exact hdistr.trans (by nlinarith only [hκ, hr])
  exact ⟨hpos', not_isQuantitativelySymmetric_near_center hε hxy
    hlocal.1 hnon hδsmall⟩

/-- The original physical radius-three statement is the unchanged restriction
of the boundary-margin transfer. -/
theorem IsDomainStationary.symmetry_pinching_on_fourfold_canonical_prefix
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ≥0}
    (D : Reifenberg.CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (Pcoarse : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = Pcoarse)
    (N : ℕ) (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {o a : EuclideanSpace ℝ (Fin d)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)}
    (h : IsDomainStationary hu) (ha : a ∈ ball o 1)
    {Λ δ₀ ε₀ ζ : ℝ}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    (hε₀ : 0 < ε₀) (hδsmall : δ₀ ≤ (ε₀ / (2 : ℝ) ^ (d + 1)) / 4) :
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let cp := fun z : EuclideanSpace ℝ (Fin d) => 4 * c ((1 / 4 : ℝ) • (z - a))
    LipschitzWith 2 cp →
    (∀ x ∈ K ∩ ball a 4, cp x ≤ 1 / 2) →
    (∀ x ∈ K ∩ ball a 4, 0 < cp x →
      regularizedDirichletEnergy hu x 8 -
        regularizedDirichletEnergy hu x (cp x / 100) ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, cp x = 0 →
      ∃ l : ℝ, Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 l) ∧
        regularizedDirichletEnergy hu x 8 - l ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, ∀ t : ℝ, cp x / 100 < t → t ≤ 4 →
      IsQuantitativelySymmetric hu k δ₀ x t ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) ε₀ x t) →
    ∀ y ∈ ((fun z : EuclideanSpace ℝ (Fin d) => a + (4 : ℝ) • z) ''
      range ((D.truncate N).limitMap (hF.max_stage_cutoff N hN))) ∩ ball a 3,
      let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
      let q : ℝ := max (cp y) (8 * (1 / 1000 : ℝ) ^ N)
      0 < q ∧ q ≤ 1 ∧
      0 ≤ regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ∧
      regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ≤
        ζ + (2 + 2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ * κ ∧
      ∀ r : ℝ, q < r → r ≤ 1 / 8 →
        IsQuantitativelySymmetric hu k
          (3 * (2 : ℝ) ^ d * δ₀ + κ ^ 2 *
            ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              (2 : ℝ) ^ (2 - (d : ℝ)) * Λ) / 50) y (10 * r) ∧
        ¬ IsQuantitativelySymmetric hu (k + 1)
          (ε₀ / (2 : ℝ) ^ (d + 1)) y (2 * r) := by
  exact h.symmetry_pinching_on_fourfold_canonical_prefix_in_ball
    D hF hsmall Pcoarse hcoarse N hN 3 (by norm_num)
    ha henergy hε₀ hδsmall

end DeGiorgi
end

/-!
# Harmonic certificates on the literal normalized canonical prefix

This coordinate specialization retains the original map, source, baseline
certificates, cutoff data and family. Its domain is finiteImage(N+1) intersected
with a ball having an explicit margin inside B(0,1). The original B(0,3/4)
endpoint is retained as a restriction. The physical point is a+4z and its energy floor is
exactly 4 max(c(z),2*1000^(-N)). Coarse constancy derives the common seed;
the canonical truncation theorem derives the range identity. Neither is an
extra input. The physical pinching and symmetry estimates are reused intact.

Source: working revision2026-10-26-v95, Chapter9, the actual-prefix
transfer used in `e:annular_decomp:prefix_full_integrated_coherence`.
No actual-limit certificate is manufactured, and no mass conclusion is asserted.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

variable {d n : ℕ}

/-- The physical harmonic transfer, stated on the literal normalized finite
image with its exact positive floor. All constants and source windows are
those of the original fourfold canonical-prefix theorem. -/
theorem IsDomainStationary.symmetry_pinching_on_normalized_canonical_prefix_in_ball
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ≥0}
    (D : Reifenberg.CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (Pcoarse : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = Pcoarse)
    (N : ℕ) (hN : 0 < N) (bWindow : ℝ) (hwindow : bWindow + 1 / 64 ≤ 1)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {o a : EuclideanSpace ℝ (Fin d)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)}
    (h : IsDomainStationary hu) (ha : a ∈ ball o 1)
    {Λ δ₀ ε₀ ζ : ℝ}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    (hε₀ : 0 < ε₀) (hδsmall : δ₀ ≤ (ε₀ / (2 : ℝ) ^ (d + 1)) / 4) :
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let cp := fun z : EuclideanSpace ℝ (Fin d) => 4 * c ((1 / 4 : ℝ) • (z - a))
    LipschitzWith 2 cp →
    (∀ x ∈ K ∩ ball a 4, cp x ≤ 1 / 2) →
    (∀ x ∈ K ∩ ball a 4, 0 < cp x →
      regularizedDirichletEnergy hu x 8 -
        regularizedDirichletEnergy hu x (cp x / 100) ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, cp x = 0 →
      ∃ l : ℝ, Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 l) ∧
        regularizedDirichletEnergy hu x 8 - l ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, ∀ t : ℝ, cp x / 100 < t → t ≤ 4 →
      IsQuantitativelySymmetric hu k δ₀ x t ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) ε₀ x t) →
    ∀ z ∈ D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) bWindow,
      let y := a + (4 : ℝ) • z
      let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
      let q : ℝ := 4 * max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      0 < q ∧ q ≤ 1 ∧
      0 ≤ regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ∧
      regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ≤
        ζ + (2 + 2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ * κ ∧
      ∀ r : ℝ, q < r → r ≤ 1 / 8 →
        IsQuantitativelySymmetric hu k
          (3 * (2 : ℝ) ^ d * δ₀ + κ ^ 2 *
            ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              (2 : ℝ) ^ (2 - (d : ℝ)) * Λ) / 50) y (10 * r) ∧
        ¬ IsQuantitativelySymmetric hu (k + 1)
          (ε₀ / (2 : ℝ) ^ (d + 1)) y (2 * r) := by
  dsimp only
  intro hLip hcut hpinch hzero hsym z hz
  have hphysical := h.symmetry_pinching_on_fourfold_canonical_prefix_in_ball
    D hF hsmall Pcoarse hcoarse N hN (4 * bWindow)
    (by linarith only [hwindow]) ha henergy hε₀ hδsmall
    hLip hcut hpinch hzero hsym
  have hFN := hF.max_stage_cutoff N hN
  have hfloor : 2 * (1 / 1000 : ℝ) ^ N < 2 :=
    (le_max_right (c 0) _).trans_lt
      (hFN.cutoff_bounds 0 (mem_ball_self (by norm_num))).2
  have hseed := hF.seed_eq_max_cutoff_of_constant_coarse
    (by positivity : (0 : ℝ) ≤ 2 * (1 / 1000 : ℝ) ^ N) hfloor Pcoarse hcoarse
  have hident := D.range_limitMap_truncate_eq_finiteImage hF N hN hseed
  have hzrange : z ∈ range ((D.truncate N).limitMap (hF.max_stage_cutoff N hN)) := by
    rw [hident]
    exact hz.1
  have hy : a + (4 : ℝ) • z ∈
      ((fun w : EuclideanSpace ℝ (Fin d) => a + (4 : ℝ) • w) ''
        range ((D.truncate N).limitMap (hF.max_stage_cutoff N hN))) ∩ ball a (4 * bWindow) := by
    refine ⟨⟨z, hzrange, rfl⟩, ?_⟩
    have hzn : ‖z‖ < bWindow := by
      simpa only [mem_ball, dist_zero_right] using hz.2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    norm_num only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [hzn]
  have hq : max (4 * c ((1 / 4 : ℝ) • ((a + (4 : ℝ) • z) - a)))
      (8 * (1 / 1000 : ℝ) ^ N) = 4 * max (c z) (2 * (1 / 1000 : ℝ) ^ N) := by
    rw [add_sub_cancel_left, smul_smul,
      show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul,
      mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  have hout := hphysical (a + (4 : ℝ) • z) hy
  dsimp only at hout
  rw [hq] at hout
  exact hout

/-- The original normalized three-quarter window is retained exactly. -/
theorem IsDomainStationary.symmetry_pinching_on_normalized_canonical_prefix
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ≥0}
    (D : Reifenberg.CutoffData c M₁ M₂) {k : ℕ} {Δ : ℝ≥0}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (Pcoarse : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → L 0 s = Pcoarse)
    (N : ℕ) (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {o a : EuclideanSpace ℝ (Fin d)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)}
    (h : IsDomainStationary hu) (ha : a ∈ ball o 1)
    {Λ δ₀ ε₀ ζ : ℝ}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    (hε₀ : 0 < ε₀) (hδsmall : δ₀ ≤ (ε₀ / (2 : ℝ) ^ (d + 1)) / 4) :
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let cp := fun z : EuclideanSpace ℝ (Fin d) => 4 * c ((1 / 4 : ℝ) • (z - a))
    LipschitzWith 2 cp →
    (∀ x ∈ K ∩ ball a 4, cp x ≤ 1 / 2) →
    (∀ x ∈ K ∩ ball a 4, 0 < cp x →
      regularizedDirichletEnergy hu x 8 -
        regularizedDirichletEnergy hu x (cp x / 100) ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, cp x = 0 →
      ∃ l : ℝ, Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 l) ∧
        regularizedDirichletEnergy hu x 8 - l ≤ ζ) →
    (∀ x ∈ K ∩ ball a 4, ∀ t : ℝ, cp x / 100 < t → t ≤ 4 →
      IsQuantitativelySymmetric hu k δ₀ x t ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) ε₀ x t) →
    ∀ z ∈ D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4),
      let y := a + (4 : ℝ) • z
      let κ : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ) / 999
      let q : ℝ := 4 * max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      0 < q ∧ q ≤ 1 ∧
      0 ≤ regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ∧
      regularizedDirichletEnergy hu y 2 - regularizedDirichletEnergy hu y q ≤
        ζ + (2 + 2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ * κ ∧
      ∀ r : ℝ, q < r → r ≤ 1 / 8 →
        IsQuantitativelySymmetric hu k
          (3 * (2 : ℝ) ^ d * δ₀ + κ ^ 2 *
            ((volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
              (2 : ℝ) ^ (2 - (d : ℝ)) * Λ) / 50) y (10 * r) ∧
        ¬ IsQuantitativelySymmetric hu (k + 1)
          (ε₀ / (2 : ℝ) ^ (d + 1)) y (2 * r) := by
  exact h.symmetry_pinching_on_normalized_canonical_prefix_in_ball
    D hF hsmall Pcoarse hcoarse N hN (3 / 4) (by norm_num)
    ha henergy hε₀ hδsmall

end DeGiorgi
end
