/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.SymmetryScale
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import Mathlib.Analysis.SpecificLimits.Basic

import HarmonicMaps.QuantitativeStratification.SymmetryEnergyVanishing
import HarmonicMaps.Analysis.InnerProductSpace.OrthogonalPlaneCompactness
import HarmonicMaps.Analysis.Sobolev.BlowupBounds

/-!
# Diagonal blowups with vanishing selected-plane symmetry scores

The scales rᵢ/(i+1) tend to zero even when the original good scales do not.
Every fixed rescaled ball eventually lies in the actual affine preimage source.
The selected plane at each index is unchanged. No limiting plane, compactness,
stationarity, or uniform energy assumption is included in this scale lemma.
The stationary application then selects one fixed-rank plane subsequence and
derives its local energy bounds before any tangent pair is chosen.

Source: Chow--Jiang--Naber, Chapter5 `t:main_classical_strat`, working book V110,
`l:stratification:diagonal_fixed_plane`. The local reverse inclusion is assembled
separately in `Strata`.
-/
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi

private theorem diagonal_scale_coefficient (d : ℕ) {r c R : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hR : 0 < R) :
    (r / (r / c * R)) ^ d * (1 / c ^ (d + 1)) = (R ^ d)⁻¹ / c := by
  have heq : r / (r / c * R) = c / R := by
    field_simp [hr.ne', hc.ne', hR.ne']
  rw [heq, div_pow, pow_succ]
  field_simp [hc.ne', hR.ne']

/-- A sequence of actual symmetry scores decaying as (i+1)^(-(d+1)) supplies
blowup scales tending to zero with vanishing scores on every fixed ball. The
actual pullback witnesses, source domains, and selected planes are retained. -/
theorem diagonal_compAddSmul_symmetry_decay
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hball : ∀ i, ball x (r i) ⊆ Ω)
    (P : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hscore : ∀ i, weakSymmetryEnergy hu (P i) x (r i) ≤
      1 / ((i : ℝ) + 1) ^ (d + 1)) :
    let s : ℕ → ℝ := fun i => r i / ((i : ℝ) + 1)
    let hus := fun i j => (hu j).compAddSmul x
      (div_ne_zero (hr i).ne' (by positivity : (i : ℝ) + 1 ≠ 0))
    (∀ i, 0 < s i) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ R : ℝ, 0 < R →
        (∀ᶠ i in atTop,
          ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆ (fun y => x + s i • y) ⁻¹' Ω ∧
          weakSymmetryEnergy (hus i) (P i) 0 R ≤ (R ^ d)⁻¹ / ((i : ℝ) + 1)) ∧
        Tendsto (fun i => weakSymmetryEnergy (hus i) (P i) 0 R) atTop (𝓝 0) := by
  dsimp only
  have hs (i : ℕ) : 0 < r i / ((i : ℝ) + 1) := div_pos (hr i) (by positivity)
  have hinv : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hslim : Tendsto (fun i : ℕ => r i / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hs i).le)
      (fun i => div_le_div_of_nonneg_right (hr1 i).le (by positivity)) hinv
  refine ⟨hs, hslim, ?_⟩
  intro R hR
  have hlarge : ∀ᶠ i : ℕ in atTop, R ≤ (i : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt R
    filter_upwards [eventually_ge_atTop N] with i hi
    have hNi : (N : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hbound : ∀ᶠ i : ℕ in atTop,
      ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
        (fun y => x + (r i / ((i : ℝ) + 1)) • y) ⁻¹' Ω ∧
      weakSymmetryEnergy
        (fun j => (hu j).compAddSmul x
          (div_ne_zero (hr i).ne' (by positivity : (i : ℝ) + 1 ≠ 0)))
        (P i) 0 R ≤ (R ^ d)⁻¹ / ((i : ℝ) + 1) := by
    filter_upwards [hlarge] with i hi
    have hinner : r i / ((i : ℝ) + 1) * R ≤ r i := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left hi (hr i).le
    have hsource : ball x (r i / ((i : ℝ) + 1) * R) ⊆ Ω :=
      (ball_subset_ball hinner).trans (hball i)
    constructor
    · have hp := preimage_mono (f := fun y : EuclideanSpace ℝ (Fin d) =>
        x + (r i / ((i : ℝ) + 1)) • y) hsource
      have hpre : (fun y : EuclideanSpace ℝ (Fin d) =>
          x + (r i / ((i : ℝ) + 1)) • y) ⁻¹'
          ball x (r i / ((i : ℝ) + 1) * R) = ball 0 R := by
        simpa only [smul_zero, add_zero] using preimage_add_smul_ball x 0 (hs i) R
      rw [hpre] at hp
      exact hp
    · rw [weakSymmetryEnergy_compAddSmul hu (P i) x 0 (hs i) R,
        smul_zero, add_zero]
      have hscale := weakSymmetryEnergy_le_scale_ratio hu (P i) x
        (mul_pos (hs i) hR) hinner (hball i)
      calc
        _ ≤ (r i / (r i / ((i : ℝ) + 1) * R)) ^ d *
            weakSymmetryEnergy hu (P i) x (r i) := hscale
        _ ≤ (r i / (r i / ((i : ℝ) + 1) * R)) ^ d *
            (1 / ((i : ℝ) + 1) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left (hscore i)
            (pow_nonneg (div_nonneg (hr i).le (mul_nonneg (hs i).le hR.le)) _)
        _ = _ := diagonal_scale_coefficient d (hr i) (by positivity) hR
  refine ⟨hbound, ?_⟩
  have hzero : Tendsto (fun i : ℕ => (R ^ d)⁻¹ / ((i : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using hinv.const_mul ((R ^ d)⁻¹)
  exact squeeze_zero'
    (Eventually.of_forall fun i => weakSymmetryEnergy_nonneg
      (fun j => (hu j).compAddSmul x
        (div_ne_zero (hr i).ne' (by positivity : (i : ℝ) + 1 ≠ 0))) (P i) 0 R)
    (hbound.mono fun _ hi => hi.2) hzero

end DeGiorgi

namespace DeGiorgi

/-- One fixed-rank plane subsequence has vanishing tangential energy on every
fixed blow-up ball. The needed local energy bounds follow from actual domain
stationarity at the original source scale, before any tangent pair is chosen. -/
theorem IsDomainStationary.exists_plane_subsequence_tangential_blowup_zero
    {d n q : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (hstat : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball x ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    (Ps : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hdim : ∀ i, Module.finrank ℝ (Ps i) = q)
    (hscore : ∀ R : ℝ, 0 < R → Tendsto
      (fun i => weakSymmetryEnergy (fun j => (hu j).compAddSmul x (hr i).ne')
        (Ps i) 0 R) atTop (𝓝 0)) :
    ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = q ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun i => (Ps (σ i)).starProjection) atTop (𝓝 P.starProjection) ∧
        ∀ R : ℝ, 0 < R →
          (∀ᶠ i in atTop, ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
            (fun y => x + r (σ i) • y) ⁻¹' Ω) ∧
          Tendsto (fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) R,
            weakTangentialEnergyDensity
              (fun j => (hu j).compAddSmul x (hr (σ i)).ne') P y) atTop (𝓝 0) := by
  obtain ⟨P, hPdim, σ, hσ, hP⟩ :=
    Submodule.exists_subsequence_tendsto_starProjection_of_finrank_eq Ps hdim
  refine ⟨P, hPdim, σ, hσ, hP, ?_⟩
  intro R hR
  have hrR : Tendsto (fun i => r (σ i) * R) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (hlim.comp hσ.tendsto_atTop).mul_const R
  have hsmall : ∀ᶠ i in atTop, r (σ i) * R ≤ ρ :=
    ((tendsto_order.mp hrR).2 ρ hρ).mono fun _ hi => hi.le
  have hsource : ∀ᶠ i in atTop,
      ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
        (fun y => x + r (σ i) • y) ⁻¹' Ω := by
    filter_upwards [hsmall] with i hi
    exact ball_subset_blowup_domain x hball (hr (σ i)) hi
  refine ⟨hsource, ?_⟩
  apply tendsto_integral_tangential_zero_of_local_energy_bound
    (fun i j => (hu j).compAddSmul x (hr (σ i)).ne')
    (fun i => Ps (σ i)) P hP 0 hR hsource
    (B := R ^ ((d : ℝ) - 2) * scaledDirichletEnergy hu x ρ)
  · filter_upwards [hsmall] with i hi
    exact hstat.integral_weakEnergyDensity_blowup_le
      hΩ x hρ hball (hr (σ i)) hR hi
  · exact (hscore R hR).comp hσ.tendsto_atTop

end DeGiorgi

end

open MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section
namespace DeGiorgi

/-- Arbitrarily small symmetry tolerances at some admissible scales below one
supply actual shrinking blowups with vanishing tangential energy along one
fixed plane. No tangent map or defect measure has yet been selected. -/
theorem IsDomainStationary.exists_blowup_tangential_zero_of_arbitrarily_symmetric_scales
    {d n q : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    (b : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω)
    (hgood : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      IsQuantitativelySymmetric hu q ε b t) :
    ∃ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) ∧
      ∃ P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = q ∧
        ∀ R : ℝ, 0 < R → Tendsto
          (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) R,
            weakTangentialEnergyDensity
              (fun a => (hu a).compAddSmul b (hr i).ne') P x) atTop (𝓝 0) := by
  classical
  have ht (i : ℕ) := hgood (1 / ((i : ℝ) + 1) ^ (d + 1)) (by positivity)
  choose t htpos htone hsym using ht
  choose htpos' hsource P hdim hscore using hsym
  obtain ⟨hs, hslim, hdiag⟩ := diagonal_compAddSmul_symmetry_decay
    hu b t htpos htone hsource P (fun i => (hscore i).le)
  obtain ⟨L, hL, σ, hσ, _, htan⟩ :=
    h.exists_plane_subsequence_tangential_blowup_zero hΩ b hρ hball
      (fun i => t i / ((i : ℝ) + 1)) hs hslim P hdim
      (fun R hR => (hdiag R hR).2)
  refine ⟨fun i => t (σ i) / ((σ i : ℝ) + 1), fun i => hs (σ i),
    hslim.comp hσ.tendsto_atTop, L, hL, ?_⟩
  exact fun R hR => (htan R hR).2

end DeGiorgi

end
