/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularGramCoherence
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyCenter
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyDini
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import HarmonicMaps.MeasureTheory.BallKernelExchange
import Mathlib.MeasureTheory.Measure.WithDensity
import HarmonicMaps.QuantitativeStratification.AnnularLimit
import HarmonicMaps.Geometry.Reifenberg.FiniteImageMass
import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation
import HarmonicMaps.MeasureTheory.SphericalHausdorff

import HarmonicMaps.Geometry.Reifenberg.ConstantFallback

import HarmonicMaps.MeasureTheory.LocalMass

/-!
# Actual fine Gram Dini integration

The original map and the same measure remain fixed. Joint measurability and
positive-floor pinching give the logarithmic kernel bound from an explicit
rough-growth input. The expanded spatial mass remains in the conclusion.
Working v92, Chapter9, `l:annular_decomp:integrated_energy_window`.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

private theorem measurable_regularized_energy_window
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (a : EuclideanSpace ℝ (Fin d)) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : Measurable q) (U L : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => ENNReal.ofReal
      (regularizedDirichletEnergy hu (a + (4 : ℝ) • p.1) (U * p.2) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • p.1) (max (q p.1) (L * p.2)))) := by
  have hθ := measurable_regularizedDirichletEnergy_center_radius hu
  have hcenter : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      a + (4 : ℝ) • p.1) := by fun_prop
  have hupperRadius : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      U * p.2) := by fun_prop
  have hlowerRadius : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      max (q p.1) (L * p.2)) :=
    (hq.comp measurable_fst).max (by fun_prop)
  have hupper : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      regularizedDirichletEnergy hu (a + (4 : ℝ) • p.1) (U * p.2)) :=
    hθ.comp (hcenter.prodMk hupperRadius)
  have hlower : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      regularizedDirichletEnergy hu (a + (4 : ℝ) • p.1) (max (q p.1) (L * p.2))) :=
    hθ.comp (hcenter.prodMk hlowerRadius)
  exact (hupper.sub hlower).ennreal_ofReal

/-- The same-measure kernel estimate with an actual right-limit density at
zero floors. Its positive-floor specialization preserves the existing API. -/
theorem IsDomainStationary.lintegral_gram_kernel_le_of_nonnegative_floor_rough_growth_in_unit_ball
    {d n : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ ball o 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : ∀ᵐ z ∂μ, z ∈ T)
    (hTball : T ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqmeas : Measurable q)
    (hq : ∀ z ∈ T, 0 ≤ q z ∧ q z ≤ 2)
    {ζ : ℝ} (hpinch : ∀ z ∈ T, 0 < q z →
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (q z) ≤ ζ)
    (hdensity : ∀ z ∈ T, q z = 0 → ∃ density : ℝ,
      Tendsto (regularizedDirichletEnergy hu (a + (4 : ℝ) • z))
        (𝓝[>] 0) (𝓝 density) ∧
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 - density ≤ ζ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {H A ρ : ℝ} (hH : 0 < H) (hA : 1 ≤ A) (hρ : 0 < ρ)
    (hρtop : ρ ≤ 1 / (4 * H * A)) (k : ℕ) (B : ℝ≥0)
    (hmass : ∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) :
    let ν := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
    let W := fun z r => ENNReal.ofReal
      (regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (q z) (2 * H * r / A)))
    (∫⁻ x in ball x₀ R, ∫⁻ r in Ioc 0 ρ,
      (ENNReal.ofReal r ^ k)⁻¹ * (∫⁻ z in ball x (35 * A * r), W z r ∂μ) ∂ν ∂μ) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
        (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
          μ (ball x₀ (R + 35 * A * ρ)) := by
  dsimp only
  let ν := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
  let U := 8 * H * A
  let L := 2 * H / A
  let W := fun z r => ENNReal.ofReal
    (regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (U * r) -
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (q z) (L * r)))
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLU : L < U := by
    dsimp only [L, U]
    apply (div_lt_iff₀ hA0).mpr
    have hA2 : 1 ≤ A ^ 2 := by nlinarith only [hA]
    have hh := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ 8 * H)
    nlinarith only [hH, hh]
  have hUR : U * ρ ≤ 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * H * A)).mp hρtop
    dsimp only [U]
    nlinarith only [hh]
  have hratio : U / L = 4 * A ^ 2 := by
    dsimp only [U, L]
    field_simp [hH.ne', hA0.ne']
    ring
  have hW : Measurable (Function.uncurry W) :=
    measurable_regularized_energy_window hu a hqmeas U L
  have hwindow : ∀ᵐ z ∂μ.restrict (ball x₀ (R + 35 * A * ρ)),
      (∫⁻ r in Ioc 0 ρ, W z r ∂ν) ≤
        ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ := by
    filter_upwards [ae_restrict_of_ae hT] with z hzT
    have hz0 : dist z 0 < 1 := hTball hzT
    have ha0 : dist a o < 1 := ha
    have hmove : dist (a + (4 : ℝ) • z) a = 4 * dist z 0 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, dist_zero_right]
      norm_num
    have hcenter : dist (a + (4 : ℝ) • z) o < 5 := by
      have hh := dist_triangle (a + (4 : ℝ) • z) a o
      rw [hmove] at hh
      linarith only [hh, hz0, ha0]
    have hball : ball (a + (4 : ℝ) • z) 2 ⊆ ball o 20 := by
      apply ball_subset_ball'
      linarith only [hcenter]
    have hh := h.lintegral_regularized_window_above_nonnegative_floor_le
      measurableSet_ball isBounded_ball (a + (4 : ℝ) • z) hball
      (hq z hzT).1 (hq z hzT).2 hρ hL hLU hUR (hpinch z hzT) (hdensity z hzT)
    simpa only [W, ν, hratio] using hh
  have hh := MeasureTheory.lintegral_normalized_ball_kernel_le_of_window
    μ ν hT hW x₀ R ρ (by positivity : 0 ≤ 35 * A) k B
    (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) hmass hwindow
  simpa only [W, ν, U, L, div_mul_eq_mul_div, mul_assoc] using hh


theorem IsDomainStationary.lintegral_gram_kernel_le_of_nonnegative_floor_rough_growth
    {d n : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ ball o 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : ∀ᵐ z ∂μ, z ∈ T)
    (hTball : T ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqmeas : Measurable q)
    (hq : ∀ z ∈ T, 0 ≤ q z ∧ q z ≤ 2)
    {ζ : ℝ} (hpinch : ∀ z ∈ T, 0 < q z →
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (q z) ≤ ζ)
    (hdensity : ∀ z ∈ T, q z = 0 → ∃ density : ℝ,
      Tendsto (regularizedDirichletEnergy hu (a + (4 : ℝ) • z))
        (𝓝[>] 0) (𝓝 density) ∧
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 - density ≤ ζ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {H A ρ : ℝ} (hH : 0 < H) (hA : 1 ≤ A) (hρ : 0 < ρ)
    (hρtop : ρ ≤ 1 / (4 * H * A)) (k : ℕ) (B : ℝ≥0)
    (hmass : ∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) :
    let ν := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
    let W := fun z r => ENNReal.ofReal
      (regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (q z) (2 * H * r / A)))
    (∫⁻ x in ball x₀ R, ∫⁻ r in Ioc 0 ρ,
      (ENNReal.ofReal r ^ k)⁻¹ * (∫⁻ z in ball x (35 * A * r), W z r ∂μ) ∂ν ∂μ) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
        (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
          μ (ball x₀ (R + 35 * A * ρ)) := by
  exact h.lintegral_gram_kernel_le_of_nonnegative_floor_rough_growth_in_unit_ball
    ha μ hT (hTball.trans (ball_subset_ball (by norm_num))) hqmeas hq hpinch hdensity
    x₀ R hH hA hρ hρtop k B hmass


/-- The finite-stage measure is fixed throughout all three integrations. The
same theorem applies to any SFinite measure with the displayed rough growth
and actual energy pinching; no relation to domain volume is imposed. -/
theorem IsDomainStationary.lintegral_gram_kernel_le_of_rough_growth_in_unit_ball
    {d n : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ ball o 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : ∀ᵐ z ∂μ, z ∈ T)
    (hTball : T ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqmeas : Measurable q)
    (hq : ∀ z ∈ T, 0 < q z ∧ q z ≤ 2)
    {ζ : ℝ} (hpinch : ∀ z ∈ T,
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (q z) ≤ ζ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {H A ρ : ℝ} (hH : 0 < H) (hA : 1 ≤ A) (hρ : 0 < ρ)
    (hρtop : ρ ≤ 1 / (4 * H * A)) (k : ℕ) (B : ℝ≥0)
    (hmass : ∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) :
    let ν := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
    let W := fun z r => ENNReal.ofReal
      (regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (q z) (2 * H * r / A)))
    (∫⁻ x in ball x₀ R, ∫⁻ r in Ioc 0 ρ,
      (ENNReal.ofReal r ^ k)⁻¹ * (∫⁻ z in ball x (35 * A * r), W z r ∂μ) ∂ν ∂μ) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
        (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
          μ (ball x₀ (R + 35 * A * ρ)) := by
  exact h.lintegral_gram_kernel_le_of_nonnegative_floor_rough_growth_in_unit_ball
    ha μ hT hTball hqmeas
    (fun z hz => ⟨(hq z hz).1.le, (hq z hz).2⟩)
    (fun z hz _ => hpinch z hz)
    (fun z hz hzero => False.elim ((hq z hz).1.ne' hzero))
    x₀ R hH hA hρ hρtop k B hmass


theorem IsDomainStationary.lintegral_gram_kernel_le_of_rough_growth
    {d n : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) (ball o 20)}
    (h : IsDomainStationary hu) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ ball o 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : ∀ᵐ z ∂μ, z ∈ T)
    (hTball : T ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hqmeas : Measurable q)
    (hq : ∀ z ∈ T, 0 < q z ∧ q z ≤ 2)
    {ζ : ℝ} (hpinch : ∀ z ∈ T,
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (q z) ≤ ζ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {H A ρ : ℝ} (hH : 0 < H) (hA : 1 ≤ A) (hρ : 0 < ρ)
    (hρtop : ρ ≤ 1 / (4 * H * A)) (k : ℕ) (B : ℝ≥0)
    (hmass : ∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) :
    let ν := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
    let W := fun z r => ENNReal.ofReal
      (regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (q z) (2 * H * r / A)))
    (∫⁻ x in ball x₀ R, ∫⁻ r in Ioc 0 ρ,
      (ENNReal.ofReal r ^ k)⁻¹ * (∫⁻ z in ball x (35 * A * r), W z r ∂μ) ∂ν ∂μ) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
        (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
          μ (ball x₀ (R + 35 * A * ρ)) := by
  exact h.lintegral_gram_kernel_le_of_rough_growth_in_unit_ball
    ha μ hT (hTball.trans (ball_subset_ball (by norm_num))) hqmeas hq hpinch
    x₀ R hH hA hρ hρtop k B hmass

end DeGiorgi
end

/-!
## The active canonical-prefix integral

The same actual L, hF, D and full retained Gram tuple supply pointwise
coherence. The positive cutoff interval is retained; only its majorant is
extended. Finite mass at each fixed stage is derived independently. This
does not establish uniform growth or the spatial-window induction.
Working v92, `e:annular_decomp:prefix_fine_integrated_coherence`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace MeasureTheory

private theorem setLIntegral_active_le_const_mul
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (ν : Measure ℝ)
    {S : Set X} (hS : MeasurableSet S) (c : X → ℝ) (ρ : ℝ)
    (f g : X → ℝ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hc : ∀ x ∈ S, 0 < c x)
    (hfg : ∀ x ∈ S, ∀ r ∈ Icc (c x) ρ, f x r ≤ C * g x r) :
    (∫⁻ x in S, ∫⁻ r in Icc (c x) ρ, f x r ∂ν ∂μ) ≤
      C * ∫⁻ x in S, ∫⁻ r in Ioc 0 ρ, g x r ∂ν ∂μ := by
  calc
    _ ≤ ∫⁻ x in S, C * ∫⁻ r in Ioc 0 ρ, g x r ∂ν ∂μ := by
      apply setLIntegral_mono' hS
      intro x hx
      calc
        _ ≤ ∫⁻ r in Icc (c x) ρ, C * g x r ∂ν :=
          setLIntegral_mono' measurableSet_Icc (hfg x hx)
        _ = C * ∫⁻ r in Icc (c x) ρ, g x r ∂ν := lintegral_const_mul' _ _ hC
        _ ≤ C * ∫⁻ r in Ioc 0 ρ, g x r ∂ν :=
          mul_le_mul' le_rfl (lintegral_mono_set
            (fun r hr => ⟨(hc x hx).trans_le hr.1, hr.2⟩))
    _ = _ := lintegral_const_mul' _ _ hC

end MeasureTheory

namespace DeGiorgi

/-- Only a positive radius is cancelled. The equality is valid also when
k=0 or K=0 and does not divide by an extended integral. -/
private theorem gram_fit_coefficient_normalization (k : ℕ) (K A r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal ((K * (2 * A ^ 2 * r ^ 2)) /
      ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) =
    ENNReal.ofReal ((2 * K * A ^ 2) /
      ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))) * (ENNReal.ofReal r ^ k)⁻¹ := by
  have hid : 32 * (r / A) = (32 / A) * r := by ring
  have hreal : (K * (2 * A ^ 2 * r ^ 2)) /
      ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2)) =
      ((2 * K * A ^ 2) / ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))) / r ^ k := by
    rw [hid, mul_pow, pow_add r k 2]
    calc
      _ = ((2 * K * A ^ 2) * r ^ 2) /
          (((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2) * r ^ k) * r ^ 2) := by
        congr 1 <;> ring
      _ = (2 * K * A ^ 2) /
          ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2) * r ^ k) :=
        mul_div_mul_right _ _ (pow_ne_zero 2 hr.ne')
      _ = _ := (div_div _ _ _).symm
  rw [hreal, ENNReal.ofReal_div_of_pos (pow_pos hr k),
    ENNReal.ofReal_pow hr.le, div_eq_mul_inv]

theorem exists_constants_gram_prefix_fine_local_dini_le_with_sampling_window
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      ∀ b₀ b : ℝ, b₀ ≤ 13 / 16 → b ≤ 15 / 16 → b₀ + 67 / 1000 ≤ b →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) b₀ →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * cN z ≤ 2) →
      (∀ z ∈ T, regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * cN z) ≤ ζ) →
      ∀ B : ℝ≥0,
      let ρ := min (2 * R) (1 / (4 * H * A))
      (∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
        μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (cN x) ρ,
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcoherence⟩ :=
    exists_constants_gram_prefix_coherence_sq_le_common_kernel_with_sampling_window d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα N hN b₀ b hb₀ hb hmargin
    x₀ R A ζ hR hwindow hA hAmax hfloor hpinch B hmass
  let H : ℝ := (10 : ℝ) ^ 16
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
  let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
  let μ := (Measure.sphericalHausdorffMeasure k :
    Measure (EuclideanSpace ℝ (Fin d))).restrict T
  let ν := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
  let ρ := min (2 * R) (1 / (4 * H * A))
  let Cd : ℝ := (d : ℝ) /
    (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
    (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
  let Kbar := (2 * Kfit * A ^ 2) /
    ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
  let Cstar := ENNReal.ofReal
    (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
  let W := fun z r => ENNReal.ofReal
    (regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (4 * cN z) (2 * H * r / A)))
  have hTmeas : MeasurableSet T :=
    (D.finiteImage_isClosed hF (N + 1)).measurableSet.inter measurableSet_ball
  have hfinite : μ Set.univ < ∞ := by
    change ((Measure.sphericalHausdorffMeasure k :
      Measure (EuclideanSpace ℝ (Fin d))).restrict T) Set.univ < ∞
    rw [Measure.restrict_apply_univ]
    have hsub : T ⊆ D.finiteImage hF (N + 1) ∩
        closedBall (0 : EuclideanSpace ℝ (Fin d)) b :=
      inter_subset_inter_right _ ball_subset_closedBall
    exact (measure_mono hsub).trans_lt
      (D.finiteImage_sphericalHausdorffMeasure_inter_lt_top hF (N + 1)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) b))
  let : IsFiniteMeasure μ := ⟨hfinite⟩
  have hT : ∀ᵐ z ∂μ, z ∈ T := ae_restrict_mem hTmeas
  have hcvmeas : Measurable cv :=
    (lipschitzWith_witnessRadiusEnvelope (1 / 2) (1 / H)
      (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))).continuous.measurable
  have hscale : Measurable (fun z : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • z) := by
    fun_prop
  have hcmeas : Measurable c := (hcvmeas.comp hscale).div_const 2
  have hqmeas : Measurable (fun z => 4 * cN z) :=
    measurable_const.mul (hcmeas.max measurable_const)
  have hcnpos (z : EuclideanSpace ℝ (Fin d)) : 0 < cN z :=
    (by positivity : (0 : ℝ) < 2 * (1 / 1000 : ℝ) ^ N).trans_le (le_max_right _ _)
  have hA0 : 0 < A := by linarith only [hA]
  have hρ : 0 < ρ := by dsimp only [ρ, H]; positivity
  have hρtop : ρ ≤ 1 / (4 * H * A) := min_le_right _ _
  have hCstar : Cstar ≠ ∞ := by dsimp only [Cstar]; finiteness
  have hpoint : ∀ x ∈ ball x₀ R, ∀ r ∈ Icc (cN x) ρ,
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2 ≤
        Cstar * ((ENNReal.ofReal r ^ k)⁻¹ *
          ∫⁻ z in ball x (35 * A * r), W z r ∂μ) := by
    intro x hx r hr
    have hr0 : 0 < r := (hcnpos x).trans_le hr.1
    have hAr : A * r < 1 / (2 * H) := by
      have hh := (le_div_iff₀ (by dsimp only [H]; positivity : 0 < 4 * H * A)).mp
        (hr.2.trans hρtop)
      apply (lt_div_iff₀ (by norm_num [H] : 0 < 2 * H)).mpr
      nlinarith only [hh]
    have hp := hcoherence n u o hu a P₀ g ε M hstationary ha hε
      L hback hfine hF D hreg hα N hN b₀ b hb₀ hb hmargin x r A
        (hwindow hx) hr0 hr.1 hA hAmax hAr
    change Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      cN Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) *
          (ENNReal.ofReal ((Kfit * (2 * A ^ 2 * r ^ 2)) /
            ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
              ∫⁻ z in ball x (35 * A * r), W z r ∂μ) at hp
    rw [gram_fit_coefficient_normalization k Kfit A r hr0] at hp
    simpa only [Cstar, Kbar, mul_assoc] using hp
  have hactive := MeasureTheory.setLIntegral_active_le_const_mul μ ν measurableSet_ball cN ρ
    (fun x r => Reifenberg.coherenceError
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2)
    (fun x r => (ENNReal.ofReal r ^ k)⁻¹ * ∫⁻ z in ball x (35 * A * r), W z r ∂μ)
    Cstar hCstar (fun x _hx => hcnpos x) hpoint
  have hkernel := hstationary.lintegral_gram_kernel_le_of_rough_growth_in_unit_ball ha μ hT
    (inter_subset_right.trans (ball_subset_ball (hb.trans (by norm_num)))) hqmeas
    (fun z hz => ⟨mul_pos (by norm_num) (hcnpos z), hfloor z hz⟩)
    hpinch x₀ R (by norm_num [H] : 0 < H)
    (by linarith only [hA] : 1 ≤ A) hρ hρtop k B hmass
  change (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (cN x) ρ,
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
        ∂ν ∂μ) ≤ Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
      (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
        μ (ball x₀ (R + 35 * A * ρ))
  refine hactive.trans ?_
  simpa only [W, ν, mul_assoc] using
    (mul_le_mul' (show Cstar ≤ Cstar from le_rfl) hkernel)


/-- The previous interior statement is the indicated sampling-window restriction. -/
theorem exists_constants_gram_prefix_fine_local_dini_le_interior
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 → (Δ : ℝ) ≤ 1 / 4 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 16) →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * cN z ≤ 2) →
      (∀ z ∈ T, regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * cN z) ≤ ζ) →
      ∀ B : ℝ≥0,
      let ρ := min (2 * R) (1 / (4 * H * A))
      (∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
        μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (cN x) ρ,
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_prefix_fine_local_dini_le_with_sampling_window d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg _hΔ hα N hN
  exact h n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D
    hreg hα N hN (9 / 16) (3 / 4) (by norm_num) (by norm_num) (by norm_num)

end DeGiorgi
end

noncomputable section
namespace DeGiorgi

/-- Original half-ball contract, restricted from the enlarged interior window. -/
theorem exists_constants_gram_prefix_fine_local_dini_le
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 → (Δ : ℝ) ≤ 1 / 4 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * cN z ≤ 2) →
      (∀ z ∈ T, regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * cN z) ≤ ζ) →
      ∀ B : ℝ≥0,
      let ρ := min (2 * R) (1 / (4 * H * A))
      (∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
        μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (cN x) ρ,
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_prefix_fine_local_dini_le_interior d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hΔ hα N hN
    x₀ R A ζ hR hwindow hA hAmax hfloor hpinch B hmass
  exact h n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D
    hreg hΔ hα N hN x₀ R A ζ hR
    (hwindow.trans (ball_subset_ball (by norm_num))) hA hAmax hfloor hpinch B hmass

end DeGiorgi
end

/-!
# Full local Dini integration on the same canonical Gram prefix

The local fine estimate and the constant-fallback band are combined.
The actual retained Gram tuple, normalized planes, cutoff data and finite-image
measure are unchanged. The fine integral uses the existing rough kernel growth
input and preserves the expanded spatial mass. The constant-fallback band
contributes its logarithmic coefficient times the same measure of the base ball.
No uniform growth, integrated-coherence hypothesis or finite-mass premise is added.

Correspondence: working book v95, Chapter9,
`e:annular_decomp:prefix_full_integrated_coherence`. This adds the full local upper endpoint `2R` by
composing those two results; it does not close the finite-stage mass induction.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

namespace DeGiorgi

/-- The same canonical prefix has a full local Dini bound from its actual
positive-floor pinching and explicit rough growth. The comparison constants
are fixed before the map, family, derivative budgets and stage. -/
theorem exists_constants_gram_prefix_full_local_dini_le_with_sampling_window
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      ∀ b₀ b : ℝ, b₀ ≤ 13 / 16 → b ≤ 15 / 16 → b₀ + 67 / 1000 ≤ b →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) b₀ →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * cN z ≤ 2) →
      (∀ z ∈ T, regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * cN z) ≤ ζ) →
      ∀ B : ℝ≥0,
      let ρ := min (2 * R) (1 / (4 * H * A))
      (∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
        μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (cN x) (2 * R),
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) +
          ENNReal.ofReal (16 * (Δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) * μ (ball x₀ R) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hfineLocal⟩ :=
    exists_constants_gram_prefix_fine_local_dini_le_with_sampling_window d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα N hN b₀ b hb₀ hb hmargin
    x₀ R A ζ hR hwindow hA hAmax hfloor hpinch B hmass
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right
      (Reifenberg.CutoffData.graphBound_le_two_stopping_steps M₁ M₂)
      (show 0 ≤ Δ from zero_le)).trans hreg
  have hG : (1 : ℝ≥0) ≤ Reifenberg.graphBound M₁ M₂ := by
    unfold Reifenberg.graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hΔNN : Δ ≤ 1 / 100000 := by
    have hh := mul_le_mul_of_nonneg_right hG (show 0 ≤ Δ from zero_le)
    have hΔG : Δ ≤ Reifenberg.graphBound M₁ M₂ * Δ := by
      simpa only [one_mul] using hh
    exact hΔG.trans hsmall
  have hΔreal : (Δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hΔNN
  have hΔ : (Δ : ℝ) ≤ 1 / 4 := by linarith only [hΔreal]
  let H : ℝ := (10 : ℝ) ^ 16
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
  let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
  let μ := (Measure.sphericalHausdorffMeasure k :
    Measure (EuclideanSpace ℝ (Fin d))).restrict T
  let τ : ℝ := 1 / (2 * H)
  let Pn := P₀.toAffineSubspace.map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hH : 0 < H := by norm_num [H]
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hhalf : 1 / H = 2 * τ := by
    dsimp only [τ]
    field_simp [hH.ne']
  have hconstant : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ t, τ ≤ t → t < 2 → Ln y t = Pn := by
    intro y _hy t ht _ht
    have hraw : 1 / H ≤ 2 * t := by
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    change (L ((2 : ℝ) • y) (2 * t)).map
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) = Pn
    rw [hback ((2 : ℝ) • y) (2 * t) hraw]
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hradius : R ≤ b₀ := by
    have hdiam := Metric.diam_mono hwindow isBounded_ball
    rw [Metric.diam_ball_eq x₀ hR.le,
      Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin d))
        (by
          have hx₀ := hwindow (mem_ball_self hR)
          exact (lt_of_le_of_lt dist_nonneg hx₀).le)] at hdiam
    linarith only [hdiam]
  have hRone : R ≤ 1 := hradius.trans (hb₀.trans (by norm_num))
  have hbase : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    hwindow.trans (ball_subset_ball (hb₀.trans (by norm_num)))
  have hFN := hF.max_stage_cutoff N hN
  have hcoarse := hFN.setLIntegral_sq_coherenceError_local_le_half_fine_add_log_window
    μ measurableSet_ball hbase hΔ Pn hRone hA hAmax hτ hconstant
  have hcap : τ / (2 * A) = 1 / (4 * H * A) := by
    dsimp only [τ]
    rw [div_div]
    congr 1
    ring
  rw [hcap] at hcoarse
  have hfin := hfineLocal n u o hu a P₀ g ε M hstationary ha hε
    L hback hfine hF D hreg hα N hN b₀ b hb₀ hb hmargin x₀ R A ζ hR hwindow hA hAmax
    hfloor hpinch B hmass
  exact hcoarse.trans (add_le_add hfin le_rfl)


/-- The previous interior statement is the indicated sampling-window restriction. -/
theorem exists_constants_gram_prefix_full_local_dini_le_interior
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 16) →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * cN z ≤ 2) →
      (∀ z ∈ T, regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * cN z) ≤ ζ) →
      ∀ B : ℝ≥0,
      let ρ := min (2 * R) (1 / (4 * H * A))
      (∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
        μ (ball z (35 * A * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (cN x) (2 * R),
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) +
          ENNReal.ofReal (16 * (Δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) * μ (ball x₀ R) := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_prefix_full_local_dini_le_with_sampling_window d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα N hN
  exact h n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D
    hreg hα N hN (9 / 16) (3 / 4) (by norm_num) (by norm_num) (by norm_num)

end DeGiorgi
end

/-!
# Interior margins for the same-carrier kernel window

Private geometry for the boundary-small growth estimate. These inequalities
retain a fixed family and measure;
they do not assert a mass induction or any analytic improvement.
-/

open Set Metric
noncomputable section

namespace Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- A small relative test ball leaves room for both the enlarged spatial
ball and every kernel radius, with constants independent of the stage. -/
private theorem interior_ball_kernel_window
    {x : E} {b A R ρ : ℝ}
    (hmargin : 0 < b - ‖x‖) (hA : 1 ≤ A) (hR : 0 < R)
    (hsmall : 16 * (1 + 70 * A) * R ≤ b - ‖x‖)
    (hρ : ρ ≤ 2 * R) :
    R + 35 * A * ρ ≤ (b - ‖x‖) / 16 ∧
      ∀ z ∈ ball x (R + 35 * A * ρ),
        15 * (b - ‖x‖) / 16 ≤ b - ‖z‖ ∧
        ∀ r ≤ ρ, 35 * A * r ≤ (b - ‖z‖) / 8 := by
  have hA0 : 0 ≤ A := by linarith
  have hscale := mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 35 * A)
  have htotal : R + 35 * A * ρ ≤ (b - ‖x‖) / 16 := by
    nlinarith only [hsmall, hscale]
  refine ⟨htotal, ?_⟩
  intro z hz
  have hdist := mem_ball.mp hz
  have hnorm : ‖z‖ ≤ dist z x + ‖x‖ := by
    simpa only [dist_zero_right] using dist_triangle z x 0
  have hmarginz : 15 * (b - ‖x‖) / 16 ≤ b - ‖z‖ := by
    linarith
  refine ⟨hmarginz, ?_⟩
  intro r hr
  have hrscale := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 35 * A)
  nlinarith only [hrscale, htotal, hR, hmargin, hmarginz]

end Metric
end

/-!
# Boundary-small balls supply every spatial mass in the Dini estimate

Private application of the internal-net mass extension. The SAME measure
is used in all three bounds. The supplied growth concerns actual carrier
centers at boundary-small radii; no total mass or integrated coherence bound
is assumed. These helpers will remain private in the analytic composition.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

private theorem boundary_admissible_kernel_growth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) (T : Set E) (hcarried : μ Tᶜ = 0)
    (k : ℕ) (C : ℝ≥0∞) {θ q A R ρ : ℝ} {x : E}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 1 ≤ A) (hR : 0 < R)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2 * R)
    (hsmall : 16 * (1 + 70 * A) * R ≤ q - ‖x‖)
    (hgood : ∀ y ∈ T, ‖y‖ < q → ∀ r : ℝ, 0 < r →
      r ≤ θ * (q - ‖y‖) → μ (ball y r) ≤ C * ENNReal.ofReal (r ^ k)) :
    let B := ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E) * C
    (∀ z ∈ ball x (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (35 * A * r)) ≤ B * ENNReal.ofReal (35 * A * r) ^ k) ∧
    μ (ball x (R + 35 * A * ρ)) ≤
      B * ENNReal.ofReal (1 + 70 * A) ^ k * ENNReal.ofReal R ^ k ∧
    μ (ball x R) ≤ B * ENNReal.ofReal R ^ k := by
  let B := ENNReal.ofReal ((1 + 8 / θ) ^ finrank ℝ E) * C
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hm : 0 < q - ‖x‖ :=
    (by positivity : 0 < 16 * (1 + 70 * A) * R).trans_le hsmall
  have hw := Metric.interior_ball_kernel_window hm hA hR hsmall hρ
  have htotal : 0 < R + 35 * A * ρ := by positivity
  have htotalMargin : 4 * (R + 35 * A * ρ) ≤ q - ‖x‖ := by
    linarith only [hw.1, hm]
  have hRMargin : 4 * R ≤ q - ‖x‖ := by
    have hband : 0 ≤ 35 * A * ρ := by positivity
    linarith only [htotalMargin, hband]
  have hbound (z : E) {t : ℝ} (ht : 0 < t) (htmargin : 4 * t ≤ q - ‖z‖) :
      μ (ball z t) ≤ B * ENNReal.ofReal t ^ k := by
    have hh := MeasureTheory.measure_ball_le_of_boundary_admissible_bound
      μ T hcarried k C hθ hθ1 z ht htmargin hgood
    simpa only [ENNReal.ofReal_pow ht.le] using hh
  refine ⟨?_, ?_, hbound x hR hRMargin⟩
  · intro z hz r hr
    have hzr := (hw.2 z hz).2 r hr.2
    have hr0 : 0 < r := hr.1
    have hkernel : 0 < 35 * A * r := by positivity
    have hzm : 0 < q - ‖z‖ := by
      have hlarge := (hw.2 z hz).1
      linarith only [hlarge, hm]
    exact hbound z hkernel (by linarith only [hzr, hzm])
  · have hrplus : R + 35 * A * ρ ≤ (1 + 70 * A) * R := by
      have hs := mul_le_mul_of_nonneg_left hρ
        (by positivity : 0 ≤ 35 * A)
      nlinarith only [hs]
    calc
      _ ≤ B * ENNReal.ofReal (R + 35 * A * ρ) ^ k :=
        hbound x htotal htotalMargin
      _ ≤ B * ENNReal.ofReal ((1 + 70 * A) * R) ^ k :=
        mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hrplus) k)
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 70 * A), mul_pow]
        exact (mul_assoc _ _ _).symm

private theorem restrict_carrier_ball_eq_of_ball_subset
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (S U V : Set E)
    (hV : MeasurableSet V) (hVU : V ⊆ U) :
    (μ.restrict (S ∩ U)).restrict V = μ.restrict (S ∩ V) := by
  rw [Measure.restrict_restrict hV]
  congr 1
  ext y
  constructor
  · rintro ⟨hyV, hyS, _hyU⟩
    exact ⟨hyS, hyV⟩
  · rintro ⟨hyS, hyV⟩
    exact ⟨hyV, hyS, hVU hyV⟩

end DeGiorgi
end

/-!
# Boundary-small growth gives the full local Gram-prefix Dini coefficient

Source: working revision2026-10-26-v98, Chapter9,
`e:annular_decomp:gram_restoration_polynomial`.

The comparison constants precede the map and family. One actual finite image
Sigma=finiteImage(N+1) and its spherical measure restricted to Sigma intersect
B(0,3/4) are retained. Boundary-small rough growth on Sigma supplies all kernel,
expanded-ball and base-ball masses. The restriction to the final test ball is
derived, so the conclusion uses the literal spherical integral on Sigma
intersected with that ball. No total or uniform mass bound is assumed.

The natural actual prefix pinching input is zeta+Lloss*Delta. Its eventual
joint-construction application has Lloss=(2+2*2^(1-d))*Lambda*graphBound/999;
that application is separate. The actual stopping budget gives Delta<=1.
Thus Cstar(Delta) is bounded by its explicit error-independent real majorant;
the resulting real P,Q are nonnegative and fixed before Delta,zeta. This does
not perform scalar budget selection or restore a mass coefficient. Rank zero
is allowed.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

/-- Boundary-admissible rough growth on the SAME actual prefix yields its full
local Dini estimate with an explicit polynomial in the two error inputs. -/
theorem exists_constants_gram_prefix_local_dini_le_of_boundary_growth_with_sampling_window
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      ∀ b₀ b : ℝ, b₀ ≤ 13 / 16 → b ≤ 15 / 16 → b₀ + 67 / 1000 ≤ b →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A q θ ζ Lloss : ℝ)
        (Crough : ℝ≥0),
      0 < R → 10 ≤ A → A ≤ (10 : ℝ) ^ 13 → q ≤ b₀ →
      0 < θ → θ ≤ 1 → 16 * (1 + 70 * A) * R ≤ q - ‖x₀‖ →
      0 ≤ ζ → 0 ≤ Lloss →
      (∀ z ∈ T, 4 * cN z ≤ 2) →
      (∀ z ∈ T, regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * cN z) ≤
          ζ + Lloss * (Δ : ℝ)) →
      (∀ y ∈ D.finiteImage hF (N + 1), ‖y‖ < q → ∀ t : ℝ, 0 < t →
        t ≤ θ * (q - ‖y‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF (N + 1) ∩ ball y t) ≤
              (Crough : ℝ≥0∞) * ENNReal.ofReal (t ^ k)) →
      let Bhat : ℝ := ((1 + 8 / θ) ^ d) * (Crough : ℝ)
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar₀ : ℝ := max (4 * C ^ 2 * A ^ 2) (16 / ε₀ ^ 2) * Kbar
      let Pcoef : ℝ := Cstar₀ * Bhat ^ 2 * (35 * A) ^ k *
        (1 + 70 * A) ^ k * (2 * Real.log (4 * A ^ 2))
      let Qcoef : ℝ := (16 * Real.log (2 * A ^ 2)) * Bhat
      0 ≤ Pcoef ∧ 0 ≤ Qcoef ∧
      (∫⁻ x in D.finiteImage hF (N + 1) ∩ ball x₀ R,
        ∫⁻ r in Icc (cN x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))
          ∂(Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (Pcoef * ζ + Pcoef * Lloss * (Δ : ℝ) + Qcoef * (Δ : ℝ) ^ 2) *
          ENNReal.ofReal R ^ k := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hfull⟩ :=
    exists_constants_gram_prefix_full_local_dini_le_with_sampling_window d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα N hN b₀ b hb₀ hb hsampling
    x₀ R A q θ ζ Lloss Crough hR hA hAmax hq hθ hθ1 hmargin hζ hLloss
    hfloor hpinch hrough
  let H : ℝ := (10 : ℝ) ^ 16
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
  let Sigma := D.finiteImage hF (N + 1)
  let T := Sigma ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
  let μ := (Measure.sphericalHausdorffMeasure k :
    Measure (EuclideanSpace ℝ (Fin d))).restrict T
  let ρ := min (2 * R) (1 / (4 * H * A))
  let Bhat : ℝ := ((1 + 8 / θ) ^ d) * (Crough : ℝ)
  let Cd : ℝ := (d : ℝ) /
    (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
    (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
  let Kbar := (2 * Kfit * A ^ 2) /
    ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
  let Cstar := ENNReal.ofReal
    (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
  let Cstar₀ : ℝ := max (4 * C ^ 2 * A ^ 2) (16 / ε₀ ^ 2) * Kbar
  let Pcoef : ℝ := Cstar₀ * Bhat ^ 2 * (35 * A) ^ k *
    (1 + 70 * A) ^ k * (2 * Real.log (4 * A ^ 2))
  let Qcoef : ℝ := (16 * Real.log (2 * A ^ 2)) * Bhat
  let B : ℝ≥0 := Real.toNNReal Bhat
  have hA1 : 1 ≤ A := (by norm_num : (1 : ℝ) ≤ 10).trans hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hApos : 0 < A := zero_lt_one.trans_le hA1
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ, H]; positivity
  have hρ : ρ ≤ 2 * R := min_le_left _ _
  have hwindow : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) b₀ := by
    have hfactor : 1 ≤ 16 * (1 + 70 * A) := by linarith only [hA]
    have hRm : R ≤ q - ‖x₀‖ :=
      (by nlinarith only [hfactor, hR] : R ≤ 16 * (1 + 70 * A) * R).trans hmargin
    intro y hy
    have hyn : ‖y‖ ≤ dist y x₀ + ‖x₀‖ := by
      simpa only [dist_zero_right] using dist_triangle y x₀ 0
    have hyd : dist y x₀ < R := hy
    rw [mem_ball, dist_zero_right]
    linarith only [hyn, hyd, hRm, hq]
  have hbase : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) b :=
    hwindow.trans (ball_subset_ball (by linarith only [hsampling]))
  have hTmeas : MeasurableSet T :=
    (D.finiteImage_isClosed hF (N + 1)).measurableSet.inter measurableSet_ball
  have hcarried : μ Tᶜ = 0 := by
    change (Measure.sphericalHausdorffMeasure k :
      Measure (EuclideanSpace ℝ (Fin d))).restrict T Tᶜ = 0
    rw [Measure.restrict_apply hTmeas.compl, compl_inter_self, measure_empty]
  have hgood : ∀ y ∈ T, ‖y‖ < q → ∀ t : ℝ, 0 < t →
      t ≤ θ * (q - ‖y‖) → μ (ball y t) ≤
        (Crough : ℝ≥0∞) * ENNReal.ofReal (t ^ k) := by
    intro y hy hyq t ht htm
    calc
      μ (ball y t) ≤ (Measure.sphericalHausdorffMeasure k :
          Measure (EuclideanSpace ℝ (Fin d))) (Sigma ∩ ball y t) := by
        rw [Measure.restrict_apply measurableSet_ball]
        apply measure_mono
        rintro z ⟨hzt, hzSigma, _hzunit⟩
        exact ⟨hzSigma, hzt⟩
      _ ≤ _ := hrough y hy.1 hyq t ht htm
  have hBhat0 : 0 ≤ Bhat := by dsimp only [Bhat]; positivity
  have hBhat : (B : ℝ≥0∞) =
      ENNReal.ofReal ((1 + 8 / θ) ^ d) * (Crough : ℝ≥0∞) := by
    change ENNReal.ofReal Bhat = _
    dsimp only [Bhat]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + 8 / θ) ^ d),
      ENNReal.ofReal_coe_nnreal]
  have hgrowth := boundary_admissible_kernel_growth μ T hcarried k
    (Crough : ℝ≥0∞) hθ hθ1 hA1 hR hρ0 hρ hmargin hgood
  have hgrowth' : (∀ z ∈ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (35 * A * r)) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k) ∧
    μ (ball x₀ (R + 35 * A * ρ)) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (1 + 70 * A) ^ k * ENNReal.ofReal R ^ k ∧
    μ (ball x₀ R) ≤ (B : ℝ≥0∞) * ENNReal.ofReal R ^ k := by
    simpa only [finrank_euclideanSpace_fin, ← hBhat] using hgrowth
  have hmass : ∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (35 * A * r)) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * r) ^ k := by
    intro z hz r hr
    exact hgrowth'.1 z hz.2 r hr
  have hJ := hfull n u o hu a P₀ g ε M hstationary ha hε
    L hback hfine hF D hreg hα N hN b₀ b hb₀ hb hsampling x₀ R A (ζ + Lloss * (Δ : ℝ))
    hR hwindow hA hAmax hfloor hpinch B hmass
  change (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (cN x) (2 * R),
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
        ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
    Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
      (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) *
        ENNReal.ofReal (ζ + Lloss * (Δ : ℝ))) * μ (ball x₀ (R + 35 * A * ρ)) +
      ENNReal.ofReal (16 * (Δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) * μ (ball x₀ R) at hJ
  have hmeasure : μ.restrict (ball x₀ R) =
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (Sigma ∩ ball x₀ R) :=
    restrict_carrier_ball_eq_of_ball_subset _ Sigma _ _ measurableSet_ball hbase
  have hlog4 : 0 ≤ 2 * Real.log (4 * A ^ 2) := by
    have harg : 1 ≤ 4 * A ^ 2 := by nlinarith only [hA1]
    exact mul_nonneg (by norm_num) (Real.log_nonneg harg)
  have hlog : 0 ≤ 16 * Real.log (2 * A ^ 2) := by
    have harg : 1 ≤ 2 * A ^ 2 := by nlinarith only [hA1]
    exact mul_nonneg (by norm_num) (Real.log_nonneg harg)
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right
      (Reifenberg.CutoffData.graphBound_le_two_stopping_steps M₁ M₂)
      (show 0 ≤ Δ from zero_le)).trans hreg
  have hG : (1 : ℝ≥0) ≤ Reifenberg.graphBound M₁ M₂ := by
    unfold Reifenberg.graphBound
    calc
      1 ≤ (256000 : ℝ≥0) + 2 * 128 := by norm_num
      _ ≤ _ := le_add_of_nonneg_right zero_le
  have hΔNN : Δ ≤ 1 / 100000 := by
    have hh := mul_le_mul_of_nonneg_right hG (show 0 ≤ Δ from zero_le)
    have hΔG : Δ ≤ Reifenberg.graphBound M₁ M₂ * Δ := by
      simpa only [one_mul] using hh
    exact hΔG.trans hsmall
  have hΔsmall : (Δ : ℝ) ≤ 1 / 100000 := by exact_mod_cast hΔNN
  have hΔ1 : (Δ : ℝ) ≤ 1 := hΔsmall.trans (by norm_num)
  have hKfit : 0 ≤ Kfit := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hden : 0 < (3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (3 : ℝ) < 4) (neg_neg_of_pos hd'))
    dsimp only [Kfit, Cd]
    positivity
  have hKbar : 0 ≤ Kbar := by dsimp only [Kbar]; positivity
  have hmax : 0 ≤ max (4 * C ^ 2 * A ^ 2) (16 / ε₀ ^ 2) :=
    (by positivity : 0 ≤ 4 * C ^ 2 * A ^ 2).trans (le_max_left _ _)
  have hCstar₀ : 0 ≤ Cstar₀ := mul_nonneg hmax hKbar
  have hPcoef : 0 ≤ Pcoef := by dsimp only [Pcoef]; positivity
  have hQcoef : 0 ≤ Qcoef := mul_nonneg hlog hBhat0
  have hCstar : Cstar ≤ ENNReal.ofReal Cstar₀ := by
    have hterm : 16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2 ≤ 16 / ε₀ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg ε₀)
      nlinarith only [hΔ1, Δ.coe_nonneg]
    dsimp only [Cstar, Cstar₀]
    rw [ENNReal.ofReal_mul hmax]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (max_le_max le_rfl hterm)) le_rfl
  have hPcast : ENNReal.ofReal Pcoef =
      ENNReal.ofReal Cstar₀ * (B : ℝ≥0∞) ^ 2 * ENNReal.ofReal (35 * A) ^ k *
        ENNReal.ofReal (1 + 70 * A) ^ k * ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) := by
    dsimp only [Pcoef]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCstar₀,
      ENNReal.ofReal_pow hBhat0,
      ENNReal.ofReal_pow (by positivity : 0 ≤ 35 * A),
      ENNReal.ofReal_pow (by positivity : 0 ≤ 1 + 70 * A)]
    rfl
  have hQcast : ENNReal.ofReal Qcoef =
      ENNReal.ofReal (16 * Real.log (2 * A ^ 2)) * (B : ℝ≥0∞) := by
    exact ENNReal.ofReal_mul hlog
  have herror : ENNReal.ofReal (ζ + Lloss * (Δ : ℝ)) =
      ENNReal.ofReal ζ + ENNReal.ofReal Lloss * ENNReal.ofReal (Δ : ℝ) := by
    rw [ENNReal.ofReal_add hζ (mul_nonneg hLloss Δ.coe_nonneg),
      ENNReal.ofReal_mul hLloss]
  have hcoarse : ENNReal.ofReal (16 * (Δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) =
      ENNReal.ofReal (16 * Real.log (2 * A ^ 2)) * ENNReal.ofReal (Δ : ℝ) ^ 2 := by
    rw [show 16 * (Δ : ℝ) ^ 2 * Real.log (2 * A ^ 2) =
      (16 * Real.log (2 * A ^ 2)) * (Δ : ℝ) ^ 2 by ring,
      ENNReal.ofReal_mul hlog, ENNReal.ofReal_pow Δ.coe_nonneg]
  have hpoly : ENNReal.ofReal
      (Pcoef * ζ + Pcoef * Lloss * (Δ : ℝ) + Qcoef * (Δ : ℝ) ^ 2) =
      ENNReal.ofReal Pcoef * ENNReal.ofReal ζ +
        ENNReal.ofReal Pcoef * ENNReal.ofReal Lloss * ENNReal.ofReal (Δ : ℝ) +
        ENNReal.ofReal Qcoef * ENNReal.ofReal (Δ : ℝ) ^ 2 := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hPcoef,
      ENNReal.ofReal_mul (mul_nonneg hPcoef hLloss), ENNReal.ofReal_mul hPcoef,
      ENNReal.ofReal_mul hQcoef, ENNReal.ofReal_pow Δ.coe_nonneg]
  refine ⟨hPcoef, hQcoef, ?_⟩
  rw [← hmeasure]
  calc
    _ ≤ Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
        (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) *
          ENNReal.ofReal (ζ + Lloss * (Δ : ℝ))) * μ (ball x₀ (R + 35 * A * ρ)) +
        ENNReal.ofReal (16 * (Δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) * μ (ball x₀ R) := hJ
    _ ≤ ENNReal.ofReal Cstar₀ * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
        (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) *
          ENNReal.ofReal (ζ + Lloss * (Δ : ℝ))) *
            ((B : ℝ≥0∞) * ENNReal.ofReal (1 + 70 * A) ^ k * ENNReal.ofReal R ^ k) +
        ENNReal.ofReal (16 * (Δ : ℝ) ^ 2 * Real.log (2 * A ^ 2)) *
          ((B : ℝ≥0∞) * ENNReal.ofReal R ^ k) := by
      apply add_le_add
      · exact mul_le_mul'
          (mul_le_mul' (mul_le_mul' (mul_le_mul' hCstar le_rfl) le_rfl) le_rfl)
          hgrowth'.2.1
      · exact mul_le_mul' le_rfl hgrowth'.2.2
    _ = _ := by
      rw [herror, hcoarse, hpoly, hPcast, hQcast]
      ring


/-- Original boundary-growth contract, with its original restricted measure. -/
theorem exists_constants_gram_prefix_local_dini_le_of_boundary_growth
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let T := D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A q θ ζ Lloss : ℝ)
        (Crough : ℝ≥0),
      0 < R → 10 ≤ A → A ≤ (10 : ℝ) ^ 13 → q ≤ 9 / 16 →
      0 < θ → θ ≤ 1 → 16 * (1 + 70 * A) * R ≤ q - ‖x₀‖ →
      0 ≤ ζ → 0 ≤ Lloss →
      (∀ z ∈ T, 4 * cN z ≤ 2) →
      (∀ z ∈ T, regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * cN z) ≤
          ζ + Lloss * (Δ : ℝ)) →
      (∀ y ∈ D.finiteImage hF (N + 1), ‖y‖ < q → ∀ t : ℝ, 0 < t →
        t ≤ θ * (q - ‖y‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF (N + 1) ∩ ball y t) ≤
              (Crough : ℝ≥0∞) * ENNReal.ofReal (t ^ k)) →
      let Bhat : ℝ := ((1 + 8 / θ) ^ d) * (Crough : ℝ)
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar₀ : ℝ := max (4 * C ^ 2 * A ^ 2) (16 / ε₀ ^ 2) * Kbar
      let Pcoef : ℝ := Cstar₀ * Bhat ^ 2 * (35 * A) ^ k *
        (1 + 70 * A) ^ k * (2 * Real.log (4 * A ^ 2))
      let Qcoef : ℝ := (16 * Real.log (2 * A ^ 2)) * Bhat
      0 ≤ Pcoef ∧ 0 ≤ Qcoef ∧
      (∫⁻ x in D.finiteImage hF (N + 1) ∩ ball x₀ R,
        ∫⁻ r in Icc (cN x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))
          ∂(Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (Pcoef * ζ + Pcoef * Lloss * (Δ : ℝ) + Qcoef * (Δ : ℝ) ^ 2) *
          ENNReal.ofReal R ^ k := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_prefix_local_dini_le_of_boundary_growth_with_sampling_window d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα N hN
  exact h n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D
    hreg hα N hN (9 / 16) (3 / 4) (by norm_num) (by norm_num) (by norm_num)

end DeGiorgi
end


/-!
## Dini integration on the actual limit, including zero floors
-/

noncomputable section

namespace MeasureTheory

/-- Removing the left endpoint is harmless for the actual inverse-radius
measure, including at zero. This leaf also handles empty active intervals. -/
private theorem setLIntegral_nonnegative_active_le_const_mul
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (ν : Measure ℝ)
    [NullSingletonClass ν] {S : Set X} (hS : MeasurableSet S)
    (c : X → ℝ) (ρ : ℝ) (f g : X → ℝ → ℝ≥0∞)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hc : ∀ x ∈ S, 0 ≤ c x)
    (hfg : ∀ x ∈ S, ∀ r ∈ Ioc (c x) ρ, f x r ≤ C * g x r) :
    (∫⁻ x in S, ∫⁻ r in Icc (c x) ρ, f x r ∂ν ∂μ) ≤
      C * ∫⁻ x in S, ∫⁻ r in Ioc 0 ρ, g x r ∂ν ∂μ := by
  calc
    _ ≤ ∫⁻ x in S, C * ∫⁻ r in Ioc 0 ρ, g x r ∂ν ∂μ := by
      apply setLIntegral_mono' hS
      intro x hx
      calc
        _ = ∫⁻ r in Ioc (c x) ρ, f x r ∂ν :=
          setLIntegral_congr Ioc_ae_eq_Icc.symm
        _ ≤ ∫⁻ r in Ioc (c x) ρ, C * g x r ∂ν :=
          setLIntegral_mono' measurableSet_Ioc (hfg x hx)
        _ = C * ∫⁻ r in Ioc (c x) ρ, g x r ∂ν := lintegral_const_mul' _ _ hC
        _ ≤ C * ∫⁻ r in Ioc 0 ρ, g x r ∂ν :=
          mul_le_mul' le_rfl (lintegral_mono_set
            (fun r hr => ⟨(hc x hx).trans_lt hr.1, hr.2⟩))
    _ = _ := lintegral_const_mul' _ _ hC

/-- Growth at actual carrier centers controls an arbitrary-center ball by
moving once to a point of the SAME restricted carrier. -/
private theorem restrict_ball_le_doubled_of_carrier_ball_bound
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (σ : Measure E) (T : Set E) (k : ℕ) (U : ℝ≥0)
    {r₀ : ℝ}
    (hupper : ∀ z ∈ T, ∀ t : ℝ, 0 < t → t ≤ r₀ →
      (σ.restrict T) (ball z t) ≤ (U : ℝ≥0∞) * ENNReal.ofReal t ^ k)
    (x : E) {t : ℝ} (ht : 0 < t) (htop : 2 * t ≤ r₀) :
    (σ.restrict T) (ball x t) ≤ (U : ℝ≥0∞) * ENNReal.ofReal (2 * t) ^ k := by
  classical
  by_cases hnonempty : (T ∩ ball x t).Nonempty
  · obtain ⟨z, hzT, hzx⟩ := hnonempty
    have hsub : ball x t ∩ T ⊆ ball z (2 * t) ∩ T := by
      intro w hw
      refine ⟨?_, hw.2⟩
      have hwx : dist w x < t := hw.1
      have hzx' : dist z x < t := hzx
      have htri := dist_triangle w x z
      rw [dist_comm x z] at htri
      change dist w z < 2 * t
      linarith only [hwx, hzx', htri]
    calc
      _ ≤ (σ.restrict T) (ball z (2 * t)) := by
        rw [Measure.restrict_apply measurableSet_ball,
          Measure.restrict_apply measurableSet_ball]
        exact measure_mono hsub
      _ ≤ _ := hupper z hzT (2 * t) (by positivity) htop
  · have hempty : ball x t ∩ T = ∅ := by
      rw [inter_comm]
      exact Set.not_nonempty_iff_eq_empty.mp hnonempty
    rw [Measure.restrict_apply measurableSet_ball, hempty, measure_empty]
    exact zero_le

end MeasureTheory

namespace IsReifenbergSubspaceFamily

/-- Integrating the existing flexible coarse bound at any positive fine cap.
The local radius is at most one; the cutoff may exceed either endpoint. -/
private theorem setLIntegral_local_coherence_le_cutoff_add_log_window
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {k : ℕ} {δ : ℝ≥0} {c : E → ℝ}
    {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k δ c L)
    (μ : Measure E) {S : Set E} (hS : MeasurableSet S)
    (hSball : S ⊆ ball (0 : E) 1) (hδ : (δ : ℝ) ≤ 1 / 4)
    (P : AffineSubspace ℝ E) {R A τ ρ : ℝ}
    (hR : R ≤ 1) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hρ : 0 < ρ) (hρtop : ρ ≤ A * τ)
    (hconstant : ∀ y ∈ ball (0 : E) 1, ∀ s, τ ≤ s → s < 2 → L y s = P) :
    (∫⁻ x in S, ∫⁻ r in Icc (c x) (2 * R),
      Reifenberg.coherenceError (ball 0 1) c L x r A ^ 2
        ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
      (∫⁻ x in S, ∫⁻ r in Icc (c x) ρ,
        Reifenberg.coherenceError (ball 0 1) c L x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) +
        ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log ((A * τ) / ρ)) * μ S := by
  calc
    _ ≤ ∫⁻ x in S,
        (∫⁻ r in Icc (c x) ρ,
          Reifenberg.coherenceError (ball 0 1) c L x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹))) +
          ENNReal.ofReal (16 * (δ : ℝ) ^ 2 * Real.log ((A * τ) / ρ)) ∂μ := by
      apply setLIntegral_mono' hS
      intro x hx
      calc
        _ ≤ ∫⁻ r in Icc (c x) 2,
            Reifenberg.coherenceError (ball 0 1) c L x r A ^ 2
              ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) :=
          lintegral_mono_set (fun r hr => ⟨hr.1, hr.2.trans (by linarith only [hR])⟩)
        _ ≤ _ := hF.lintegral_sq_coherenceError_le_cutoff_add_log_window
          hδ P (hSball hx) hA hAmax hρ hρtop hconstant
    _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]

end IsReifenbergSubspaceFamily

namespace DeGiorgi

/-- Fine and full local Dini bounds on the same actual carrier restricted to B_b.
The base balls lie in B_b₀ and the fixed collar contains every fine sampling halo.
The stopping budget controls the error; local growth implies finite total mass. -/
theorem exists_constants_gram_actual_limit_local_dini_le_outer
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (b₀ b : ℝ), 0 < b₀ → b₀ ≤ 13 / 16 → b ≤ 15 / 16 →
      b₀ + 35 / (4 * H) ≤ b →
      let T := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (U : ℝ≥0) (r₀ : ℝ), 0 < r₀ →
      (∀ z ∈ T, ∀ t : ℝ, 0 < t → t ≤ r₀ →
        μ (ball z t) ≤ (U : ℝ≥0∞) * ENNReal.ofReal t ^ k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) b₀ →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * c z ≤ 2) →
      (∀ z ∈ T, 0 < c z → regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * c z) ≤ ζ) →
      (∀ z ∈ T, c z = 0 → ∃ density : ℝ,
        Tendsto (regularizedDirichletEnergy hu (a + (4 : ℝ) • z))
          (𝓝[>] 0) (𝓝 density) ∧
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 - density ≤ ζ) →
      let B : ℝ≥0 := U * 2 ^ k
      let ρ := min (2 * R) (min (1 / (4 * H * A)) (r₀ / (70 * A)))
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      ((∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) ρ,
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ))) ∧
      ((∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) +
        ENNReal.ofReal
          (16 * (Δ : ℝ) ^ 2 * Real.log ((A / (2 * H)) / ρ)) * μ (ball x₀ R)) ∧
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) < ∞ := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcoherence⟩ :=
    exists_constants_gram_actual_limit_coherence_sq_le_common_kernel_outer
      d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα b₀ b hb₀ hb₀max hb hcollar U r₀ hr₀ hupper
    x₀ R A ζ hR hwindow hA hAmax hfloor hpinch hdensity
  let H : ℝ := (10 : ℝ) ^ 16
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let T := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
  let μ := (Measure.sphericalHausdorffMeasure k :
    Measure (EuclideanSpace ℝ (Fin d))).restrict T
  let ν := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
  let B : ℝ≥0 := U * 2 ^ k
  let ρ := min (2 * R) (min (1 / (4 * H * A)) (r₀ / (70 * A)))
  let Cd : ℝ := (d : ℝ) /
    (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
    (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
  let Kbar := (2 * Kfit * A ^ 2) /
    ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
  let Cstar := ENNReal.ofReal
    (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
  let W := fun z r => ENNReal.ofReal
    (regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (4 * c z) (2 * H * r / A)))
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (Reifenberg.CutoffData.graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ Δ from zero_le)).trans hreg
  have hΔ : (Δ : ℝ) ≤ 1 / 4 := by
    have hs : (Δ : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast Reifenberg.le_of_graphBound_mul_le hsmall
    exact hs.trans (by norm_num)
  have hTmeas : MeasurableSet T :=
    (D.limitMap_isClosedEmbedding hF hsmall).isClosed_range.measurableSet.inter measurableSet_ball
  have hmassTotal := MeasureTheory.measure_inter_ball_le_of_internal_ball_bound
    μ T (0 : EuclideanSpace ℝ (Fin d)) (show (0 : ℝ) ≤ b from by
      have hnonneg : 0 ≤ 35 / (4 * H) := by dsimp only [H]; positivity
      linarith only [hb₀, hcollar, hnonneg])
    hr₀ ((U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k)
    (fun z hz => hupper z hz.1 r₀ hr₀ le_rfl)
  have hTcap : T ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b = T :=
    inter_eq_left.mpr inter_subset_right
  rw [hTcap] at hmassTotal
  have hμT : μ T = μ univ := by
    dsimp only [μ]
    rw [Measure.restrict_apply hTmeas, inter_self, Measure.restrict_apply_univ]
  let : IsFiniteMeasure μ := ⟨by
    rw [← hμT]
    exact hmassTotal.trans_lt (by finiteness)⟩
  have hT : ∀ᵐ z ∂μ, z ∈ T := ae_restrict_mem hTmeas
  have hcvmeas : Measurable cv :=
    (lipschitzWith_witnessRadiusEnvelope (1 / 2) (1 / H)
      (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
      (P₀ : Set (EuclideanSpace ℝ (Fin d)))).continuous.measurable
  have hscale : Measurable (fun z : EuclideanSpace ℝ (Fin d) => (2 : ℝ) • z) := by
    fun_prop
  have hcmeas : Measurable c := (hcvmeas.comp hscale).div_const 2
  have hqmeas : Measurable (fun z => 4 * c z) :=
    measurable_const.mul hcmeas
  have hc0 (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ c z := by
    exact div_nonneg (witnessRadiusEnvelope_nonneg _ _ _ _ _) (by norm_num)
  have hA0 : 0 < A := by linarith only [hA]
  have hρ : 0 < ρ := by dsimp only [ρ, H]; positivity
  have hρtop : ρ ≤ 1 / (4 * H * A) := (min_le_right _ _).trans (min_le_left _ _)
  have hρmass : ρ ≤ r₀ / (70 * A) := (min_le_right _ _).trans (min_le_right _ _)
  have hmass : ∀ z ∈ T ∩ ball x₀ (R + 35 * A * ρ), ∀ t ∈ Ioc 0 ρ,
      μ (ball z (35 * A * t)) ≤
        (B : ℝ≥0∞) * ENNReal.ofReal (35 * A * t) ^ k := by
    intro z _hz t ht
    have hcap : 2 * (35 * A * t) ≤ r₀ := by
      have hh := (le_div_iff₀ (by positivity : 0 < 70 * A)).mp (ht.2.trans hρmass)
      nlinarith only [hh]
    have hh := MeasureTheory.restrict_ball_le_doubled_of_carrier_ball_bound
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
      T k U hupper z (mul_pos (mul_pos (by norm_num) hA0) ht.1) hcap
    change μ (ball z (35 * A * t)) ≤ _ at hh
    calc
      _ ≤ (U : ℝ≥0∞) * ENNReal.ofReal (2 * (35 * A * t)) ^ k := hh
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
        dsimp only [B]
        norm_num only [ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_pow,
          ENNReal.coe_ofNat]
        ac_rfl
  have hCstar : Cstar ≠ ∞ := by dsimp only [Cstar]; finiteness
  have hpoint : ∀ x ∈ ball x₀ R, ∀ r ∈ Ioc (c x) ρ,
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2 ≤
        Cstar * ((ENNReal.ofReal r ^ k)⁻¹ *
          ∫⁻ z in ball x (35 * A * r), W z r ∂μ) := by
    intro x hx r hr
    have hr0 : 0 < r := (hc0 x).trans_lt hr.1
    have hArbound : A * r ≤ 1 / (4 * H) := by
      have hh := (le_div_iff₀ (by dsimp only [H]; positivity : 0 < 4 * H * A)).mp
        (hr.2.trans hρtop)
      apply (le_div_iff₀ (by norm_num [H] : 0 < 4 * H)).mpr
      nlinarith only [hh]
    have hAr : A * r < 1 / (2 * H) :=
      hArbound.trans_lt (by norm_num [H])
    have hx0 : dist x 0 < b₀ := hwindow hx
    have hmargin : dist x 0 + 35 * A * r ≤ b := by
      calc
        _ = dist x 0 + 35 * (A * r) := by ring
        _ ≤ b₀ + 35 * (1 / (4 * H)) :=
          add_le_add hx0.le (mul_le_mul_of_nonneg_left hArbound (by norm_num))
        _ = b₀ + 35 / (4 * H) := by ring
        _ ≤ b := hcollar
    have hp := hcoherence n u o hu a P₀ g ε M hstationary ha hε
      L hfine hF D hreg hα b hb x r A
        (ball_subset_ball hb₀max (hwindow hx)) hr0 hr.1.le hA hAmax hAr hmargin
    change Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      c Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) *
          (ENNReal.ofReal ((Kfit * (2 * A ^ 2 * r ^ 2)) /
            ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
              ∫⁻ z in ball x (35 * A * r), W z r ∂μ) at hp
    rw [gram_fit_coefficient_normalization k Kfit A r hr0] at hp
    simpa only [Cstar, Kbar, mul_assoc] using hp
  have hactive := MeasureTheory.setLIntegral_nonnegative_active_le_const_mul
    μ ν measurableSet_ball c ρ
    (fun x r => Reifenberg.coherenceError
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2)
    (fun x r => (ENNReal.ofReal r ^ k)⁻¹ * ∫⁻ z in ball x (35 * A * r), W z r ∂μ)
    Cstar hCstar (fun x _hx => hc0 x) hpoint
  have hkernel :=
    hstationary.lintegral_gram_kernel_le_of_nonnegative_floor_rough_growth_in_unit_ball
    ha μ hT
    (inter_subset_right.trans (ball_subset_ball (hb.trans (by norm_num)))) hqmeas
    (fun z hz => ⟨mul_nonneg (by norm_num) (hc0 z), hfloor z hz⟩)
    (fun z hz hq => hpinch z hz (by change 0 < c z; linarith only [hq]))
    (fun z hz hq => hdensity z hz (by change c z = 0; linarith only [hq]))
    x₀ R (by norm_num [H] : 0 < H)
    (by linarith only [hA] : 1 ≤ A) hρ hρtop k B hmass
  have hfineBound : (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) ρ,
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
        ∂ν ∂μ) ≤ Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
      (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
        μ (ball x₀ (R + 35 * A * ρ)) := by
    refine hactive.trans ?_
    simpa only [W, ν, mul_assoc] using
      (mul_le_mul' (show Cstar ≤ Cstar from le_rfl) hkernel)
  let τ : ℝ := 1 / (2 * H)
  let Pn := P₀.toAffineSubspace.map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hH : 0 < H := by norm_num [H]
  have hhalf : 1 / H = 2 * τ := by dsimp only [τ]; field_simp [hH.ne']
  have hconstant : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ t, τ ≤ t → t < 2 → Ln y t = Pn := by
    intro y _hy t ht _ht
    have hraw : 1 / H ≤ 2 * t := by
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)
    change (L ((2 : ℝ) • y) (2 * t)).map
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) = Pn
    rw [hback ((2 : ℝ) • y) (2 * t) hraw]
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hRone : R ≤ 1 := by
    have hdiam := Metric.diam_mono hwindow isBounded_ball
    rw [Metric.diam_ball_eq x₀ hR.le,
      Metric.diam_ball_eq (0 : EuclideanSpace ℝ (Fin d)) hb₀.le] at hdiam
    linarith only [hdiam, hb₀max]
  have hρτ : ρ ≤ A * τ := by
    have hA2 : 1 ≤ 2 * A ^ 2 := by nlinarith only [hA]
    calc
      ρ ≤ 1 / (4 * H * A) := hρtop
      _ ≤ A / (2 * H) := by
        apply (div_le_div_iff₀ (by positivity : 0 < 4 * H * A)
          (by positivity : 0 < 2 * H)).mpr
        have hh := mul_le_mul_of_nonneg_left hA2 (by positivity : 0 ≤ 2 * H)
        nlinarith only [hh]
      _ = A * τ := by dsimp only [τ]; ring
  have hcoarse := hF.setLIntegral_local_coherence_le_cutoff_add_log_window
    μ measurableSet_ball
      (hwindow.trans (ball_subset_ball (hb₀max.trans (by norm_num)))) hΔ Pn
    hRone hA hAmax hρ hρτ hconstant
  have htailId : A * τ = A / (2 * H) := by dsimp only [τ]; ring
  rw [htailId] at hcoarse
  have hfullBound := hcoarse.trans (add_le_add hfineBound le_rfl)
  refine ⟨hfineBound, hfullBound, hfullBound.trans_lt ?_⟩
  dsimp only [Cstar]
  finiteness

/-- The original actual Dini windows, with their exact public type. -/
theorem exists_constants_gram_actual_limit_local_dini_le_restrict_ball
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (b₀ b : ℝ), 0 < b₀ → b₀ ≤ 9 / 16 → b ≤ 3 / 4 →
      b₀ + 35 / (4 * H) ≤ b →
      let T := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (U : ℝ≥0) (r₀ : ℝ), 0 < r₀ →
      (∀ z ∈ T, ∀ t : ℝ, 0 < t → t ≤ r₀ →
        μ (ball z t) ≤ (U : ℝ≥0∞) * ENNReal.ofReal t ^ k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) b₀ →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * c z ≤ 2) →
      (∀ z ∈ T, 0 < c z → regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * c z) ≤ ζ) →
      (∀ z ∈ T, c z = 0 → ∃ density : ℝ,
        Tendsto (regularizedDirichletEnergy hu (a + (4 : ℝ) • z))
          (𝓝[>] 0) (𝓝 density) ∧
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 - density ≤ ζ) →
      let B : ℝ≥0 := U * 2 ^ k
      let ρ := min (2 * R) (min (1 / (4 * H * A)) (r₀ / (70 * A)))
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      ((∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) ρ,
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ))) ∧
      ((∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) +
        ENNReal.ofReal
          (16 * (Δ : ℝ) ^ 2 * Real.log ((A / (2 * H)) / ρ)) * μ (ball x₀ R)) ∧
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) < ∞ := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hDini⟩ :=
    exists_constants_gram_actual_limit_local_dini_le_outer d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα b₀ b hb₀ hb₀max hb hcollar U r₀ hr₀ hupper
    x₀ R A ζ hR hwindow hA hAmax hfloor hpinch hdensity
  exact hDini n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D hreg hα
    b₀ b hb₀ (hb₀max.trans (by norm_num)) (hb.trans (by norm_num)) hcollar
    U r₀ hr₀ hupper x₀ R A ζ hR hwindow hA hAmax hfloor hpinch hdensity

/-- The original quarter-base, half-carrier local Dini contract. -/
theorem exists_constants_gram_actual_limit_local_dini_le
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      let T := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict T
      ∀ (U : ℝ≥0) (r₀ : ℝ), 0 < r₀ →
      (∀ z ∈ T, ∀ t : ℝ, 0 < t → t ≤ r₀ →
        μ (ball z t) ≤ (U : ℝ≥0∞) * ENNReal.ofReal t ^ k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (R A ζ : ℝ),
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 →
      (∀ z ∈ T, 4 * c z ≤ 2) →
      (∀ z ∈ T, 0 < c z → regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (4 * c z) ≤ ζ) →
      (∀ z ∈ T, c z = 0 → ∃ density : ℝ,
        Tendsto (regularizedDirichletEnergy hu (a + (4 : ℝ) • z))
          (𝓝[>] 0) (𝓝 density) ∧
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 - density ≤ ζ) →
      let B : ℝ≥0 := U * 2 ^ k
      let ρ := min (2 * R) (min (1 / (4 * H * A)) (r₀ / (70 * A)))
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let Kbar := (2 * Kfit * A ^ 2) /
        ((1 / 200 : ℝ) ^ k * (32 / A) ^ (k + 2))
      let Cstar := ENNReal.ofReal
        (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * ENNReal.ofReal Kbar
      ((∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) ρ,
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
          ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ))) ∧
      ((∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) ≤
        Cstar * (B : ℝ≥0∞) * ENNReal.ofReal (35 * A) ^ k *
          (ENNReal.ofReal (2 * Real.log (4 * A ^ 2)) * ENNReal.ofReal ζ) *
            μ (ball x₀ (R + 35 * A * ρ)) +
        ENNReal.ofReal
          (16 * (Δ : ℝ) ^ 2 * Real.log ((A / (2 * H)) / ρ)) * μ (ball x₀ R)) ∧
      (∫⁻ x in ball x₀ R, ∫⁻ r in Icc (c x) (2 * R),
          Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2
            ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) ∂μ) < ∞ := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_actual_limit_local_dini_le_restrict_ball d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα U r₀ hr₀ hupper
    x₀ R A ζ hR hwindow hA hAmax hfloor hpinch hdensity
  exact h n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D hreg hα
    (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    U r₀ hr₀ hupper x₀ R A ζ hR hwindow hA hAmax hfloor hpinch hdensity

end DeGiorgi
end
