/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureLimits
import HarmonicMaps.QuantitativeStratification.EnergyTranslation
import HarmonicMaps.MeasureTheory.HomogeneousMeasure

import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Plane symmetry of weak energy-measure limits

Compact interior tests and an eventual local energy bound preserve a specified
measure, finite on compact sets for continuous tests. Targets may vary. The
finite-measure and fixed-target APIs remain thin specializations with unchanged
statements. This does not establish whole-window nonsymmetry or a tangent-pair
representative.

Small tangential derivative energy gives translation symmetry of the total
limit measure, including any concentrated energy.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `c:spatial_weighted_estimate`,
snapshot `received-2026-10-23`. Admissibility along the segment is explicit.
-/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Local compact-test convergence, bounded actual local energy, and vanishing
tangential energy give the translated identity for a Lipschitz profile. No
finite-total-mass or convergence-of-total-mass assumption is needed. -/
theorem energyMeasure_limit_translation_invariance_of_lipschitz_local_tests
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {targetDim : ι → ℕ}
    {us : ∀ i, E → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {μ : Measure E}
    (htest : ∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
      Tendsto (fun i => ∫ y in Ω, weakEnergyDensity (hus i) y * ψ y) l
        (𝓝 (∫ y, ψ y ∂μ)))
    {B : ℝ} (hbound : ∀ᶠ i in l, (∫ y in Ω, weakEnergyDensity (hus i) y) ≤ B)
    (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)
      l (𝓝 0))
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball 0 1)
    (a b : E) (hab : b - a ∈ L) {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    (∫ y, φ (r⁻¹ • (y - b)) ∂μ) = ∫ y, φ (r⁻¹ • (y - a)) ∂μ := by
  have ha : Metric.ball a r ⊆ Ω := by
    simpa only [zero_smul, add_zero] using hballs 0 ⟨le_rfl, zero_le_one⟩
  have hb : Metric.ball b r ⊆ Ω := by
    have he : a + (1 : ℝ) • (b - a) = b := by
      simp only [one_smul]
      abel
    simpa only [he] using hballs 1 ⟨zero_le_one, le_rfl⟩
  have hspatial (c : E) (hc : Metric.ball c r ⊆ Ω) :
      Tendsto (fun i => spatialWeightedDirichletEnergy (hus i) φ c r) l
        (𝓝 (r ^ (2 - (d : ℝ)) * ∫ y, φ (r⁻¹ • (y - c)) ∂μ)) := by
    let ψ : C_c(E, ℝ) :=
      ⟨⟨fun y => φ (r⁻¹ • (y - c)), hφ.continuous.comp (by fun_prop)⟩,
        hφc.comp_inv_smul_sub c hr.ne'⟩
    have hψ : tsupport ψ ⊆ Ω :=
      (tsupport_comp_inv_smul_sub_subset_ball hφs c hr).trans hc
    exact (htest ψ hψ).const_mul _
  have hC : ∀ᵐ y : E ∂volume, ‖gradient φ y‖ ≤ C := by
    apply Eventually.of_forall
    intro y
    unfold gradient
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hφ
  have hk : Tendsto (fun i => Real.sqrt (r ^ (2 - (d : ℝ)) *
      ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)) l (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero, Function.comp_def] using!
      (Real.continuous_sqrt.tendsto _).comp (htan.const_mul (r ^ (2 - (d : ℝ))))
  have hupper : ∀ᶠ i in l,
      ‖spatialWeightedDirichletEnergy (hus i) φ b r -
          spatialWeightedDirichletEnergy (hus i) φ a r‖ ≤
        2 * (C : ℝ) / r * Real.sqrt (r ^ (2 - (d : ℝ)) * B) *
          Real.sqrt (r ^ (2 - (d : ℝ)) *
            ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y) * ‖b - a‖ := by
    filter_upwards [hbound] with i hi
    apply ((hs i).norm_spatialWeightedDirichletEnergy_sub_le_tangential
      hΩ hΩb hφ hφc hφs hC L a b hab hr hballs).trans
    have he := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hr.le (2 - (d : ℝ))))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hz := squeeze_zero_norm' hupper (by
    simpa only [mul_zero, zero_mul] using
      (hk.const_mul (2 * (C : ℝ) / r *
        Real.sqrt (r ^ (2 - (d : ℝ)) * B))).mul_const ‖b - a‖)
  have hh := sub_eq_zero.mp
    (tendsto_nhds_unique ((hspatial b hb).sub (hspatial a ha)) hz)
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos hr _).ne' hh

/-- The local translation identity extends to every compact continuous profile
for the specified measure finite on compact sets. The total measure may be
infinite; approximation is dominated on one compact translation tube. -/
theorem energyMeasure_limit_translation_invariance_of_local_tests
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {targetDim : ι → ℕ}
    {us : ∀ i, E → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (htest : ∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
      Tendsto (fun i => ∫ y in Ω, weakEnergyDensity (hus i) y * ψ y) l
        (𝓝 (∫ y, ψ y ∂μ)))
    {B : ℝ} (hbound : ∀ᶠ i in l, (∫ y in Ω, weakEnergyDensity (hus i) y) ≤ B)
    (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y)
      l (𝓝 0))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1)
    (a b : E) (hab : b - a ∈ L) {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    (∫ y, φ (r⁻¹ • (y - b)) ∂μ) = ∫ y, φ (r⁻¹ • (y - a)) ∂μ := by
  obtain ⟨K, M, ψ, hK, hKU, hψ, hlim⟩ :=
    hφ.exists_bounded_smooth_approx_of_hasCompactSupport hφc Metric.isOpen_ball hφs
  have heq (j : ℕ) : (∫ y, ψ j (r⁻¹ • (y - b)) ∂μ) =
      ∫ y, ψ j (r⁻¹ • (y - a)) ∂μ := by
    have hc : HasCompactSupport (ψ j) :=
      hK.of_isClosed_subset isClosed_closure (hψ j).2.1
    obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      hc (hψ j).1 (by simp)
    exact energyMeasure_limit_translation_invariance_of_lipschitz_local_tests
      hus hs hΩ hΩb htest hbound L htan hC hc ((hψ j).2.1.trans hKU)
      a b hab hr hballs
  let q (c : E) : E ≃ₜ E :=
    (Homeomorph.addRight (-c)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hq (c y : E) : q c y = r⁻¹ • (y - c) := rfl
  have hl (c : E) :
      Tendsto (fun j => ∫ y, ψ j (r⁻¹ • (y - c)) ∂μ) atTop
        (𝓝 (∫ y, φ (r⁻¹ • (y - c)) ∂μ)) := by
    simpa only [hq]
      using tendsto_integral_comp_homeomorph_of_common_support (μ := μ) hK
        (fun j => (hψ j).1.continuous) (fun j => (hψ j).2.1)
        (fun j => (hψ j).2.2) hlim (q c)
  exact tendsto_nhds_unique (hl b) ((hl a).congr fun j => (heq j).symm)


private theorem energyMeasure_local_tests_and_energy_bound_of_tendsto
    {ι : Type*} {l : Filter ι}
    {targetDim : ι → ℕ}
    {us : ∀ i, E → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ)) :
    (∀ ψ : C_c(E, ℝ), tsupport ψ ⊆ Ω →
      Tendsto (fun i => ∫ y in Ω, weakEnergyDensity (hus i) y * ψ y) l
        (𝓝 (∫ y, ψ y ∂(μ : Measure E)))) ∧
      ∀ᶠ i in l, (∫ y in Ω, weakEnergyDensity (hus i) y) ≤
        (μ : Measure E).real univ + 1 := by
  have htest (f : E →ᵇ ℝ) :
      Tendsto (fun i => ∫ y in Ω, weakEnergyDensity (hus i) y * f y) l
        (𝓝 (∫ y, f y ∂(μ : Measure E))) := by
    simpa only [integral_weakEnergyMeasure] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have hmass : Tendsto (fun i => ∫ y in Ω, weakEnergyDensity (hus i) y) l
      (𝓝 ((μ : Measure E).real univ)) := by
    simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, mul_one,
      integral_const, smul_eq_mul] using htest 1
  refine ⟨fun ψ _ => htest ψ.toBoundedContinuousFunction, ?_⟩
  exact hmass.eventually (eventually_le_nhds (lt_add_one _))

/-- Vanishing tangential energy gives exact local translation invariance of a weak
energy-measure limit. The limit need not be the energy measure of any map. -/
theorem energyMeasure_limit_translation_invariance_of_lipschitz_varying_target
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {targetDim : ι → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ)) (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y) l (𝓝 0))
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a b : E) (hab : b - a ∈ L)
    {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    (∫ y, φ (r⁻¹ • (y - b)) ∂(μ : Measure E)) =
      ∫ y, φ (r⁻¹ • (y - a)) ∂(μ : Measure E) := by
  obtain ⟨htest, hbound⟩ := energyMeasure_local_tests_and_energy_bound_of_tendsto hus hμ
  exact energyMeasure_limit_translation_invariance_of_lipschitz_local_tests
    hus hs hΩ hΩb htest hbound L htan hφ hφc hφs a b hab hr hballs

/-- Exact translation invariance of the limit for all compact continuous test profiles. -/
theorem energyMeasure_limit_translation_invariance_varying_target
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {targetDim : ι → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ)) (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y) l (𝓝 0))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a b : E) (hab : b - a ∈ L)
    {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    (∫ y, φ (r⁻¹ • (y - b)) ∂(μ : Measure E)) =
      ∫ y, φ (r⁻¹ • (y - a)) ∂(μ : Measure E) := by
  obtain ⟨htest, hbound⟩ := energyMeasure_local_tests_and_energy_bound_of_tendsto hus hμ
  exact energyMeasure_limit_translation_invariance_of_local_tests
    hus hs hΩ hΩb htest hbound L htan hφ hφc hφs a b hab hr hballs

/-- Vanishing tangential energy gives exact local translation invariance of a weak
energy-measure limit. The limit need not be the energy measure of any map. -/
theorem energyMeasure_limit_translation_invariance_of_lipschitz
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {us : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ)) (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y) l (𝓝 0))
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a b : E) (hab : b - a ∈ L)
    {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    (∫ y, φ (r⁻¹ • (y - b)) ∂(μ : Measure E)) =
      ∫ y, φ (r⁻¹ • (y - a)) ∂(μ : Measure E) := by
  exact energyMeasure_limit_translation_invariance_of_lipschitz_varying_target
    hus hs hΩ hΩb hμ L htan hφ hφc hφs a b hab hr hballs

/-- Exact translation invariance of the limit for all compact continuous test profiles. -/
theorem energyMeasure_limit_translation_invariance
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {us : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {μ : FiniteMeasure E}
    (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ)) (L : Submodule ℝ E)
    (htan : Tendsto (fun i => ∫ y in Ω, weakTangentialEnergyDensity (hus i) L y) l (𝓝 0))
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a b : E) (hab : b - a ∈ L)
    {r : ℝ} (hr : 0 < r)
    (hballs : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (a + t • (b - a)) r ⊆ Ω) :
    (∫ y, φ (r⁻¹ • (y - b)) ∂(μ : Measure E)) =
      ∫ y, φ (r⁻¹ • (y - a)) ∂(μ : Measure E) := by
  exact energyMeasure_limit_translation_invariance_varying_target
    hus hs hΩ hΩb hμ L htan hφ hφc hφs a b hab hr hballs
end DeGiorgi

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology CompactlySupported

noncomputable section
namespace DeGiorgi

/-- Compact-test convergence on eventually exhausting open sources and local
vanishing of tangential energy give translated test identities for the same
specified locally finite energy limit. The total limit mass may be infinite. -/
private theorem energyMeasure_limit_translation_profile_of_exhausting_sources
    {d : ℕ} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} {targetDim : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (Ω i))
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hexhaust : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∀ᶠ i in atTop, K ⊆ Ω i)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasureOnCompacts μ]
    (htest : ∀ ψ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      Tendsto (fun i => ∫ y in Ω i, weakEnergyDensity (hus i) y * ψ y) atTop
        (𝓝 (∫ y, ψ y ∂μ)))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (htan : ∀ S : ℝ, 0 < S →
      Tendsto (fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) S,
        weakTangentialEnergyDensity (hus i) L y) atTop (𝓝 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ ball 0 1)
    (a b : EuclideanSpace ℝ (Fin d)) (hab : b - a ∈ L)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, φ (r⁻¹ • (y - b)) ∂μ) = ∫ y, φ (r⁻¹ • (y - a)) ∂μ := by
  let S : ℝ := 1 + ‖a‖ + ‖b - a‖ + r
  have hS : 0 < S := by dsimp only [S]; positivity
  have hballs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ball (a + t • (b - a)) r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) S := by
    apply ball_subset_ball'
    rw [dist_zero_right]
    have hn : ‖a + t • (b - a)‖ ≤ ‖a‖ + ‖b - a‖ := by
      calc
        ‖a + t • (b - a)‖ ≤ ‖a‖ + ‖t • (b - a)‖ := norm_add_le _ _
        _ = ‖a‖ + t * ‖b - a‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ ‖a‖ + ‖b - a‖ :=
          add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)
    dsimp only [S]
    linarith
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨S, S + 1, hS, by linarith⟩
  let χc : C_c(EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨⟨χ, χ.continuous⟩, χ.hasCompactSupport⟩
  have hχone : EqOn χ (fun _ => 1) (ball (0 : EuclideanSpace ℝ (Fin d)) S) := by
    intro y hy
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have houter : ball (0 : EuclideanSpace ℝ (Fin d)) S ⊆
      closedBall 0 (S + 1) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hcontained : ∀ᶠ i in atTop,
      ball (0 : EuclideanSpace ℝ (Fin d)) S ⊆ Ω i :=
    (hexhaust (closedBall 0 (S + 1)) (isCompact_closedBall _ _)).mono
      (fun i hi => houter.trans hi)
  have hbound := eventually_integral_weakEnergyDensity_ball_le_of_cutoff_test
    hus χ.continuous χ.hasCompactSupport χ.nonneg' hχone hcontained (μ := μ) (htest χc)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcontained
  have hsub (i : ℕ) : ball (0 : EuclideanSpace ℝ (Fin d)) S ⊆ Ω (i + N) :=
    hN (i + N) (Nat.le_add_left N i)
  let hrestr : ∀ (i : ℕ) (j : Fin (targetDim (i + N))),
      MemW1pWitness 2 (fun x => us (i + N) x j)
        (ball (0 : EuclideanSpace ℝ (Fin d)) S) :=
    fun i j => MemW1pWitness.restrict isOpen_ball (hsub i) (hus (i + N) j)
  have hstationary (i : ℕ) : IsDomainStationary (hrestr i) :=
    (hs (i + N)).restrict (hΩ (i + N)).measurableSet isOpen_ball (hsub i)
  have he (i : ℕ) : weakEnergyDensity (hrestr i) = weakEnergyDensity (hus (i + N)) :=
    weakEnergyDensity_restrict isOpen_ball (hsub i) (hus (i + N))
  have hT (i : ℕ) : weakTangentialEnergyDensity (hrestr i) L =
      weakTangentialEnergyDensity (hus (i + N)) L := by
    have hd : weakDifferential (hrestr i) = weakDifferential (hus (i + N)) :=
      weakDifferential_restrict isOpen_ball (hsub i) (hus (i + N))
    funext y
    simp only [weakTangentialEnergyDensity, hd]
  have htest_restr (ψ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
      (hψ : tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) S) :
      Tendsto (fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) S,
        weakEnergyDensity (hrestr i) y * ψ y) atTop (𝓝 (∫ y, ψ y ∂μ)) := by
    have hi (i : ℕ) : (∫ y in Ω (i + N), weakEnergyDensity (hus (i + N)) y * ψ y) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) S,
          weakEnergyDensity (hrestr i) y * ψ y := by
      rw [he i]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (hΩ (i + N)).measurableSet (hsub i)
      intro y hy
      have hz : ψ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hyψ => hy.2 (hψ hyψ))
      rw [hz, mul_zero]
    exact ((htest ψ).comp (tendsto_add_atTop_nat N)).congr hi
  have hbound_restr : ∀ᶠ i in atTop,
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) S, weakEnergyDensity (hrestr i) y) ≤
        (∫ y, χ y ∂μ) + 1 := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually hbound] with i hi
    simpa only [he i] using hi
  have htan_restr : Tendsto (fun i =>
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) S,
        weakTangentialEnergyDensity (hrestr i) L y) atTop (𝓝 0) := by
    simpa only [hT, Function.comp_def] using (htan S hS).comp (tendsto_add_atTop_nat N)
  exact energyMeasure_limit_translation_invariance_of_local_tests hrestr hstationary
    isOpen_ball isBounded_ball htest_restr hbound_restr L htan_restr hφ hφc hφs a b hab hr hballs

/-- Every compact continuous test has the same integral after translation along
L for the specified locally finite energy limit on exhausting sources. This
retains all concentrated energy and does not require finite total limit mass. -/
theorem energyMeasure_limit_translation_invariance_of_exhausting_sources
    {d : ℕ} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} {targetDim : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (Ω i))
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hexhaust : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∀ᶠ i in atTop, K ⊆ Ω i)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasureOnCompacts μ]
    (htest : ∀ ψ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      Tendsto (fun i => ∫ y in Ω i, weakEnergyDensity (hus i) y * ψ y) atTop
        (𝓝 (∫ y, ψ y ∂μ)))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (htan : ∀ S : ℝ, 0 < S →
      Tendsto (fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) S,
        weakTangentialEnergyDensity (hus i) L y) atTop (𝓝 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (a : EuclideanSpace ℝ (Fin d)) (ha : a ∈ L) :
    (∫ y, φ (y - a) ∂μ) = ∫ y, φ y ∂μ := by
  obtain ⟨R, hR, hRbound⟩ := hφc.isBounded.exists_pos_norm_le
  let r : ℝ := R + 1
  have hr : 0 < r := by dsimp only [r]; linarith
  have hφs : tsupport φ ⊆ ball 0 r := by
    intro y hy
    rw [mem_ball, dist_zero_right]
    exact (hRbound y hy).trans_lt (by dsimp only [r]; linarith)
  let ψ (x : EuclideanSpace ℝ (Fin d)) := φ (r • x)
  have hψ : Continuous ψ := hφ.comp (continuous_const_smul r)
  have hψc : HasCompactSupport ψ :=
    hφc.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')
  have hψs : tsupport ψ ⊆ ball 0 1 := by
    intro x hx
    have hh := hφs (tsupport_comp_subset_preimage φ
      (continuous_const_smul r) hx)
    have hn : r * ‖x‖ < r * 1 := by
      simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mul_one] using hh
    simpa only [mem_ball, dist_zero_right] using (mul_lt_mul_iff_right₀ hr).mp hn
  have he := energyMeasure_limit_translation_profile_of_exhausting_sources
    hus hs hΩ hexhaust htest L htan hψ hψc hψs 0 a
      (by simpa only [sub_zero] using ha) hr
  simpa only [ψ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_zero] using he

end DeGiorgi

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology CompactlySupported

noncomputable section
namespace DeGiorgi

/-- The specified locally finite energy limit of an exhausting stationary
sequence is invariant under translation in every direction whose actual local
tangential energies vanish. The limiting measure retains concentrated energy. -/
theorem energyMeasure_limit_map_sub_eq_self_of_exhausting_sources
    {d : ℕ} {Ω : ℕ → Set (EuclideanSpace ℝ (Fin d))} {targetDim : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i j, MemW1pWitness 2 (fun x => us i x j) (Ω i))
    (hs : ∀ i, IsDomainStationary (hus i)) (hΩ : ∀ i, IsOpen (Ω i))
    (hexhaust : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∀ᶠ i in atTop, K ⊆ Ω i)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasureOnCompacts μ]
    (htest : ∀ ψ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      Tendsto (fun i => ∫ y in Ω i, weakEnergyDensity (hus i) y * ψ y) atTop
        (𝓝 (∫ y, ψ y ∂μ)))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (htan : ∀ S : ℝ, 0 < S →
      Tendsto (fun i => ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) S,
        weakTangentialEnergyDensity (hus i) L y) atTop (𝓝 0))
    (a : EuclideanSpace ℝ (Fin d)) (ha : a ∈ L) :
    Measure.map (fun y => y - a) μ = μ := by
  change Measure.map (Homeomorph.subRight a) μ = μ
  let : (Measure.map (Homeomorph.subRight a) μ).Regular :=
    Measure.Regular.map (Homeomorph.subRight a)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  rw [(Homeomorph.subRight a).isClosedEmbedding.integral_map]
  exact energyMeasure_limit_translation_invariance_of_exhausting_sources
    hus hs hΩ hexhaust htest L htan φ.continuous φ.hasCompactSupport a ha

end DeGiorgi
