/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentCompactness
import HarmonicMaps.Analysis.Sobolev.DirectionalWeakDerivative
import HarmonicMaps.Analysis.Sobolev.RadialWeakDerivative
import HarmonicMaps.Analysis.Sobolev.EnergyMeasureDefect
import HarmonicMaps.Analysis.Sobolev.BlowupBounds
import HarmonicMaps.MeasureTheory.DilationRepresentative
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Actual tangent pairs in source dimension one

One-dimensional blow-up energy tends to zero. The same specified tangent pair
has zero total and defect measures and a constant target-valued representative.
The compactness corollary retains the local convergence data of one subsequence.

Source: Chow--Jiang--Naber, Chapter4 `c:stationary:one_dimensional_tangent_pair`,
complete working book V111.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi

private theorem one_dimensional_local_blowup_energy_tendsto_zero
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) (N : ℕ)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (i + N) • x) a)
      (ball (0 : EuclideanSpace ℝ (Fin 1)) R)) :
    Tendsto (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R,
      weakEnergyDensity (hus i) x) atTop (𝓝 0) := by
  have htail : Tendsto (fun i => r (i + N)) atTop (𝓝 0) :=
    hlim.comp (tendsto_add_atTop_nat N)
  have hsmall : ∀ᶠ i in atTop, r (i + N) * R ≤ ρ := by
    have ht : Tendsto (fun i => r (i + N) * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using htail.mul_const R
    exact ((tendsto_order.mp ht).2 ρ hρ).mono fun _ hi => hi.le
  have heq : (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R,
      weakEnergyDensity (hus i) x) =ᶠ[atTop]
      (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) R,
        weakEnergyDensity (fun a => (hu a).compAddSmul b (hr (i + N)).ne') x) := by
    filter_upwards [hsmall] with i hi
    have hpre := ball_subset_blowup_domain b hball (hr (i + N)) hi
    have hae := weakEnergyDensity_ae_eq isOpen_ball (hus i)
      (fun a => ((hu a).compAddSmul b (hr (i + N)).ne').restrict isOpen_ball hpre)
      (Eventually.of_forall fun _ => rfl)
    exact integral_congr_ae hae
  exact (tendsto_integral_weakEnergyDensity_blowup_zero_of_dimension_one
    hu b hρ hball (fun i => hr (i + N)) htail hR).congr' heq.symm

private theorem energy_test_tendsto_zero_of_total_energy_tendsto_zero
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hzero : Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x)
      atTop (𝓝 0)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Tendsto (fun i => ∫ x in Ω, weakEnergyDensity (hus i) x * φ x)
      atTop (𝓝 0) := by
  let C := ‖φ.toBoundedContinuousFunction‖
  have hbound (i : ℕ) : ‖∫ x in Ω, weakEnergyDensity (hus i) x * φ x‖ ≤
      C * ∫ x in Ω, weakEnergyDensity (hus i) x := by
    calc
      _ ≤ ∫ x in Ω, C * weakEnergyDensity (hus i) x := by
        apply norm_integral_le_of_norm_le ((integrable_weakEnergyDensity (hus i)).const_mul C)
        apply Eventually.of_forall
        intro x
        rw [norm_mul, Real.norm_of_nonneg (weakEnergyDensity_nonneg (hus i) x)]
        exact (mul_le_mul_of_nonneg_left
          (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
          (weakEnergyDensity_nonneg (hus i) x)).trans_eq (mul_comm _ _)
      _ = _ := integral_const_mul _ _
  exact squeeze_zero_norm hbound (by simpa only [mul_zero] using hzero.const_mul C)

/-- A specified actual one-dimensional blow-up pair with its local weak H¹ and
energy-test data has zero total and defect measures and a constant target-valued
map representative. Stationarity is needed for compactness, not for this implication. -/
theorem tangent_pair_eq_constant_of_dimension_one
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {u v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {μ ν : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (hlocal : ∀ j : ℕ, ∃ (N : ℕ)
      (hv : ∀ a, MemW1pWitness 2 (fun x => v x a)
        (ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1)))
      (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (i + N) • x) a)
        (ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1))),
      (∀ a (F : Lp (EuclideanSpace ℝ (Fin 1)) 2
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1))) →L[ℝ] ℝ),
        Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
          (𝓝 (F (gradLpOfWitness (hv a))))) ∧
      ∀ φ : C_c(EuclideanSpace ℝ (Fin 1), ℝ),
        tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1) →
        Tendsto (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1),
          weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
        (∫ x, φ x ∂μ) =
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1),
            weakEnergyDensity hv x * φ x) + ∫ x, φ x ∂ν)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hvK : ∀ᵐ x ∂volume, v x ∈ K) :
    μ = 0 ∧ ν = 0 ∧ ∃ c ∈ K, v =ᵐ[volume] (fun _ => c) := by
  choose N hv htail hweak henergy using hlocal
  have hzero (j : ℕ) : Tendsto
      (fun i => ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1),
        weakEnergyDensity (htail j i) x) atTop (𝓝 0) :=
    one_dimensional_local_blowup_energy_tendsto_zero hu b hρ hball r hr hlim
      (by positivity) (N j) (htail j)
  have hden (j : ℕ) : ∀ᵐ x ∂volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1)),
      weakEnergyDensity (hv j) x = 0 := by
    have hlsc := integral_weight_mul_weakEnergyDensity_le_liminf
      (htail j) (hv j) (hweak j) (φ := fun _ => (1 : ℝ)) (by fun_prop)
      (Eventually.of_forall fun _ => zero_le_one)
      (C := 1) (Eventually.of_forall fun _ => by simp)
    simp only [one_mul] at hlsc
    rw [(hzero j).liminf_eq] at hlsc
    have heq : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1),
        weakEnergyDensity (hv j) x) = 0 :=
      le_antisymm hlsc (integral_nonneg (weakEnergyDensity_nonneg (hv j)))
    exact (integral_eq_zero_iff_of_nonneg (weakEnergyDensity_nonneg (hv j))
      (integrable_weakEnergyDensity (hv j))).mp heq
  have hdir (j : ℕ) : ∀ᵐ x ∂volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1)),
      ∀ a : EuclideanSpace ℝ (Fin 1), weakDifferential (hv j) x a = 0 := by
    filter_upwards [hden j] with x hx
    intro a
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    simpa only [hx, zero_mul] using norm_weakDifferential_apply_sq_le (hv j) x a
  have hsupport (φ : C_c(EuclideanSpace ℝ (Fin 1), ℝ)) :
      ∃ j : ℕ, tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1) := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.exists_norm_le
    obtain ⟨j, hj⟩ := exists_nat_gt R
    refine ⟨j, fun x hx => ?_⟩
    simpa only [mem_ball, dist_zero_right] using
      (hR x hx).trans_lt (hj.trans (lt_add_one _))
  have hμ : μ = 0 := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    rw [integral_zero_measure]
    obtain ⟨j, hj⟩ := hsupport φ
    exact tendsto_nhds_unique ((henergy j φ hj).1)
      (energy_test_tendsto_zero_of_total_energy_tendsto_zero (htail j) (hzero j) φ)
  have hν : ν = 0 := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    rw [integral_zero_measure]
    obtain ⟨j, hj⟩ := hsupport φ
    have he := (henergy j φ hj).2
    have hz : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1),
        weakEnergyDensity (hv j) x * φ x) = 0 := by
      calc
        _ = ∫ _ in ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1), (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hden j] with x hx
          rw [hx, zero_mul]
        _ = 0 := integral_zero _ _
    rw [hμ, integral_zero_measure, hz, zero_add] at he
    exact he.symm
  have hcover : (⋃ j : ℕ, ball (0 : EuclideanSpace ℝ (Fin 1)) ((j : ℝ) + 1)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
    refine ⟨j, ?_⟩
    simpa only [mem_ball, dist_zero_right] using hj.trans (lt_add_one _)
  have hm : AEStronglyMeasurable v volume := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      ← hcover, aestronglyMeasurable_iUnion_iff]
    exact fun j => (MemLp.of_eval_piLp fun a => (hv j a).memLp).aestronglyMeasurable
  have htrans (a : EuclideanSpace ℝ (Fin 1)) : (fun x => v (a + x)) =ᵐ[volume] v := by
    simpa only [add_comm a] using comp_add_ae_eq_of_locally_directional_eq_zero hv a
      (fun j => (hdir j).mono fun x hx => hx a)
  have hdil (t : ℝ) (ht : 0 < t) : (fun x => v (t • x)) =ᵐ[volume] v :=
    comp_smul_ae_eq_of_locally_radial_eq_zero hv
      (fun j => (hdir j).mono fun x hx => hx x) ht
  obtain ⟨w, hwv, hwK, hwtrans, _⟩ :=
    MeasureTheory.exists_translation_dilation_invariant_representative hm.aemeasurable
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) (fun a _ => htrans a) hdil hvK
  refine ⟨hμ, hν, w 0, hwK 0, ?_⟩
  filter_upwards [hwv] with x hx
  have hwx : w x = w 0 := by
    simpa only [add_zero] using hwtrans x (by simp) 0
  exact hx.symm.trans hwx

end DeGiorgi

end


open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section

namespace DeGiorgi

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "T" => EuclideanSpace ℝ (Fin n)
variable {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}

/-- Actual stationary one-dimensional blow-ups have a constant target-valued
tangent representative and zero total and defect measures along one strict
subsequence, retaining the original local compactness convergence data. -/
theorem IsDomainStationary.exists_constant_tangent_energy_pair_of_dimension_one
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (b : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball b ρ ⊆ Ω)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0))
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (s : ℕ → ℕ) (c : T) (μ ν : Measure E),
      StrictMono s ∧ c ∈ K ∧ μ = 0 ∧ ν = 0 ∧
      μ.Regular ∧ IsFiniteMeasureOnCompacts μ ∧ ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      ∀ j : ℕ, ∃ (N : ℕ)
        (hc : ∀ a, MemW1pWitness 2 (fun _ : E => c a) (Metric.ball 0 ((j : ℝ) + 1)))
        (htail : ∀ i a, MemW1pWitness 2 (fun x => u (b + r (s (i + N)) • x) a)
          (Metric.ball 0 ((j : ℝ) + 1))),
        MemLp (fun _ : E => c) 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) ∧
        Tendsto (fun i => eLpNorm (fun x => u (b + r (s i) • x) - c) 2
          (volume.restrict (Metric.ball 0 ((j : ℝ) + 1)))) atTop (𝓝 0) ∧
        (∀ a (F : Lp E 2 (volume.restrict (Metric.ball 0 ((j : ℝ) + 1))) →L[ℝ] ℝ),
          Tendsto (fun i => F (gradLpOfWitness (htail i a))) atTop
            (𝓝 (F (gradLpOfWitness (hc a))))) ∧
        ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
          Tendsto (fun i => ∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity (htail i) x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) ∧
          (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1),
            weakEnergyDensity hc x * φ x) + ∫ x, φ x ∂ν := by
  obtain ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin, hlocal⟩ :=
    h.exists_tangent_energy_pair hΩ b hρ hball r hr hlim hK hKb himage
  let := hmfin
  let := hnfin
  choose N hv htail hmv hL2 hweak henergy using hlocal
  obtain ⟨hμ, hν, c, hcK, hvc⟩ := tangent_pair_eq_constant_of_dimension_one hu
    b hρ hball (fun i => r (s i)) (fun i => hr (s i)) (hlim.comp hs.tendsto_atTop)
    (fun j => ⟨N j, hv j, htail j, hweak j, henergy j⟩) hvK
  refine ⟨s, c, μ, ν, hs, hcK, hμ, hν, hmreg, hmfin, hnreg, hnfin, ?_⟩
  intro j
  have he : v =ᵐ[volume.restrict (Metric.ball 0 ((j : ℝ) + 1))] (fun _ => c) :=
    hvc.filter_mono (ae_mono Measure.restrict_le_self)
  let hc (a : Fin n) : MemW1pWitness 2 (fun _ : E => c a)
      (Metric.ball 0 ((j : ℝ) + 1)) :=
    (hv j a).congr (he.mono fun _ hx => congrArg (fun y => y a) hx)
  refine ⟨N j, hc, htail j, MemLp.of_eval_piLp (fun a => (hc a).memLp), ?_, ?_, ?_⟩
  · apply (hL2 j).congr'
    apply Eventually.of_forall
    intro i
    apply eLpNorm_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  · exact hweak j
  · exact henergy j

end DeGiorgi

end
