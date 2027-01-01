/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.UniformRationalApproximation
import RicciFlow.MeasureTheory.Measure.FiniteSupportPushforward
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

/-!
# Bamler's uniform finite measured approximation

This proves the same-space approximation assertion in the compactness paper,
source label `Lem_approx_mms_by_finite_mms`, journal Lemma 2.21.
The denominator is selected uniformly before the input metric space and measure.
It bounds cardinality, diameter, and rational weights. All selected points lie
in the original measure support. The Gromov-Wasserstein comparison awaits that
distance's common-embedding definition.

The proof retains the atom-count factor in the rational rounding error.
The nonnegative variance parameter includes the source's positive case.
Only values of the total function `b` on `(0,1]` enter the hypotheses.
-/

open MeasureTheory Set Metric ProbabilityMeasure
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.Compactness

private theorem exists_small_approximation_scale {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    {V : ℝ≥0∞} (hV : V ≠ ∞) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ENNReal.ofReal (2*(δ*r)) + V ^ (1/(2 : ℝ)) * (ENNReal.ofReal δ) ^ (1/(2 : ℝ)) <
        ENNReal.ofReal (α*r/2) := by
  have hC : V ^ (1/(2 : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV
  have h1 : Filter.Tendsto (fun δ : ℝ => ENNReal.ofReal (2*(δ*r))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => ENNReal.ofReal (2*(δ*r))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using hc.tendsto (0 : ℝ)
  have hpow : Filter.Tendsto (fun δ : ℝ => (ENNReal.ofReal δ) ^ (1/(2 : ℝ)))
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => (ENNReal.ofReal δ) ^ (1/(2 : ℝ))) :=
      (ENNReal.continuous_rpow_const (y := 1/(2 : ℝ))).comp ENNReal.continuous_ofReal
    simpa using hc.tendsto (0 : ℝ)
  have h2 : Filter.Tendsto
      (fun δ : ℝ => V ^ (1/(2 : ℝ)) * (ENNReal.ofReal δ) ^ (1/(2 : ℝ)))
      (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hpow (a := V ^ (1/(2 : ℝ))) (Or.inr hC)
  have hlim := h1.add h2
  simp only [add_zero] at hlim
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (2*(δ*r)) + V ^ (1/(2 : ℝ)) * (ENNReal.ofReal δ) ^ (1/(2 : ℝ)) <
        ENNReal.ofReal (α*r/2) :=
    (hlim.eventually (gt_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ1, hδe⟩ := (hp.and (hlt.and he)).exists
  exact ⟨δ, hδ, hδ1.le, hδe⟩

/-- A uniform denominator produces rational finite approximations in the
original support, with cardinality at most `N`, diameter at most `N*r`,
and transport error at most `α*r`. The input space is quantified after `N`. -/
theorem exists_uniform_rational_finite_approximation
    (r α : ℝ) (hr : 0 < r) (hα : 0 < α) (V : ℝ≥0)
    (b : ℝ → ℝ) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
        [BorelSpace X] [SecondCountableTopology X] (μ : ProbabilityMeasure X),
        metricVariance (μ : Measure X) (μ : Measure X) ≤ ENNReal.ofReal ((V : ℝ)*r^2) →
        (∀ δ ∈ Ioc (0 : ℝ) 1, (μ : Measure X)
          {x | (μ : Measure X) (closedBall x (δ*r)) < ENNReal.ofReal (b δ)} ≤
            ENNReal.ofReal δ) →
        ∃ S : Finset X, (S : Set X) ⊆ (μ : Measure X).support ∧ S.card ≤ N ∧
          (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ N*r) ∧
          ∃ (ν : ProbabilityMeasure S) (m : S → ℕ), (∑ x, m x) = N ∧
            (∀ x, (ν : Measure S).real {x} = (m x : ℝ) / N) ∧
            wassersteinOnePrimal μ (ν.map (fun x : S => (x : X))) ≤ ENNReal.ofReal (α*r) := by
  classical
  let W : ℝ := (V : ℝ)*r^2
  obtain ⟨δ, hδ, hδ1, herr⟩ := exists_small_approximation_scale hr hα
    (V := ENNReal.ofReal W) ENNReal.ofReal_ne_top
  have hbδ : 0 < b δ := hb δ ⟨hδ, hδ1⟩
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (max (W / b δ) 1)
  let R : ℝ := R₀
  have hR1 : 1 < R := (le_max_right _ _).trans_lt hR₀
  have hR : 0 < R := lt_trans zero_lt_one hR1
  have hRsq : W / b δ < R^2 := by
    have h := (le_max_left _ _).trans_lt hR₀
    dsimp [R]
    nlinarith
  have hsmall : ENNReal.ofReal W < ENNReal.ofReal (b δ) * ENNReal.ofReal R ^ 2 := by
    rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul hbδ.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have h := (div_lt_iff₀ hbδ).mp hRsq
    nlinarith
  let K : ℝ := 1 / b δ + 1
  let D : ℝ := 2*(R+δ*r)
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max K (max (D/r) (max (D*K/(α*r)) 1)))
  have hNK : K ≤ (N : ℝ) := ((le_max_left _ _).trans_lt hN).le
  have hND : D/r ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN.le
  have hNC : D*K/(α*r) < (N : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN
  have hN1 : 1 < (N : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hN
  have hNpos : 0 < N := by exact_mod_cast (lt_trans zero_lt_one hN1)
  have hround : ENNReal.ofReal D * ENNReal.ofReal (K/(2*N)) ≤ ENNReal.ofReal (α*r/2) := by
    rw [← ENNReal.ofReal_mul hD.le]
    apply ENNReal.ofReal_le_ofReal
    have hcross := (div_lt_iff₀ (mul_pos hα hr)).mp hNC
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hdiv : D*K/(2*(N : ℝ)) ≤ α*r/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    convert hdiv using 1
    ring
  refine ⟨N, hNpos, ?_⟩
  intro X _ _ _ _ _ μ hvar hmass
  obtain ⟨S, hS, hcard, hdiam, ν, m, hm, hatom, hcost⟩ :=
    exists_rational_finite_approximation_of_variance_mass_bound μ
      (Measure.measure_compl_support) (mul_nonneg hδ.le hr.le) hbδ hR
      hvar hsmall (hmass δ ⟨hδ, hδ1⟩) hNpos
  refine ⟨S, hS, ?_, ?_, ν, m, hm, hatom, ?_⟩
  · exact_mod_cast hcard.trans hNK
  · intro x hx y hy
    exact (hdiam x hx y hy).trans ((div_le_iff₀ hr).mp hND)
  · apply hcost.trans
    calc
      _ ≤ ENNReal.ofReal (α*r/2) + ENNReal.ofReal (α*r/2) := add_le_add herr.le hround
      _ = ENNReal.ofReal (α*r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The same uniform approximation as an ambient probability: its support lies
in the chosen finite subset of the original support, and its actual atom masses
are integer multiples of the common reciprocal denominator. -/
theorem exists_uniform_finite_support_approximation
    (r α : ℝ) (hr : 0 < r) (hα : 0 < α) (V : ℝ≥0)
    (b : ℝ → ℝ) (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, 0 < b δ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
        [BorelSpace X] [SecondCountableTopology X] (μ : ProbabilityMeasure X),
        metricVariance (μ : Measure X) (μ : Measure X) ≤ ENNReal.ofReal ((V : ℝ)*r^2) →
        (∀ δ ∈ Ioc (0 : ℝ) 1, (μ : Measure X)
          {x | (μ : Measure X) (closedBall x (δ*r)) < ENNReal.ofReal (b δ)} ≤
            ENNReal.ofReal δ) →
        ∃ S : Finset X, (S : Set X) ⊆ (μ : Measure X).support ∧ S.card ≤ N ∧
          (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ N*r) ∧
          ∃ (ν : ProbabilityMeasure X) (m : S → ℕ),
            (ν : Measure X).support ⊆ (S : Set X) ∧ (∑ x, m x) = N ∧
            (∀ x : S, (ν : Measure X).real {(x : X)} = (m x : ℝ) / N) ∧
            wassersteinOnePrimal μ ν ≤ ENNReal.ofReal (α*r) := by
  obtain ⟨N, hN, happrox⟩ := exists_uniform_rational_finite_approximation r α hr hα V b hb
  refine ⟨N, hN, ?_⟩
  intro X _ _ _ _ _ μ hvar hmass
  obtain ⟨S, hS, hcard, hdiam, ν, m, hm, hatom, hcost⟩ := happrox X μ hvar hmass
  refine ⟨S, hS, hcard, hdiam, ν.map (fun x : S => (x : X)), m,
    support_map_finset_subtype_subset S ν, hm, ?_, hcost⟩
  intro x
  change ((ν.map (fun y : S => (y : X)) : Measure X) {(x : X)}).toReal = _
  have heq := map_subtype_apply_singleton (S : Set X) ν x
  change (ν.map (fun y : S => (y : X)) : Measure X) {(x : X)} = (ν : Measure S) {x} at heq
  exact (congrArg ENNReal.toReal heq).trans (hatom x)

end Bamler.Compactness
