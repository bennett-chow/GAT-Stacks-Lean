/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy and the number of lifts

The first results take positive density identities as hypotheses and prove
an exponential estimate for every finite subfamily. The remaining results
deduce summability, finiteness and the entropy difference at infinite age.
The geometric interpretation of these hypotheses for heat kernels, including
the logarithmic Harnack inequality, is given in the written proof.
-/

noncomputable section

namespace RicciFlow.Bamler.OrbitEntropy

open Finset Filter MeasureTheory Real
open scoped Topology

section Densities

variable {Ω ι : Type*} [MeasurableSpace Ω] {m : Measure Ω}

/-- The three likelihood ratios that enter the cost of one lift. -/
-- BEGIN READER cancellation
theorem cancellation {p k c B b : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hB : 0 < B) (hb : 0 < b) (hp : p = c / b) :
    log p = log (k / B) - log (k / c) + log (B / b) := by
  rw [hp, log_div hc.ne' hb.ne', log_div hk.ne' hB.ne', log_div hk.ne' hc.ne',
    log_div hB.ne' hb.ne']
  ring
-- END READER cancellation

/-- Integrate a supporting line for the exponential against a probability density. -/
-- BEGIN READER geometric_mean
theorem geometric_mean {k p : Ω → ℝ} (hk : ∀ᵐ z ∂m, 0 ≤ k z) (hp : ∀ᵐ z ∂m, 0 < p z)
    (ik : Integrable k m) (norm : ∫ z, k z ∂m = 1)
    (ih : Integrable (fun z ↦ k z * log (p z)) m)
    (ip : Integrable (fun z ↦ k z * p z) m) :
    exp (∫ z, k z * log (p z) ∂m) ≤ ∫ z, k z * p z ∂m := by
  let a := ∫ z, k z * log (p z) ∂m
  have h := integral_mono_ae ((ih.add (ik.const_mul (1 - a))).const_mul (exp a)) ip
  have bound : ∀ᵐ z ∂m, exp a * (k z * log (p z) + (1 - a) * k z) ≤ k z * p z := by
    filter_upwards [hk, hp] with z hz hpos
    calc
      _ = k z * exp a * (log (p z) - a + 1) := by ring
      _ ≤ k z * exp a * exp (log (p z) - a) := by
        exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)
      _ = k z * p z := by
        rw [mul_assoc, ← exp_add, add_sub_cancel, exp_log hpos]
  specialize h bound
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add ih (ik.const_mul _), integral_const_mul, norm] at h
  change exp a * (a + (1 - a) * 1) ≤ _ at h
  simpa using h
-- END READER geometric_mean

/-- The expected posterior at the reference point has a unit total budget. -/
-- BEGIN READER budget
theorem budget (s : Finset ι) {k : ι → Ω → ℝ} {p B : Ω → ℝ}
    (hp : ∀ᵐ z ∂m, 0 < p z) (hs : ∀ᵐ z ∂m, ∑ i ∈ s, k i z ≤ B z)
    (ip : ∀ i ∈ s, Integrable (fun z ↦ k i z * p z) m)
    (iB : Integrable (fun z ↦ B z * p z) m) (norm : ∫ z, B z * p z ∂m = 1) :
    ∑ i ∈ s, (∫ z, k i z * p z ∂m) ≤ 1 := by
  rw [← integral_finsetSum s ip, ← norm]
  refine integral_mono_ae (integrable_finsetSum _ ip) iB ?_
  filter_upwards [hs, hp] with z hz hz'
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hz hz'.le
-- END READER budget

/-- An entropy bound for a finite list of possibly different lifts. -/
-- BEGIN READER fiber
theorem fiber (s : Finset ι) {k : ι → Ω → ℝ} {p B : Ω → ℝ} {E C : ι → ℝ}
    (hk : ∀ i ∈ s, ∀ᵐ z ∂m, 0 ≤ k i z) (hp : ∀ᵐ z ∂m, 0 < p z)
    (hs : ∀ᵐ z ∂m, ∑ i ∈ s, k i z ≤ B z)
    (ik : ∀ i ∈ s, Integrable (k i) m) (mass : ∀ i ∈ s, ∫ z, k i z ∂m = 1)
    (ih : ∀ i ∈ s, Integrable (fun z ↦ k i z * log (p z)) m)
    (ip : ∀ i ∈ s, Integrable (fun z ↦ k i z * p z) m)
    (iB : Integrable (fun z ↦ B z * p z) m) (norm : ∫ z, B z * p z ∂m = 1)
    (cost : ∀ i ∈ s, -E i - C i ≤ ∫ z, k i z * log (p z) ∂m) :
    ∑ i ∈ s, exp (-E i - C i) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) (budget s hp hs ip iB norm)
  intro i hi
  exact (exp_le_exp.mpr (cost i hi)).trans
    (geometric_mean (hk i hi) hp (ik i hi) (mass i hi) (ih i hi) (ip i hi))
-- END READER fiber

end Densities

variable {ι : Type*}

/-- Use a common upper bound on the losses and a common lower bound on the saving. -/
-- BEGIN READER orbit
theorem orbit (s : Finset ι) (E C q : ι → ℝ) (L D : ℝ)
    (hs : ∑ i ∈ s, exp (-E i - C i) ≤ 1)
    (hE : ∀ i ∈ s, E i ≤ L) (hC : ∀ i ∈ s, C i ≤ q i - D) :
    ∑ i ∈ s, exp (-(q i)) ≤ exp (L - D) := by
  calc
    _ ≤ ∑ i ∈ s, exp (L - D) * exp (-E i - C i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [hE i hi, hC i hi])
    _ ≤ exp (L - D) := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (exp_pos _).le hs
-- END READER orbit

/-- A Gaussian bound on all finite partial sums also controls the full series. -/
-- BEGIN READER all_lifts
theorem all_lifts (q : ι → ℝ) (b : ℝ)
    (h : ∀ s : Finset ι, ∑ i ∈ s, exp (-(q i)) ≤ b) :
    Summable (fun i ↦ exp (-(q i))) ∧ (∑' i, exp (-(q i))) ≤ b := by
  exact ⟨summable_of_sum_le (fun _ ↦ (exp_pos _).le) h,
    Real.tsum_le_of_sum_le (fun _ ↦ (exp_pos _).le) h⟩
-- END READER all_lifts

/-- Bound the number of lifts with cost at most a prescribed value. -/
-- BEGIN READER packing
theorem packing (s : Finset ι) (q : ι → ℝ) (L r : ℝ)
    (hs : ∑ i ∈ s, exp (-(q i)) ≤ exp L) (hr : ∀ i ∈ s, q i ≤ r) :
    (s.card : ℝ) ≤ exp (L + r) := by
  rw [exp_add]
  calc
    (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s, exp (-(q i)) * exp r := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← exp_add, one_le_exp_iff]
      linarith [hr i hi]
    _ ≤ exp L * exp r := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (exp_pos r).le
-- END READER packing

/-- On a finite fiber the total missing entropy is at most the sum of the costs. -/
-- BEGIN READER finite_deficit
theorem finite_deficit (s : Finset ι) (hs : s.Nonempty) (E C : ι → ℝ)
    (h : ∑ i ∈ s, exp (-E i - C i) ≤ 1) :
    ∑ i ∈ s, (log s.card - E i) ≤ ∑ i ∈ s, C i := by
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have ha : ∑ i ∈ s, (log s.card - E i - C i + 1) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ s, (s.card : ℝ) * exp (-E i - C i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have ht := add_one_le_exp (log s.card + (-E i - C i))
        rw [exp_add, exp_log hpos] at ht
        convert ht using 2
        ring
      _ ≤ (s.card : ℝ) := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right hpos.le h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at ha
  linarith
-- END READER finite_deficit

/-- A finite Gaussian sum counts its terms at large ages. -/
-- BEGIN READER sum_limit
theorem sum_limit (s : Finset ι) (cost : ι → ℝ) :
    Tendsto (fun h : ℝ ↦ ∑ i ∈ s, exp (-(cost i / h))) atTop (𝓝 (s.card : ℝ)) := by
  have hz (i : ι) : Tendsto (fun h : ℝ ↦ exp (-(cost i / h))) atTop (𝓝 1) := by
    have ht : Tendsto (fun h : ℝ ↦ cost i / h) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ht.neg.rexp
  simpa using tendsto_finsetSum s (fun i _ ↦ hz i)
-- END READER sum_limit

/-- A uniform entropy bound controls the cardinality of every finite list. -/
-- BEGIN READER count
theorem count (s : Finset ι) (cost : ι → ℝ) (Y : ℝ)
    (hs : ∀ᶠ h : ℝ in atTop, ∑ i ∈ s, exp (-(cost i / h)) ≤ exp Y) :
    (s.card : ℝ) ≤ exp Y := by
  exact le_of_tendsto (sum_limit s cost) hs
-- END READER count

/-- Finiteness follows without assuming an enumeration of the lifts. -/
-- BEGIN READER finite_fiber
theorem finite_fiber (cost : ι → ℝ) (Y : ℝ)
    (hs : ∀ s : Finset ι, ∀ᶠ h : ℝ in atTop, ∑ i ∈ s, exp (-(cost i / h)) ≤ exp Y) :
    Finite ι := by
  by_contra h
  have : Infinite ι := ⟨h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (exp Y)
  obtain ⟨s, he⟩ := Infinite.exists_subset_card_eq ι n
  have hc := count s cost Y (hs s)
  rw [he] at hc
  exact hn.not_ge hc
-- END READER finite_fiber

/-- On a fixed nonempty finite fiber the loss converges to the logarithm of the degree. -/
-- BEGIN READER loss_limit
theorem loss_limit (s : Finset ι) (hs : s.Nonempty) (cost : ι → ℝ) (E : ℝ → ℝ)
    (hlo : ∀ᶠ h : ℝ in atTop, ∑ i ∈ s, exp (-(cost i / h)) ≤ exp (E h))
    (hhi : ∀ᶠ h : ℝ in atTop, E h ≤ log s.card) :
    Tendsto E atTop (𝓝 (log s.card)) := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have h := (sum_limit s cost).log hp.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ hhi
  filter_upwards [hlo] with a ha
  exact (log_le_iff_le_exp (Finset.sum_pos (fun i _ ↦ exp_pos _) hs)).mpr ha
-- END READER loss_limit

/-- Recover the order from the difference of the two Nash limits. -/
-- BEGIN READER degree
theorem degree (s : Finset ι) (hs : s.Nonempty) (cost : ι → ℝ)
    (up down : ℝ → ℝ) (U D : ℝ)
    (hu : Tendsto up atTop (𝓝 U)) (hd : Tendsto down atTop (𝓝 D))
    (hlo : ∀ᶠ h : ℝ in atTop, ∑ i ∈ s, exp (-(cost i / h)) ≤ exp (up h - down h))
    (hhi : ∀ᶠ h : ℝ in atTop, up h - down h ≤ log s.card) :
    (s.card : ℝ) = exp (U - D) := by
  have he := loss_limit s hs cost (fun h ↦ up h - down h) hlo hhi
  rw [tendsto_nhds_unique (hu.sub hd) he, exp_log (by exact_mod_cast hs.card_pos)]
-- END READER degree

end RicciFlow.Bamler.OrbitEntropy
