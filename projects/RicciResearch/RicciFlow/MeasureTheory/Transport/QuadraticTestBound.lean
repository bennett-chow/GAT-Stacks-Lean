/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Transport.CompactCost
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.Monotone

/-! A pointwise second-order estimate for a test function yields a sharp
first-order bound against the actual quadratic coupling distance. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X]

private theorem coupling_test_bound {μ ν : ProbabilityMeasure X} (π : Coupling μ ν)
    (f a : X → ℝ) (hf : Continuous f) (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x)
    (C : ℝ) (hbound : ∀ x y, |f y - f x| ≤ a x * dist x y + C * dist x y ^ 2) :
    |(∫ y, f y ∂(ν : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤
      Real.sqrt (∫ x, a x ^ 2 ∂(μ : Measure X)) *
        Real.sqrt (∫ p, dist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X))) +
      C * ∫ p, dist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X)) := by
  let m := (π.joint : Measure (X × X))
  have hi {v : X × X → ℝ} (hv : Continuous v) : Integrable v m :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdist : Continuous (fun p : X × X => dist p.1 p.2) :=
    continuous_fst.dist continuous_snd
  have hifst : Integrable (fun p : X × X => f p.1) m := hi (hf.comp continuous_fst)
  have hisnd : Integrable (fun p : X × X => f p.2) m := hi (hf.comp continuous_snd)
  have hiad : Integrable (fun p : X × X => a p.1 * dist p.1 p.2) m :=
    hi ((ha.comp continuous_fst).mul hdist)
  have hicdd : Integrable (fun p : X × X => C * dist p.1 p.2 ^ 2) m :=
    hi (continuous_const.mul (hdist.pow 2))
  have hLpA : MemLp (fun p : X × X => a p.1) (ENNReal.ofReal (2 : ℝ)) m :=
    (ha.comp continuous_fst).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLpD : MemLp (fun p : X × X => dist p.1 p.2) (ENNReal.ofReal (2 : ℝ)) m :=
    hdist.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun p : X × X => ha0 p.1))
    (Filter.Eventually.of_forall (fun p : X × X => dist_nonneg (x := p.1) (y := p.2)))
    hLpA hLpD
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
  have hmarg : (∫ p : X × X, a p.1 ^ 2 ∂m) = ∫ x, a x ^ 2 ∂(μ : Measure X) :=
    π.integral_fst (fun x => a x ^ 2) (ha.pow 2).stronglyMeasurable
  rw [hmarg] at hCS
  calc
    _ = |∫ p : X × X, (f p.2 - f p.1) ∂m| := by
      rw [integral_sub hisnd hifst]
      rw [π.integral_fst f hf.stronglyMeasurable, π.integral_snd f hf.stronglyMeasurable]
    _ ≤ ∫ p : X × X, |f p.2 - f p.1| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ p : X × X, (a p.1 * dist p.1 p.2 + C * dist p.1 p.2 ^ 2) ∂m := by
      exact integral_mono (hi ((hf.comp continuous_snd).sub (hf.comp continuous_fst)).abs)
        (hi (((ha.comp continuous_fst).mul hdist).add (continuous_const.mul (hdist.pow 2))))
        (fun p => hbound p.1 p.2)
    _ = (∫ p : X × X, a p.1 * dist p.1 p.2 ∂m) +
        C * ∫ p : X × X, dist p.1 p.2 ^ 2 ∂m := by
      rw [integral_add hiad hicdd, integral_const_mul]
    _ ≤ _ := add_le_add hCS le_rfl

/-- A second-order pointwise test bound passes to the actual infimum over
all couplings. No optimal coupling or dynamic formulation is assumed. -/
theorem abs_integral_sub_le_wassersteinTwo_of_quadratic_bound
    (μ ν : ProbabilityMeasure X) (f a : X → ℝ)
    (hf : Continuous f) (ha : Continuous a) (ha0 : ∀ x, 0 ≤ a x)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x y, |f y - f x| ≤ a x * dist x y + C * dist x y ^ 2) :
    |(∫ y, f y ∂(ν : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤
      Real.sqrt (∫ x, a x ^ 2 ∂(μ : Measure X)) * (wassersteinTwo μ ν).toReal +
        C * (wassersteinTwo μ ν).toReal ^ 2 := by
  let c (π : Coupling μ ν) : ℝ := ∫ p, dist p.1 p.2 ^ 2 ∂(π.joint : Measure (X × X))
  let F (r : ℝ) : ℝ := Real.sqrt (∫ x, a x ^ 2 ∂(μ : Measure X)) * Real.sqrt r + C * r
  have hc : BddBelow (range c) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, rfl⟩
    exact integral_nonneg (fun p : X × X => sq_nonneg (dist p.1 p.2))
  have hF : Continuous F :=
    (continuous_const.mul Real.continuous_sqrt).add (continuous_const.mul continuous_id)
  have hmono : Monotone F := by
    intro r s hrs
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrs) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hrs hC)
  have he := Monotone.map_ciInf_of_continuousAt (f := F) (g := c) hF.continuousAt hmono hc
  rw [wassersteinTwo_toReal_sq, wassersteinTwo_toReal_eq_sqrt]
  change _ ≤ F (quadraticTransportCost μ ν).toReal
  rw [quadraticTransportCost_toReal_eq_iInf, he]
  exact le_ciInf (fun π => coupling_test_bound π f a hf ha ha0 C hbound)

end MeasureTheory.ProbabilityMeasure
