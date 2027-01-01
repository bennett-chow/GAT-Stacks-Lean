/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set

/-!
# The inverse of Bamler's Gaussian profile

The normalized profile `Φ` maps `ℝ` increasingly onto the open unit interval. This file builds
its inverse and shows that composition with `Φ` represents every Lipschitz function with values
in a compact subinterval of `(0, 1)` by a Lipschitz function. This is the representation used to
reduce the zero-parameter case of the Gaussian regularization law to positive parameters.
-/

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace Bamler

/-- The profile takes every value in the open unit interval. -/
theorem range_gaussianProfile : range gaussianProfile = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm (range_subset_iff.mpr gaussianProfile_mem_Ioo) ?_
  intro p hp
  obtain ⟨a, ha⟩ := (tendsto_gaussianProfile_atBot.eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := (tendsto_gaussianProfile_atTop.eventually (lt_mem_nhds hp.2)).exists
  have hab : a ≤ b := (strictMono_gaussianProfile.lt_iff_lt.mp (ha.trans hb)).le
  exact intermediate_value_Icc hab continuous_gaussianProfile.continuousOn ⟨ha.le, hb.le⟩
    |>.imp fun _ hx => hx.2

/-- The profile as an order isomorphism from `ℝ` onto the open unit interval. -/
def gaussianProfileOrderIso : ℝ ≃o Ioo (0 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective (fun x => ⟨gaussianProfile x, gaussianProfile_mem_Ioo x⟩)
    (fun _ _ h => strictMono_gaussianProfile h)
    (fun p => by
      obtain ⟨x, hx⟩ := range_gaussianProfile.symm.subset p.2
      exact ⟨x, Subtype.ext hx⟩)

@[simp] theorem coe_gaussianProfileOrderIso (x : ℝ) :
    (gaussianProfileOrderIso x : ℝ) = gaussianProfile x := rfl

/-- The inverse profile on the open unit interval. -/
def gaussianQuantile (p : Ioo (0 : ℝ) 1) : ℝ := gaussianProfileOrderIso.symm p

@[simp] theorem gaussianProfile_gaussianQuantile (p : Ioo (0 : ℝ) 1) :
    gaussianProfile (gaussianQuantile p) = p := by
  exact congrArg Subtype.val (gaussianProfileOrderIso.apply_symm_apply p)

@[simp] theorem gaussianQuantile_gaussianProfile (x : ℝ) :
    gaussianQuantile ⟨gaussianProfile x, gaussianProfile_mem_Ioo x⟩ = x :=
  gaussianProfileOrderIso.symm_apply_apply x

theorem monotone_gaussianQuantile : Monotone gaussianQuantile :=
  gaussianProfileOrderIso.symm.monotone

/-- On `[-R, R]` the profile grows at least at its slope at `R`. -/
theorem mul_sub_le_gaussianProfile_sub {R x y : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R)
    (hxy : x ≤ y) :
    (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(R ^ 2) / 4) * (y - x) ≤
      gaussianProfile y - gaussianProfile x := by
  refine (convex_Icc (-R) R).mul_sub_le_image_sub_of_le_deriv
    continuous_gaussianProfile.continuousOn
    (fun z _ => (hasDerivAt_gaussianProfile z).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) x hx y hy hxy
  rw [interior_Icc] at hz
  rw [(hasDerivAt_gaussianProfile z).deriv]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hz2 : z ^ 2 ≤ R ^ 2 := sq_le_sq' hz.1.le hz.2.le
  linarith

/-- Every Lipschitz function with values in a compact subinterval of `(0, 1)` is the profile of
a Lipschitz function. -/
theorem exists_lipschitzWith_gaussianProfile_comp {X : Type*} [PseudoMetricSpace X]
    {h : X → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hab : ∀ x, h x ∈ Icc a b) :
    ∃ (K' : ℝ≥0) (f : X → ℝ), LipschitzWith K' f ∧ ∀ x, gaussianProfile (f x) = h x := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have hmem (x : X) : h x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le (hab x).1, (hab x).2.trans_lt hb⟩
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, ((hab x₀).1.trans (hab x₀).2).trans_lt hb⟩
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le ((hab x₀).1.trans (hab x₀).2), hb⟩
  let f : X → ℝ := fun x => gaussianQuantile ⟨h x, hmem x⟩
  have hf (x : X) : gaussianProfile (f x) = h x := gaussianProfile_gaussianQuantile _
  set R : ℝ := max |gaussianQuantile ⟨a, haI⟩| |gaussianQuantile ⟨b, hbI⟩|
  have hR (x : X) : f x ∈ Icc (-R) R := by
    have h1 : gaussianQuantile ⟨a, haI⟩ ≤ f x := monotone_gaussianQuantile (hab x).1
    have h2 : f x ≤ gaussianQuantile ⟨b, hbI⟩ := monotone_gaussianQuantile (hab x).2
    constructor
    · linarith [neg_abs_le (gaussianQuantile ⟨a, haI⟩),
        le_max_left |gaussianQuantile ⟨a, haI⟩| |gaussianQuantile ⟨b, hbI⟩|]
    · linarith [le_abs_self (gaussianQuantile ⟨b, hbI⟩),
        le_max_right |gaussianQuantile ⟨a, haI⟩| |gaussianQuantile ⟨b, hbI⟩|]
  set m : ℝ := (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(R ^ 2) / 4)
  have hm : 0 < m := by positivity
  have hone (x y : X) (hxy : f x ≤ f y) : f y - f x ≤ (K / m) * dist x y := by
    have h1 := mul_sub_le_gaussianProfile_sub (hR x) (hR y) hxy
    rw [hf, hf] at h1
    have h2 : h y - h x ≤ K * dist x y := by
      have := hh.dist_le_mul y x
      rw [dist_comm y x] at this
      exact (le_abs_self _).trans (by simpa [Real.dist_eq] using this)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  refine ⟨Real.toNNReal (K / m), f, LipschitzWith.of_dist_le_mul fun x y => ?_, hf⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  rcases le_total (f x) (f y) with hxy | hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hone x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy), dist_comm]
    exact hone y x hxy

end Bamler
