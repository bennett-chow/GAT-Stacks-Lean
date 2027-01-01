/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.LpMeasurableEmbedding
import DifferentialGeometry.Analysis.Integration.Lp.ZeroExtension
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Closed upper-bound sets and Lp transport

Nonnegative constant upper bounds are closed under Lp limits and preserved by
actual zero extension. Measure-preserving embeddings preserve upper bounds.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MeasureTheory.Lp
variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem isClosed_ae_le_const (c : ℝ) (hc : 0 ≤ c) :
    IsClosed {u : Lp ℝ p μ | ∀ᵐ x ∂μ, u x ≤ c} := by
  let ψ : ℝ → ℝ := fun t => max (t - c) 0
  have hs : LipschitzWith 1 (fun t : ℝ => t - c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
  have hp : LipschitzWith 1 ψ := hs.max_const 0
  have hp0 : ψ 0 = 0 := by simp only [ψ, zero_sub, max_eq_right (neg_nonpos.mpr hc)]
  have hiff (u : Lp ℝ p μ) : (∀ᵐ x ∂μ, u x ≤ c) ↔ hp.compLp hp0 u = 0 := by
    constructor
    · intro hu
      apply Lp.ext
      filter_upwards [hp.coeFn_compLp hp0 u, hu, Lp.coeFn_zero ℝ p μ] with x hx hux hz
      rw [hx, hz]
      change max (u x - c) 0 = 0
      exact max_eq_right (sub_nonpos.mpr hux)
    · intro hu
      have hco := hp.coeFn_compLp hp0 u
      rw [hu] at hco
      filter_upwards [hco, Lp.coeFn_zero ℝ p μ] with x hx hz
      have heq : max (u x - c) 0 = 0 := hx.symm.trans hz
      have hh := le_max_left (u x - c) 0
      rw [heq] at hh
      linarith
  have heq : {u : Lp ℝ p μ | ∀ᵐ x ∂μ, u x ≤ c} = {u | hp.compLp hp0 u = 0} :=
    Set.ext hiff
  rw [heq]
  exact isClosed_eq (hp.continuous_compLp hp0) continuous_const

omit [Fact (1 ≤ p)] in
theorem zeroExtend_ae_le_const {s : Set A} (hs : MeasurableSet s)
    (c : ℝ) (hc : 0 ≤ c) (u : Lp ℝ p (μ.restrict s))
    (hu : ∀ᵐ x ∂μ.restrict s, u x ≤ c) :
    ∀ᵐ x ∂μ, zeroExtend hs u x ≤ c := by
  have hu' := (ae_restrict_iff' hs).mp hu
  filter_upwards [coeFn_zeroExtend hs u, hu'] with x hx hux
  rw [hx]
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs]
    exact hux hxs
  · rw [indicator_of_notMem hxs]
    exact hc
end MeasureTheory.Lp

namespace MeasurableEmbedding
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : A → B}

theorem lpEquiv_symm_ae_le_const (hf : MeasurableEmbedding f)
    (hm : MeasurePreserving f μ ν) (c : ℝ) (u : Lp ℝ p μ)
    (hu : ∀ᵐ x ∂μ, u x ≤ c) :
    ∀ᵐ y ∂ν, (hf.lpEquiv (𝕜 := ℝ) hm).symm u y ≤ c := by
  let e := hf.lpEquiv (𝕜 := ℝ) (E := ℝ) (p := p) hm
  have hco := hf.coeFn_lpEquiv (𝕜 := ℝ) hm (e.symm u)
  change (e (e.symm u) : A → ℝ) =ᵐ[μ] (e.symm u : B → ℝ) ∘ f at hco
  rw [e.apply_symm_apply] at hco
  have hmap : ∀ᵐ y ∂Measure.map f μ, e.symm u y ≤ c := by
    apply hf.ae_map_iff.mpr
    filter_upwards [hco, hu] with x hx hux
    change u x = e.symm u (f x) at hx
    exact hx ▸ hux
  simpa only [hm.map_eq] using hmap
end MeasurableEmbedding
